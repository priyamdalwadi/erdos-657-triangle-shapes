import ShellEnergy

/-! # An adaptive resolution and a simultaneous density bound -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}
  {T : Finset (Plane K)} {A : Finset (Plane K × ℝ)} {p q : Plane K × ℝ}


def frequent (X Y : Plane K → ℂ) (P U T : Finset (Plane K)) (r : ℝ) (i : ℕ) :=
  U.filter fun x => P.card ≤ i*(localBall X Y U T r x).card

def energyAt (X Y : Plane K → ℂ) (P U T : Finset (Plane K)) (r : ℝ) :=
  massEnergy P U (fun x => (localBall X Y U T r x).card)

def Typical (X Y : Plane K → ℂ) (P U T : Finset (Plane K)) (f : ℕ → ℝ)
    (I H D M : ℕ) :=
  T ⊆ U → T.Nonempty → T.card ≤ H →
    ∃ i ≤ M, I*D*(U \ frequent X Y P U T (f i) i).card < P.card

variable {f : ℕ → ℝ}

theorem local_drop (C I H D : ℕ) (hf : ∀ i, 0 < f i) (dec : Antitone f)
    (F : ℕ → ℕ) :
    ∃ N n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      let X := horizontal σ s t
      let Y := vertical σ s t
      ∀ T ⊆ U, T.Nonempty → T.card ≤ H →
      ∀ i ≥ 2*N, (∀ j ≤ N, F j ≤ i ∧
        energyAt X Y P U T (f (F j)) - energyAt X Y P U T (f i) < margin j) →
        I*D*(U \ frequent X Y P U T (f i) i).card < P.card := by
  obtain ⟨N,n,η,hη,get⟩ := local_mass C (I+I*D) H (f := fun j => f (F j)) (fun j => hf _)
  refine ⟨N,n+1,η,hη,?_⟩
  intro K P U V σ s t o e a b d w X Y T ts nt hT i hi en
  have large := w.large
  have up := w.reduce (N := n) (by omega) le_rfl (Subset.refl U)
    (w.mass.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ (I*D)))) (Nat.le_add_right _ _)
  let S := U \ frequent X Y P U T (f i) i
  by_contra! h
  have sm : P.card ≤ (I+I*D)*S.card :=
    h.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  obtain ⟨J,hJ,A,hs,hm,good⟩ := get up T ts nt hT S sdiff_subset sm
  have dec' := dec (en J hJ).1
  refine (en J hJ).2.not_ge (energy_drop (by omega) (hs.trans sdiff_subset) hm ?_ good ?_)
  · exact fun x => card_le_card (ball_mono
      (mul_le_mul_of_nonneg_right dec' (reach_pos X Y T x)))
  intro x hx
  obtain ⟨hu,bad⟩ := mem_sdiff.mp (hs hx)
  have small : i*(localBall X Y U T (f i) x).card < P.card :=
    lt_of_not_ge fun e => bad (mem_filter.mpr ⟨hu,e⟩)
  exact (Nat.mul_le_mul_right _ (show 2*J ≤ i by omega)).trans small.le

#print axioms local_drop
end Erdos657.Geometry.Shells
