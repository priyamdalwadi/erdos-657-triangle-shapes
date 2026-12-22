import BandSide

/-! # Large subpopulations in separated horizontal disks -/

noncomputable section
namespace Erdos657.Geometry.Bands
open Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}

variable {U V : Finset (Plane K)} {h τ : ℝ} {I : ℕ}


theorem extract (D : ℕ) (B d : ℝ) (hb : 0 < B) (hd : 0 < d) :
    ∃ I : ℕ, 0 < I ∧ ∀ K : Subfield ℝ, ∀ P S T : Finset (Plane K),
      0 < P.card → S ⊆ P → T ⊆ P → P.card ≤ D*S.card → P.card ≤ 2*T.card →
      ∀ X Z : Plane K → ℂ, (∀ x ∈ P, ‖X x‖ ≤ B) → Sparse P X d 4 →
      ∃ U ⊆ S, ∃ V ⊆ T, Disjoint U V ∧ P.card ≤ I*U.card ∧ P.card ≤ I*V.card ∧
        SmallDisk X U d ∧ SmallDisk X V d ∧ OneSide Z V ∧
        ∀ x ∈ U, ∀ y ∈ V, 3*d ≤ ‖X y-X x‖ := by
  obtain ⟨N,choose⟩ := side_disk B d hb hd
  let I := D*N+4*N+1
  refine ⟨I,Nat.succ_pos _,?_⟩
  intro K P S T pos hs ht sz many X Z box sp
  have ne : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le sz))
  obtain ⟨U,su,⟨x,hx⟩,large,du,_⟩ := choose K S ne X Z (fun y hy => box y (hs hy))
  let A := popBall P X x (4*d)
  let W := T \ A
  have small : 4*A.card ≤ P.card := sp _ (hs (su hx))
  have n : P.card ≤ 4*W.card := by
    have h : T.card ≤ W.card+A.card := card_le_card_sdiff_add_card
    omega
  have sw : W ⊆ T := sdiff_subset
  obtain ⟨V,sv,_,wide,dv,side⟩ := choose K W (card_pos.mp (by omega)) X Z
    (fun y hy => box y (ht (sw hy)))
  have far (y) (hy : y ∈ U) (z) (hz : z ∈ V) : 3*d ≤ ‖X z-X y‖ := by
    have out : z ∉ A := (mem_sdiff.mp (sv hz)).2
    have e : 4*d < ‖X z-X x‖ := lt_of_not_ge fun l => out (mem_filter.mpr ⟨ht (sw (sv hz)),l⟩)
    linarith only [e,du _ hx _ hy,norm_sub_le_norm_sub_add_norm_sub (X z) (X y) (X x)]
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro y hy hz
    have l := far y hy y hz
    rw [sub_self,norm_zero] at l
    linarith
  refine ⟨U,su,V,sv.trans sw,dis,?_,?_,du,dv,side,far⟩
  · refine (sz.trans (Nat.mul_le_mul_left _ large)).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold I; omega)
  refine (n.trans (Nat.mul_le_mul_left _ wide)).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold I; omega)

#print axioms extract
end Erdos657.Geometry.Bands
