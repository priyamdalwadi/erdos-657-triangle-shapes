import ShellBoth

/-! # Concentration relative to finitely many guard distances -/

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


def reach (X Y : Plane K → ℂ) (T : Finset (Plane K)) (x : Plane K) : ℝ :=
  if h : T.Nonempty then T.inf' h (gap X Y x) else 0

theorem reach_pos (X Y : Plane K → ℂ) (T : Finset (Plane K)) (x : Plane K) :
    0 ≤ reach X Y T x := by
  unfold reach
  split
  · exact le_inf' _ _ (fun z _ => (norm_nonneg _).trans (le_max_left _ _))
  exact le_rfl

theorem reach_le (X Y : Plane K → ℂ) (x : Plane K) (ho : o ∈ T) :
    reach X Y T x ≤ gap X Y x o := by
  rw [reach,dite_eq_left (show T.Nonempty from ⟨o,ho⟩)]
  exact inf'_le _ ho

theorem le_reach (ht : T.Nonempty) (h : ∀ z ∈ T, r ≤ gap X Y x z) :
    r ≤ reach X Y T x := by
  rw [reach,dite_eq_left ht]
  exact le_inf' _ _ h

def localBall (X Y : Plane K → ℂ) (U T : Finset (Plane K)) (r : ℝ) (x : Plane K) :=
  ball X Y U x (r * reach X Y T x)

variable {f : ℕ → ℝ}

theorem local_mass (C I H : ℕ) (hf : ∀ j, 0 < f j) :
    ∃ N n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      let X := horizontal σ s t
      let Y := vertical σ s t
      ∀ T ⊆ U, T.Nonempty → T.card ≤ H → ∀ S ⊆ U, P.card ≤ I*S.card →
      ∃ J ≤ N, ∃ A ⊆ S, P.card ≤ J*A.card ∧
        ∀ z ∈ A, P.card ≤ J*(localBall X Y U T (f J) z).card := by
  obtain ⟨L,m,get⟩ := many_shells C I (H+1)
  obtain ⟨N,n,τ,hτ,rule⟩ := joint_chunk C (I+L) (f := fun j => f j/6)
    (fun j => div_pos (hf j) (by norm_num))
  refine ⟨N,n+m+1,min (τ/12) (1/2),by positivity,?_⟩
  intro K P U V σ s t o e a b d w X Y T ts nt tm S ss sm
  have big := w.large
  have pos : 0 < P.card := by omega
  have ne {J : ℕ} {W : Finset (Plane K)} (h : P.card ≤ J*W.card) : W.Nonempty := by
    apply card_pos.mp
    by_contra! l
    rw [show W.card = 0 by omega,mul_zero] at h
    omega
  obtain ⟨W,ws,wm,bands⟩ := get K P S T (by omega) w.proper w.few
    (ss.trans w.left) sm (ts.trans w.left) (by omega) σ s t w.fst w.snd
  obtain ⟨c,hc,r,hr,box,far⟩ := bands.choose nt
  have cu := ts hc
  have sub := ws.trans ss
  have le : 3*r ≤ 6*a := by
    obtain ⟨z,hz⟩ := ne wm
    have u := (far z hz c hc).trans (gap_in_box w.box (sub hz) cu)
    linarith only [u]
  have win := w.recenter (N := n) (J := I+L) (τ := τ) (by omega)
    (by linarith only [min_le_left (τ/12) (1/2 : ℝ)]) (min_le_right _ _)
    (Nat.le_add_right _ _) cu sub (wm.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    (by positivity : 0 < 3*r) le box
  obtain ⟨J,hJ,x,hx,A,ha,ma,disc⟩ := rule win
  refine ⟨J,hJ,A,ha.trans ws,ma,?_⟩
  intro z hz
  refine ma.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro y hy
  refine mem_filter.mpr ⟨sub (ha hy),?_⟩
  have le := le_reach nt (far z (ha hz))
  refine (gap_in_box disc hy hz).trans ?_
  have up := mul_le_mul_of_nonneg_left le (hf J).le
  linarith only [up]

#print axioms local_mass
end Erdos657.Geometry.Shells
