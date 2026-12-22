import ShellThin

/-! # Paying for all discarded points from a prescribed remaining population -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


theorem chain_budget (J D q : ℕ) (m : ℕ → ℕ) (cap : m 0 ≤ J*q) :
    ∃ i < D*J+1, D*m i ≤ D*m (i+1) + q := by
  by_contra! h
  let k := D*J+1
  have lower (i : ℕ) (hi : i ≤ k) : D*m i + i*(q+1) ≤ D*m 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : D*m (i+1) + q < D*m i := h i hi
      have prev := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have endp := lower k le_rfl
  have start : D*m 0 ≤ D*J*q := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ cap
  have e : k*(q+1) = D*J*q + q + k := by unfold k; ring
  have hk : 0 < k := Nat.succ_pos _
  omega

theorem budget_ring (h : 1 ≤ B) (hr : 0 < r) (D : ℕ)
    (hm : P.card ≤ J*(ball X Y S x (scale B r (D*J+1))).card)
    (hu : U ⊆ P) :
    ∃ z : ℝ, 0 < z ∧ B*z ≤ r/3 ∧ P.card ≤ J*(ball X Y S x z).card ∧
    D*(ball X Y U x (B*z)).card ≤ D*(ball X Y U x z).card + (ball X Y S x z).card := by
  let m (i) := (ball X Y U x (scale B r i)).card
  obtain ⟨i,hi,step⟩ := chain_budget J D _ m
    ((card_le_card (ball_subset.trans hu)).trans hm)
  have pos : 0 < B := by linarith
  have le : (ball X Y S x (scale B r (D*J+1))).card ≤ (ball X Y S x (scale B r (i+1))).card := card_le_card (ball_mono (scale_anti h hr hi))
  refine ⟨scale B r (i+1),by unfold scale; positivity,?_,
    hm.trans (Nat.mul_le_mul_left _ le),?_⟩
  · rw [scale_step h]
    exact (scale_anti h hr (Nat.zero_le i)).trans_eq (by simp [scale])
  rw [scale_step h]
  exact step.trans (Nat.add_le_add_left le _)

#print axioms budget_ring
variable {f : ℕ → ℝ}

theorem isolated_in (C I H D : ℕ) (hf : ∀ j, 1 ≤ f j) :
    ∃ N n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      let X := horizontal σ s t
      let Y := vertical σ s t
      ∀ S ⊆ U, P.card ≤ I*S.card →
      ∃ J ≤ N, ∃ x ∈ S, ∃ r : ℝ, 0 < r ∧
        P.card ≤ J*(ball X Y S x r).card ∧
        H*(ball X Y U x (f J*r)).card ≤ U.card ∧
        D*(ball X Y U x (f J*r)).card ≤ D*(ball X Y U x r).card + (ball X Y S x r).card := by
  let g (j) := scale (f j) 1 (D*j+1)
  have hg (j) : 0 < g j := by
    have pos : 0 < f j := lt_of_lt_of_le zero_lt_one (hf j)
    unfold g scale
    positivity
  obtain ⟨N,n,η,hη,rule⟩ := thin_disk C I H hg
  refine ⟨N,n,η,hη,?_⟩
  intro K P U V σ s t o e a b d w X Y S ss sm
  obtain ⟨J,hJ,x,hx,r,hr,mass,limit⟩ := rule w S ss sm
  rw [show g J*r = scale (f J) r (D*J+1) by unfold g scale; ring] at mass
  obtain ⟨ρ,hρ,le,hm,cost⟩ := budget_ring (hf J) hr D mass w.left
  exact ⟨J,hJ,x,hx,ρ,hρ,hm,(Nat.mul_le_mul_left _ (card_le_card
    (ball_mono le))).trans limit,cost⟩

#print axioms isolated_in
end Erdos657.Geometry.Shells
