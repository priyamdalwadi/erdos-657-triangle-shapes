import ShellSatellite

/-! # An annular gap with loss charged to the smaller disk -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


theorem chain_drop (J D : ℕ) (m : ℕ → ℕ) (cap : m 0 ≤ J*m (D*J+1)) :
    ∃ i < D*J+1, D*m i ≤ D*m (i+1) + m (D*J+1) := by
  by_contra! h
  let k := D*J+1
  have lower (i : ℕ) (hi : i ≤ k) : D*m i + i*(m k+1) ≤ D*m 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : D*m (i+1) + m k < D*m i := h i hi
      have prev := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have endp := lower k le_rfl
  have start : D*m 0 ≤ D*J*m k := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ cap
  have e : k*(m k+1) = D*J*m k + m k + k := by unfold k; ring
  have hk : 0 < k := Nat.succ_pos _
  omega

def scale (H r : ℝ) (k : ℕ) : ℝ := (r/3)/H^k

theorem scale_anti (h : 1 ≤ B) (hr : 0 < r) : Antitone (scale B r) := by
  intro i j hij
  have pos : 0 < B := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ h hij)

theorem scale_step (h : 1 ≤ B) (r : ℝ) (i : ℕ) :
    B*scale B r (i+1) = scale B r i := by
  have pos : 0 < B := by linarith
  unfold scale
  rw [pow_succ]
  field_simp

theorem choose_ring (h : 1 ≤ B) (hr : 0 < r) (D : ℕ)
    (hm : P.card ≤ J*(ball X Y U x (scale B r (D*J+1))).card)
    (hu : U ⊆ P) :
    ∃ z : ℝ, 0 < z ∧ B*z ≤ r/3 ∧ P.card ≤ J*(ball X Y U x z).card ∧
    D*(ball X Y U x (B*z)).card ≤ (D+1)*(ball X Y U x z).card := by
  let m (i) := (ball X Y U x (scale B r i)).card
  obtain ⟨i,hi,step⟩ := chain_drop J D m
    ((card_le_card (ball_subset.trans hu)).trans hm)
  have pos : 0 < B := by linarith
  have le : m (D*J+1) ≤ m (i+1) := card_le_card (ball_mono (scale_anti h hr hi))
  refine ⟨scale B r (i+1),by unfold scale; positivity,?_,
    hm.trans (Nat.mul_le_mul_left _ le),?_⟩
  · rw [scale_step h]
    exact (scale_anti h hr (Nat.zero_le i)).trans_eq (by simp [scale])
  rw [scale_step h,Nat.succ_mul]
  exact step.trans (Nat.add_le_add_left le _)

#print axioms choose_ring
end Erdos657.Geometry.Shells
