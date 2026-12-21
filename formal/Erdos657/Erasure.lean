import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite inequalities for the recovery argument

All logarithms are natural. The distribution on a conditional fibre is
specified on its positive support. A predictor may put some of its mass
outside that support. The existence of the site labels and the information
identities used to pass between fibres are separate questions.
-/

open Finset
namespace Erdos657.Erasure

noncomputable def entropy {α : Type*} (s : Finset α) (p : α → ℝ) :=
  ∑ a ∈ s, p a * (-Real.log (p a))

/-- Cross entropy dominates entropy. A successful deterministic prediction
has cost zero. On failure the predicting distribution may have larger support. -/
theorem prediction {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ a ∈ s, 0 < p a) (hq : ∀ a ∈ s, 0 < q a)
    (mass : ∑ a ∈ s, p a = 1) (sub : ∑ a ∈ s, q a ≤ 1) :
    entropy s p ≤ ∑ a ∈ s, p a * (-Real.log (q a)) := by
  have aux : ∀ a ∈ s, p a * (-Real.log (p a)) ≤
      p a * (-Real.log (q a)) + (q a - p a) := by
    intro a ha
    have hx := hp a ha
    have hy := hq a ha
    have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub (p a) (q a / p a) 1, mul_div_cancel₀ _ hx.ne'] at h'
    linarith
  unfold entropy
  have h := sum_le_sum aux
  rw [sum_add_distrib, sum_sub_distrib, mass] at h
  linarith

theorem entropy_le_log_card {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 < p a) (mass : ∑ a ∈ s, p a = 1) :
    entropy s p ≤ Real.log s.card := by
  have hs : (0 : ℝ) < s.card := by
    have hn : s.Nonempty := by
      by_contra! hem
      simp [hem] at mass
    exact_mod_cast card_pos.mpr hn
  have h := prediction s p (fun _ => (s.card : ℝ)⁻¹) hp
    (fun _ _ => inv_pos.mpr hs) mass (by simp [hs.ne'])
  simpa only [Real.log_inv, neg_neg, ← sum_mul, mass, one_mul] using h

/-- E indexes the ordered pairs (X,Y), V the places. The entry I e v is
fixed once e is fixed. The set of Z giving a charged failure can vary with
both e and v. No factor depending on the number of places is introduced. -/
theorem charge {α β γ : Type*} (E : Finset α) (V : Finset β) (bad : α → β → Finset γ)
    (I : α → β → ℝ) {M L : ℝ} (hM : 0 ≤ M)
    (hI : ∀ e ∈ E, ∀ v ∈ V, 0 ≤ I e v)
    (bound : ∀ e ∈ E, ∀ v ∈ V, ((bad e v).card : ℝ) ≤ M)
    (budget : ∑ e ∈ E, ∑ v ∈ V, I e v ≤ L) :
    (∑ e ∈ E, ∑ v ∈ V, ∑ _z ∈ bad e v, I e v) ≤ M * L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left budget hM)
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (bound e he v hv) (hI e he v hv)

/-- Normalization for a uniformly chosen ordered triple of distinct points.
The bound also applies if the cost on a bad triple is only an upper estimate. -/
theorem per_pin {α β γ : Type*} (E : Finset α) (V : Finset β) (bad : α → β → Finset γ)
    (I : α → β → ℝ) {n ε N : ℝ} (hn : 2 < n) (hε : 0 ≤ ε) (hE : E.Nonempty)
    (hI : ∀ e ∈ E, ∀ v ∈ V, 0 ≤ I e v)
    (bound : ∀ e ∈ E, ∀ v ∈ V, ((bad e v).card : ℝ) ≤ 2*ε*n)
    (budget : ∑ e ∈ E, ∑ v ∈ V, I e v ≤ E.card * (2*N)) :
    (∑ e ∈ E, ∑ v ∈ V, ∑ _z ∈ bad e v, I e v) / (E.card * (n-2)) ≤
      4*ε*N*n / (n-2) := by
  have hn' : 0 < n := by linarith
  have hp : (0 : ℝ) < E.card := by exact_mod_cast card_pos.mpr hE
  have h := charge E V bad I (by positivity) hI bound budget
  rw [div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply (div_le_iff₀ hp).mpr
  exact h.trans_eq (by ring)

/-- The margin between 11/4 and 27/10 absorbs a total loss of log(n)/20.
Here H represents the entropy before recovering the pair from its shape. -/
theorem shape_threshold {n t : ℕ} (hn : 0 < n) (ht : 0 < t) {H a b : ℝ}
    (lower : 11 / 4 * Real.log n - a ≤ H)
    (upper : H ≤ Real.log t + b) (loss : a + b ≤ Real.log n / 20) :
    n^27 ≤ t^10 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have h : (n : ℝ)^27 ≤ (t : ℝ)^10 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    norm_num
    linarith
  exact_mod_cast h

end Erdos657.Erasure
