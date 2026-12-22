import Erdos657.Packing
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Choosing a finite sample length and incidence precision
-/
namespace Erdos657.Geometry
open Real
noncomputable section

def threshold (L : ℝ) := exp (-0.24*L)
def smallRate (L : ℝ) := exp (-0.969*L)
def largeRate (L : ℝ) := 1/2 * exp (-0.704*L)

theorem rate_overlap {L : ℝ} (hl : 200000 ≤ L) : 5 * smallRate L ≤ threshold L ^ 4 := by
  unfold smallRate threshold
  rw [← Real.exp_nat_mul]
  have h : (5 : ℝ) ≤ exp (0.009*L) := by
    apply le_trans _ (add_one_le_exp _)
    linarith
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (congrArg Real.exp (by push_cast; ring))

theorem test_scale (H : ℕ) {B η : ℝ} (hb : 0 < B) (he : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ d^2 ≤ 0.00000001 ∧ d*B ≤ 0.00000005 ∧
    ∃ t W : ℕ, 0 < W ∧ 200000 ≤ (t : ℝ)*d^2 ∧
      H * (8134945 + 4067472 * (W : ℝ) * threshold (t*d^2)^3) <
        W * η * largeRate (t*d^2) := by
  let d := min 0.00000001 (0.00000005/B)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d^2 ≤ 0.00000001 := by
    have : d ≤ 0.00000001 := min_le_left _ _
    nlinarith
  have hb' : d*B ≤ 0.00000005 := (le_div_iff₀ hb).mp (min_le_right _ _)
  obtain ⟨t,ht⟩ := exists_nat_gt
    (max 200000 (4*4067472*(H : ℝ)/(η*0.016))/d^2)
  obtain ⟨hl,hg⟩ := max_lt_iff.mp ((div_lt_iff₀ (by positivity : 0 < d^2)).mp ht)
  let L := (t : ℝ)*d^2
  obtain ⟨W,hW⟩ := exists_nat_gt (4*8134945*(H : ℝ)/(η*exp (-0.704*L)))
  have hw : 0 < (W : ℝ) := lt_of_le_of_lt (by positivity) hW
  refine ⟨d,hd,hd',hb',t,W,by exact_mod_cast hw,hl.le,?_⟩
  have ha := (div_lt_iff₀ (by positivity : 0 < η*exp (-0.704*L))).mp hW
  have h₁ : 4*4067472*(H : ℝ) < η*exp (0.016*L) := by
    have h' : 4*4067472*(H : ℝ) < L*(η*0.016) := (div_lt_iff₀ (by positivity)).mp hg
    linarith only [h',he,mul_le_mul_of_nonneg_left (add_one_le_exp (0.016*L)) he.le]
  have h₂ := mul_lt_mul_of_pos_right h₁ (by positivity : 0 < (W : ℝ)*exp (-0.72*L))
  have e : exp (0.016*L) * exp (-0.72*L) = exp (-0.704*L) := by
    rw [← exp_add]
    congr 1
    ring
  have e' : threshold L ^ 3 = exp (-0.72*L) := by
    unfold threshold
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  change (H : ℝ) * (8134945 + 4067472 * (W : ℝ) * threshold L ^ 3) <
    W * η * largeRate L
  rw [e']
  unfold largeRate
  linarith only [ha,h₂,congrArg (fun x => η*(W : ℝ)*x) e]

end
end Erdos657.Geometry
