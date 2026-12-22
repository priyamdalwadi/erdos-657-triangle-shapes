import IslandForceBinPredict
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic cost of one child

A child with hidden direction can be charged to the entropy of its
target population. The charge does not involve the number of children.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V U : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I L : ℕ}

def credit (b t n : ℝ) := Real.log b + Real.log t - 2 * Real.log n

def toll (t s : ℝ) (bad : Prop) : ℝ :=
  if bad then 17 * (Real.log t - Real.log s) else 0

def factor (t s : ℝ) (bad : Prop) : ℝ :=
  if bad then s/t/65536 else 1

variable {b t n c s m k : ℝ}

theorem factor_pos (ht : 0 < t) (hs : 0 < s) (bad : Prop) :
    0 < factor t s bad := by
  unfold factor
  split <;> positivity

theorem log_factor (ht : 0 < t) (hs : 0 < s) (drop : 2*s ≤ t) (bad : Prop) :
    -toll t s bad ≤ Real.log (factor t s bad) := by
  unfold toll factor
  split
  · have l := Real.log_le_log (by positivity) drop
    rw [Real.log_mul (by norm_num) hs.ne'] at l
    have e : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
      rw [show (65536:ℝ) = 2^16 by norm_num, Real.log_pow]
      norm_num
    rw [Real.log_div (by positivity) (by norm_num), Real.log_div hs.ne' ht.ne', e]
    linarith only [l]
  simp

theorem toll_nonneg (ht : 0 < t) (hs : 0 < s) (drop : 2*s ≤ t) (bad : Prop) :
    0 ≤ toll t s bad := by
  unfold toll
  split
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.log_le_log hs (by linarith)))
  exact le_rfl

theorem credit_step (hb : 0 < b) (ht : 0 < t) (hn : 0 < n)
    (hc : 0 < c) (hs : 0 < s) (hm : 0 < m) (hk : 0 < k)
    (drop : 2*s ≤ t) (bad : Prop) :
    m*(credit c s m - credit b t n - toll t s bad) ≤
      n*(k * factor t s bad * (c/b) + (s/t)/k) - 2*m := by
  have hf := factor_pos ht hs bad
  have l := Real.log_le_sub_one_of_pos (by positivity :
    0 < k * factor t s bad * (c/b) * n / m)
  have r := Real.log_le_sub_one_of_pos (by positivity : 0 < (s/t) / k * n / m)
  rw [Real.log_div (by positivity) hm.ne',Real.log_mul (by positivity) hn.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_mul hk.ne' hf.ne',
    Real.log_div hc.ne' hb.ne'] at l
  rw [Real.log_div (by positivity) hm.ne',Real.log_mul (by positivity) hn.ne',
    Real.log_div (by positivity) hk.ne',Real.log_div hs.ne' ht.ne'] at r
  have h := add_le_add l r
  have a := mul_le_mul_of_nonneg_left h hm.le
  rw [mul_add m (_ / m - 1),mul_sub m (_ / m),mul_div_cancel₀ _ hm.ne',
    mul_sub m (_ / m),mul_div_cancel₀ _ hm.ne'] at a
  unfold credit
  linarith only [a,mul_le_mul_of_nonneg_left (log_factor ht hs drop bad) hm.le]

#print axioms credit_step
end Erdos657.Geometry.IslandForce.Bin
