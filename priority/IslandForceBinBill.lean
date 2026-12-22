import IslandForceBinCredit

/-!
# Entropy bound at one split

Visible candidate populations pack disjointly. When the early targets
occupy at most three quarters of the parent and the late visible sources
at most one eighth, the split saves a fixed amount per match.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V U : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I L : ℕ}

variable {b t n c s m z : ℝ}

theorem credit_bound (hb : 0 < b) (ht : 0 < t) (hn : 0 < n)
    (hc : 0 < c) (hs : 0 < s) (hm : 0 < m)
    (sub : c ≤ b) (drop : 2*s ≤ t) (bad early : Prop) :
    m*(credit c s m - credit b t n - toll t s bad) ≤ n * (
      (if ¬bad then c/b else 0) + (if ¬bad ∧ ¬early then c/b else 0)/2 +
      (s/t)/32768 + (2/3)*(s/t) + (if early then s/t else 0)/3 - 2) +
      2*(n-m) := by
  let k : ℝ := if early then 1 else 3/2
  have hk : 0 < k := by unfold k; split <;> norm_num
  refine (credit_step hb ht hn hc hs hm hk drop bad).trans ?_
  rw [show ∀ a : ℝ, n*(a-2) + 2*(n-m) = n*a-2*m by intro a; ring]
  refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ hn.le) le_rfl
  have tiny : 0 ≤ s/t := by positivity
  have loss := mul_le_mul_of_nonneg_left (show c/b ≤ 1 by
    rwa [div_le_iff₀ hb,one_mul]) tiny
  unfold k factor
  by_cases a : bad <;> by_cases e : early <;> simp only [a,e,not_true_eq_false,
    not_false_eq_true,true_and,false_and,ite_false,ite_true] <;> linarith only [tiny,loss]

set_option maxHeartbeats 750000 in
theorem bill (R : Finset α) (c s m : α → ℝ) (bad early : α → Prop)
    (hb : 0 < b) (ht : 0 < t) (hn : 0 < n) (hz : 0 ≤ z)
    (pos : ∀ j ∈ R, 0 < c j ∧ 0 < s j ∧ 0 < m j)
    (children : ∀ j ∈ R, c j ≤ b ∧ 2*s j ≤ t)
    (total : ∑ j ∈ R, m j = n)
    (target : ∑ j ∈ R, s j ≤ t)
    (source : ∑ j ∈ R.filter (fun j => ¬bad j), c j ≤ b)
    (low : ∑ j ∈ R.filter early, s j ≤ t - z*t/4)
    (high : ∑ j ∈ R.filter (fun j => ¬bad j ∧ ¬early j), c j ≤ z*b/8) :
    (∑ j ∈ R, m j * (credit (c j) (s j) (m j) - credit b t n - toll t (s j) (bad j))) ≤
      n * (1/32768-z/64) := by
  have a := sum_le_sum (s := R) fun j hj => credit_bound hb ht hn
    (pos j hj).1 (pos j hj).2.1 (pos j hj).2.2 (children j hj).1
    (children j hj).2 (bad j) (early j)
  refine a.trans ?_
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_div,
    ← sum_filter,total,sum_const,nsmul_eq_mul]
  have t1 : (∑ j ∈ R, s j) / t ≤ 1 := by rwa [div_le_iff₀ ht,one_mul]
  have b1 : (∑ j ∈ R.filter (fun j => ¬bad j), c j) / b ≤ 1 := by
    rwa [div_le_iff₀ hb,one_mul]
  have lo : (∑ j ∈ R.filter early, s j) / t ≤ 1-z/4 := by
    exact (div_le_iff₀ ht).mpr (low.trans_eq (by ring))
  have hi : (∑ j ∈ R.filter (fun j => ¬bad j ∧ ¬early j), c j) / b ≤ z/8 :=
    (div_le_iff₀ hb).mpr (high.trans_eq (by ring))
  linarith only [mul_le_mul_of_nonneg_left t1 hn.le,mul_le_mul_of_nonneg_left b1 hn.le,
    mul_le_mul_of_nonneg_left lo hn.le,mul_le_mul_of_nonneg_left hi hn.le,
    mul_nonneg hn.le hz]

#print axioms bill
end Erdos657.Geometry.IslandForce.Bin
