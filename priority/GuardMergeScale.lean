import ShellPartition

/-!
# A gap between a finite number of representative distances

A separate scale can be chosen at each representative. This only
requires one candidate annulus per representative, plus one.
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset
open scoped Classical

theorem empty_annulus {ι : Type} {i : ℕ} (A : Finset ι) (cnt : A.card ≤ i)
    (f : ι → ℝ) {c m : ℝ} (hc : 1 ≤ c) (hm : 0 ≤ m) :
    ∃ a : ℝ, 1 ≤ a ∧ a ≤ c^i ∧ ∀ z ∈ A, f z ≤ a*m ∨ c*(a*m) < f z := by
  let bad (z : ι) := (range (i+1)).filter fun j => c^j*m < f z ∧ f z ≤ c*(c^j*m)
  have one (z : ι) : (bad z).card ≤ 1 := by
    have mono (j k : ℕ) (hj : j ∈ bad z) (hk : k ∈ bad z) : k ≤ j := by
      by_contra! h
      have l : c*(c^j*m) ≤ c^k*m := by
        rw [← mul_assoc,← pow_succ']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc h) hm
      exact (mem_filter.mp hk).2.1.not_ge ((mem_filter.mp hj).2.2.trans l)
    exact card_le_one.mpr fun _ hj _ hk => le_antisymm (mono _ _ hk hj) (mono _ _ hj hk)
  have nsub : ¬ range (i+1) ⊆ A.biUnion bad := by
    intro e
    have h := ((card_le_card e).trans card_biUnion_le).trans (sum_le_sum fun z _ => one z)
    rw [card_range,sum_const,smul_eq_mul,mul_one] at h
    omega
  obtain ⟨j,hj,no⟩ := not_subset.mp nsub
  refine ⟨c^j,one_le_pow₀ hc,pow_le_pow_right₀ hc (Nat.le_of_lt_succ (mem_range.mp hj)),?_⟩
  intro z hz
  by_contra! e
  exact no (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hj,e⟩⟩)

def mergeScale (B : ℝ) (i : ℕ) : ℝ := 1/(16*(8*B)^i)

theorem mergeScale_pos {B : ℝ} (hb : 3 ≤ B) (i : ℕ) : 0 < mergeScale B i := by
  have h : 0 < B := by linarith
  unfold mergeScale
  positivity

theorem mergeScale_small {B : ℝ} (hb : 3 ≤ B) (i : ℕ) :
    8 * mergeScale B i ≤ 1 ∧ 8 * (8*B)^i * mergeScale B i < 1 := by
  have h : 1 ≤ (8*B)^i := one_le_pow₀ (by linarith)
  have p : 0 < (8*B)^i := by linarith
  unfold mergeScale
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem merge_bound {B m n t a d e : ℝ}
    (big : 3 ≤ B) (hm : 0 ≤ m) (ht : 0 < t) (small : 8*t ≤ 1)
    (ha : 1 ≤ a) (lip : n ≤ m+d)
    (one : d ≤ e+2*(t*n)) (two : e ≤ d+2*(t*n)) (pos : 0 ≤ d)
    (gap : d ≤ a*(t*m) ∨ (8*B)*(a*(t*m)) < d)
    (near : e ≤ B*(4*(a*(t*m)))) : e ≤ 4*(a*(t*m)) := by
  have l := mul_le_mul_of_nonneg_left lip ht.le
  have s := mul_le_mul_of_nonneg_right small pos
  have m' := mul_le_mul_of_nonneg_right ha (mul_nonneg ht.le hm)
  have b := mul_le_mul_of_nonneg_right big (show 0 ≤ a*(t*m) from
    mul_nonneg (by linarith only [ha]) (mul_nonneg ht.le hm))
  rcases gap with h|h
  · linarith only [h,two,l,s,m',mul_nonneg ht.le hm]
  linarith only [one,l,s,m',h,near,b,mul_nonneg ht.le hm]

#print axioms empty_annulus
#print axioms merge_bound
end Erdos657.Geometry.Shells
