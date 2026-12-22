import Erdos657.Core
import Erdos657.SmallDifference
import Mathlib.Tactic.LinearCombination

/-!
# Large subsets span the split plane

The only physical covariance consequence used for reconstruction follows
from triangle removal. A set on a split-coordinate line has a scalar
projection whose squared differences are a common multiple of the original
squared distances. Its difference set is small, but properness forbids
three-term progressions.
-/

namespace Erdos657.Core
open Finset Rigidity SmallDifference
open scoped Pointwise
noncomputable section

variable {G P : Finset Point} {W : Finset G} {o e : G}

private theorem line_projection (he : e ≠ o) (hw : 1 < W.card)
    (h : ¬Spans (split (array o e)) W) :
    ∃ (z : G → ℂ) (k : ℂ), Function.Injective z ∧ k ≠ 0 ∧
      ∀ i ∈ W, ∀ j ∈ W, (z i - z j) ^ 2 = k * (d i j : ℂ) := by
  let Q := array o e
  let v := (SplitField Q).val
  let z (i : G) := v (split Q i).1
  let w (i : G) := v (split Q i).2
  let r := (d e o : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (d_ne (fun h => he (Subtype.ext h)))
  have hd (i j : G) : (z i - z j) * (w i - w j) * r = (d i j : ℂ) := by
    have hv := split_dist Q i j
    rw [distSq, map_mul, map_sub, map_sub] at hv
    change (z i - z j) * (w i - w j) = (d (Q i) (Q j) : ℂ) at hv
    rw [hv, ← scale he i j, Complex.ofReal_mul]
  have hz : Function.Injective z := by
    intro i j h
    by_contra hne
    have hij : (d i j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (d_ne (fun e => hne (Subtype.ext e)))
    exact hij (by rw [← hd, h, sub_self, zero_mul, zero_mul])
  have hw' : Function.Injective w := by
    intro i j h
    by_contra hne
    have hij : (d i j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (d_ne (fun e => hne (Subtype.ext e)))
    exact hij (by rw [← hd, h, sub_self, mul_zero, zero_mul])
  unfold Spans at h
  push Not at h
  obtain ⟨a, b, hab, t, ht⟩ := h
  have hlin (i : G) (hi : i ∈ W) : v a * z i + v b * w i = v t := by
    have eq := congrArg v (ht i hi)
    rw [map_add, map_mul, map_mul] at eq
    exact eq
  have hrel (i : G) (hi : i ∈ W) (j : G) (hj : j ∈ W) :
      v a * (z i - z j) + v b * (w i - w j) = 0 := by
    rw [mul_sub, mul_sub]
    linear_combination hlin i hi - hlin j hj
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hw
  have hab' : v a ≠ 0 ∨ v b ≠ 0 :=
    hab.imp ((map_ne_zero_iff v v.injective).mpr) ((map_ne_zero_iff v v.injective).mpr)
  have ha : v a ≠ 0 := by
    intro ha
    have ht' := hrel i hi j hj
    rw [ha, zero_mul, zero_add] at ht'
    exact mul_ne_zero (hab'.resolve_left (not_not.mpr ha)) (sub_ne_zero.mpr (hw'.ne hij)) ht'
  have hb : v b ≠ 0 := by
    intro hb
    have ht' := hrel i hi j hj
    rw [hb, zero_mul, add_zero] at ht'
    exact mul_ne_zero ha (sub_ne_zero.mpr (hz.ne hij)) ht'
  refine ⟨z, -v b / (v a * r), hz, div_ne_zero (neg_ne_zero.mpr hb) (mul_ne_zero ha hr), ?_⟩
  intro i hi j hj
  rw [← hd, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero ha hr)]
  linear_combination (z i - z j) * r * hrel i hi j hj

private theorem free_projection (hG : G ⊆ P) (hp : Reduction.Proper P)
    {z : G → ℂ} {k : ℂ} (hk : k ≠ 0)
    (h : ∀ i ∈ W, ∀ j ∈ W, (z i - z j) ^ 2 = k * (d i j : ℂ)) :
    Free (W.image z) := by
  intro x hx y hy t ht hsum
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  obtain ⟨l, hl, rfl⟩ := mem_image.mp ht
  have hd : d j i = d j l := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ hk
    rw [← h j hj i hi, ← h j hj l hl]
    have he : z j - z i = -(z j - z l) := by linear_combination -hsum
    rw [he, neg_sq]
  have hil : i = l := Subtype.ext (pin_inj hp (hG j.2) (hG i.2) (hG l.2) hd)
  rw [← hil] at hsum
  linear_combination hsum / 2

private theorem small_projection (hG : G ⊆ P) {z : G → ℂ} {k : ℂ}
    (h : ∀ i ∈ W, ∀ j ∈ W, (z i - z j) ^ 2 = k * (d i j : ℂ)) :
    (W.image z - W.image z).card ≤ 2 * ((Shapes.distances P).card + 1) := by
  let S := insert 0 (Shapes.distances P)
  let f (r : ℝ) := k * (r : ℂ)
  refine (card_le_twice _ (S.image f) ?_).trans
    (Nat.mul_le_mul_left _ (card_image_le.trans (card_insert_le _ _)))
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨d i j, ?_, (h i hi j hj).symm⟩
  by_cases he : d i j = 0
  · exact mem_insert.mpr (.inl he)
  exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he, mem_image.mpr
    ⟨(i.val, j.val), mem_product.mpr ⟨hG i.2, hG j.2⟩, rfl⟩⟩))

theorem noncollinearity : Noncollinearity := by
  intro C
  obtain ⟨N, hN⟩ := large_difference (K := ℂ) (8 * (C + 1))
  refine ⟨4 * (N + 2), ?_⟩
  intro P hn hp hD G hG hs o e he W hw
  by_contra hc
  obtain ⟨z, k, hz, hk, h⟩ := line_projection he (by omega) hc
  have hfree := free_projection hG hp hk h
  have hsmall := small_projection hG h
  have hcard := card_image_of_injective W hz
  have hbig := hN _ (by omega : N ≤ (W.image z).card) hfree
  have hsize : P.card ≤ 4 * (W.image z).card := by omega
  have hmul := Nat.mul_le_mul_left C hsize
  rw [show 8 * (C + 1) * (W.image z).card =
      2 * (C * (4 * (W.image z).card)) + 8 * (W.image z).card by ring] at hbig
  omega

/-- The two outstanding geometric estimates suffice for the actual core
reduction, with no separate line or covariance hypothesis. -/
theorem core_of_packing_and_separation (pack : Packing) (sep : Separation) :
    Reduction.CoreReduction :=
  core_of_estimates noncollinearity pack sep

end
end Erdos657.Core
