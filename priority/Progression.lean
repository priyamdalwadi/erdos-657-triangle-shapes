import FiniteTools

/-!
# Quantitative difference growth from the progression estimate

This argument uses three intermediate lemmas of ThVerg's public submission
`a54e93325ec039af055f540cb08535eec0e81702`, as restricted to the prefix `FiniteTools`.
The interval estimate is `Nr.Cr.Vn.iU` and the two finite modeling lemmas
are `Nr.Cr.HK.sR` and `Nr.Cr.HK.pR`. The model size calculation follows
the argument of `Nr.Cr.HK.gr`, keeping the parameter `r` explicit.

We project a finite subset of a rational vector space to the integers
by a rational linear functional and a common denominator. This preserves
the full size of the set without increasing the difference count.
-/

namespace Erdos657.Progression

open Finset
open scoped Pointwise

section Model

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq V]

/-- Avoid all the nonzero members of a finite set in the kernel. -/
private theorem separating (S : Finset V) :
    ∃ f : V →ₗ[ℚ] ℚ, ∀ x ∈ S, x ≠ 0 → f x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨f, hf⟩ := ih
    by_cases ha : a = 0
    · refine ⟨f, fun x hx h => hf x ?_ h⟩
      exact (mem_insert.mp hx).resolve_left (fun e => h (e.trans ha))
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℚ ha
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert a S).image fun x => -f x / g x)
    refine ⟨f + t • g, ?_⟩
    intro x hx hn he
    change f x + t * g x = 0 at he
    by_cases hz : g x = 0
    · have hx' : x ∈ S := (mem_insert.mp hx).resolve_left (by rintro rfl; exact hg hz)
      exact hf x hx' hn (by simpa [hz] using he)
    apply ht
    exact mem_image.mpr ⟨x, hx, (div_eq_iff hz).mpr (by linarith)⟩

/-- Model a progression-free set by integers using exact equalities. -/
theorem integer_model (A : Finset V) (hA : ThreeAPFree (A : Set V)) :
    ∃ B : Finset ℤ, ThreeAPFree (B : Set ℤ) ∧ B.card = A.card ∧
      (B - B).card ≤ (A - A).card := by
  obtain ⟨f, hf⟩ := separating (A + A - (A + A))
  let d := IsLocalization.commonDenom (nonZeroDivisors ℤ) A f
  let g (x : V) := if h : x ∈ A then
    IsLocalization.integerMultiple (nonZeroDivisors ℤ) A f ⟨x, h⟩ else 0
  have hg (x : V) (hx : x ∈ A) : algebraMap ℤ ℚ (g x) = d • f x := by
    simp only [g, dif_pos hx]
    exact IsLocalization.map_integerMultiple (nonZeroDivisors ℤ) A f ⟨x, hx⟩
  have hreflect : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      g x + g z = g y + g y → x + z = y + y := by
    intro x hx y hy z hz h
    have he := congrArg (algebraMap ℤ ℚ) h
    rw [map_add, map_add, hg x hx, hg z hz, hg y hy, ← smul_add, ← smul_add] at he
    have he' := (IsLocalization.smul_bijective ℚ d).injective he
    by_contra hn
    exact hf _ (sub_mem_sub (add_mem_add hx hz) (add_mem_add hy hy)) (sub_ne_zero.mpr hn)
      (by rw [map_sub, map_add, map_add, he', sub_self])
  obtain ⟨hfree, hsize⟩ := Nr.Cr.HK.pR hA hreflect
  refine ⟨A.image g, hfree, hsize, ?_⟩
  let S := (A - A).image fun x => d • f x
  refine le_trans (card_le_card_of_injOn (t := S) (algebraMap ℤ ℚ) ?_
    (IsFractionRing.injective ℤ ℚ).injOn) card_image_le
  intro u hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hu
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨a - b, sub_mem_sub ha hb, by
    simp only [map_sub, hg a ha, hg b hb, smul_sub]⟩

end Model

/-- Compress the integer set into an interval of length five times the
size of the fourfold sum-difference set, plus one. -/
private theorem interval_model (B : Finset ℤ) (hB : ThreeAPFree (B : Set ℤ)) :
    ∃ T : Finset ℕ, ThreeAPFree (T : Set ℕ) ∧ T.card = B.card ∧
      T ⊆ range (5 * (B + B - (B + B)).card + 1) := by
  let S := B + B - (B + B)
  obtain ⟨f, hf, hreflect⟩ := Nr.Cr.HK.sR (S := S) (m := 5 * S.card + 1) (Nat.lt_succ_self _)
  have h : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, f x + f z = f y + f y → x + z = y + y :=
    fun x hx y hy z hz => hreflect x z y y (sub_mem_sub (add_mem_add hx hz) (add_mem_add hy hy))
  obtain ⟨ht, hsize⟩ := Nr.Cr.HK.pR hB h
  refine ⟨B.image f, ht, hsize, ?_⟩
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (hf a)

private theorem fourfold_bound (B : Finset ℤ) (hne : B.Nonempty) :
    (B + B - (B + B)).card * B.card ^ 3 ≤ (B - B).card ^ 4 := by
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hne B 2 2
  rw [two_nsmul] at h
  have hn : (B.card : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne'
  have hbound : ((B + B - (B + B)).card : ℚ≥0) * (B.card : ℚ≥0) ^ 3 ≤
      ((B - B).card : ℚ≥0) ^ 4 := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (B.card : ℚ≥0) ^ 3)).trans_eq ?_
    rw [show 2 + 2 = (4 : ℕ) by decide]
    field_simp
  exact_mod_cast hbound

/-- ThVerg's progression estimate with its explicit parameter retained.
The factor eleven absorbs the two rounding terms in the interval model. -/
theorem integer_growth (B : Finset ℤ) {r : ℕ}
    (hB : ThreeAPFree (B : Set ℤ)) (hr : 500 ≤ r) (hn : 2 ^ (r ^ 100) ≤ B.card) :
    2 ^ r * B.card ^ 4 ≤ 11 * (B - B).card ^ 4 := by
  obtain ⟨T, ht, hsize, hsub⟩ := interval_model B hB
  let S := B + B - (B + B)
  have hm : B.card ≤ 5 * S.card + 1 := by
    simpa only [card_range, hsize] using card_le_card hsub
  have hlarge : r < B.card :=
    (Nat.lt_two_pow_self (n := r)).trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_self_pow (by decide : 100 ≠ 0) r)).trans hn)
  have hprog : 2 ^ r * T.card < 2 * (5 * S.card + 1) + 1 :=
    Nr.Cr.Vn.iU hr (hn.trans hm) hsub ht
  rw [hsize] at hprog
  have hcount : 2 ^ r * B.card ≤ 11 * S.card := by omega
  calc
    _ = 2 ^ r * B.card * B.card ^ 3 := by ring
    _ ≤ 11 * S.card * B.card ^ 3 := Nat.mul_le_mul_right _ hcount
    _ = 11 * (S.card * B.card ^ 3) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (fourfold_bound B (card_pos.mp (by omega)))

/-- Uniform in the rational vector space. In particular this applies to
complex sets and to Cartesian planes over any characteristic-zero field. -/
theorem difference_growth {V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq V]
    (U : Finset V) {r : ℕ}
    (hU : ThreeAPFree (U : Set V)) (hr : 500 ≤ r) (hn : 2 ^ (r ^ 100) ≤ U.card) :
    2 ^ r * U.card ^ 4 ≤ 11 * (U - U).card ^ 4 := by
  obtain ⟨B, hB, he, hd⟩ := integer_model U hU
  have h := integer_growth B hB hr (hn.trans_eq he.symm)
  rw [he] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))

end Erdos657.Progression

#print axioms Erdos657.Progression.difference_growth
