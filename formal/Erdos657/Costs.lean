import Erdos657.Decoder

/-!
# From conditional costs to the cost of a uniformly sampled triple

Every first point admits the same number of ordered completions. The fraction
of triples whose first point is exceptional is therefore the fraction of
exceptional points, even when the price depends on the first displacement.
-/

namespace Erdos657.Lower

open Finset Real Erdos657.Shapes

variable {K : Subfield ℝ} {P E : Finset (Plane K)}

/-- Sum over the first two sites and then over all legal third sites. -/
theorem sum_triples_erase (P : Finset (Plane K)) (f : Tri K → ℝ) :
    (∑ t ∈ triples P, f t) =
      ∑ x ∈ P, ∑ y ∈ P.erase x, ∑ z ∈ (P.erase x).erase y, f (x, y, z) := by
  unfold triples
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  have erase_eq : P.erase x = P.filter (fun y => x ≠ y) := by
    ext y
    simp [ne_comm, and_comm]
  rw [sum_product, erase_eq, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x ≠ y
  · have third : (P.filter fun z => x ≠ z).erase y =
        P.filter (fun z => x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
      ext z
      simp only [mem_filter, mem_erase]
      exact ⟨fun hz => ⟨hz.2.1, h, hz.2.2, hz.1.symm⟩,
        fun hz => ⟨hz.2.2.2.symm, hz.1, hz.2.2.1⟩⟩
    rw [if_pos h, third, sum_filter]
    rfl
  · simp [h]

/-- The first marginal of uniform sampling without replacement is uniform. -/
theorem sum_triples_first (P : Finset (Plane K)) (f : Plane K → ℝ) :
    (∑ t ∈ triples P, f t.1) =
      (((P.card - 1 : ℕ) : ℝ) * (P.card - 2 : ℕ)) * ∑ x ∈ P, f x := by
  rw [sum_triples_erase, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have inner : ∀ y ∈ P.erase x, (∑ _z ∈ (P.erase x).erase y, f x) =
      ((P.card - 2 : ℕ) : ℝ) * f x := by
    intro y hy
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hy, card_erase_of_mem hx, Nat.sub_sub]
  rw [sum_congr rfl inner, sum_const, nsmul_eq_mul, card_erase_of_mem hx, mul_assoc]

private theorem exceptional_cost (hn : 6 ≤ P.card) (hsub : E ⊆ P)
    (hsmall : E.card * 10000 ≤ P.card) :
    (∑ x ∈ P, if x ∈ E then 2 * log P.card else log P.card / 1000) ≤
      ∑ _x ∈ P, log P.card / 250 := by
  have hl : 0 ≤ log P.card := log_nonneg (by exact_mod_cast (show 1 ≤ P.card by omega))
  have hc : (E.card : ℝ) * 10000 ≤ P.card := by exact_mod_cast hsmall
  have he : P.filter (fun x => x ∈ E) = E := by
    ext x
    exact mem_filter.trans ⟨And.right, fun hx => ⟨hsub hx, hx⟩⟩
  calc
    _ ≤ ∑ x ∈ P, ((if x ∈ E then 2 * log P.card else 0) + log P.card / 1000) := by
      refine sum_le_sum fun x _ => ?_
      by_cases h : x ∈ E <;> simp only [h, if_true, if_false] <;> linarith only [hl]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, he]
      simp only [sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hc hl, mul_nonneg (Nat.cast_nonneg P.card) hl]

/-- An average price bound and conditional bounds on the third site control
the full average. Neither the costs nor the prices need be nonnegative. -/
theorem average_triple_cost (c : Tri K → ℝ) (p : Plane K → ℝ)
    (hn : 6 ≤ P.card) (hsub : E ⊆ P) (hsmall : E.card * 10000 ≤ P.card)
    (hprice : (∑ t ∈ triples P, p (output t).1) ≤ (triples P).card * (log P.card / 1000))
    (hrow : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      (∑ z ∈ (P.erase x).erase y, c (x, y, z)) ≤
        ((P.erase x).erase y).card * (p (y - x) +
          (if x ∈ E then 2 * log P.card else log P.card / 1000))) :
    (∑ t ∈ triples P, c t) / (triples P).card ≤ log P.card / 200 := by
  let q (x : Plane K) := if x ∈ E then 2 * log P.card else log P.card / 1000
  have htotal : (∑ t ∈ triples P, c t) ≤ ∑ t ∈ triples P, (p (output t).1 + q t.1) := by
    rw [sum_triples_erase, sum_triples_erase]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    change _ ≤ ∑ _z ∈ (P.erase x).erase y, (p (y - x) + q x)
    rw [sum_const, nsmul_eq_mul]
    exact hrow x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  have hq : (∑ t ∈ triples P, q t.1) ≤ ∑ _t ∈ triples P, log P.card / 250 := by
    rw [sum_triples_first, sum_triples_first P (fun _ => log P.card / 250)]
    exact mul_le_mul_of_nonneg_left (exceptional_cost hn hsub hsmall) (by positivity)
  have ht : (0 : ℝ) < (triples P).card := by
    exact_mod_cast card_pos.mpr (triples_nonempty (P := P) (by omega))
  rw [sum_add_distrib] at htotal
  rw [sum_const, nsmul_eq_mul] at hq
  rw [div_le_iff₀ ht]
  linarith only [htotal, hprice, hq]

end Erdos657.Lower
