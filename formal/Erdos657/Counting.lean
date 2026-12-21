import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The combinatorial step of the proposed proof of Erdős 657, §2.
We keep natural numbers throughout. Cubing removes all fractional powers.
The forbidden relation need not be symmetric or reflexive.
-/

namespace Erdos657.Counting
open Finset

private theorem young (x y : ℕ) : 3 * x * y^2 ≤ x^3 + 2*y^3 := by
  have aux : (3 : ℤ) * x * (y:ℤ)^2 ≤ (x:ℤ)^3 + 2*(y:ℤ)^3 := by
    have h : 0 ≤ (x:ℤ) + 2 * (y:ℤ) := by omega
    nlinarith only [mul_nonneg (sq_nonneg ((x:ℤ)-y)) h]
  exact_mod_cast aux

/-- Jensen's inequality at the third power, including the empty sum. -/
theorem cube_sum {α : Type*} (S : Finset α) (f : α → ℕ) :
    (∑ i ∈ S, f i)^3 ≤ S.card^2 * ∑ i ∈ S, (f i)^3 := by
  by_cases h : S.card = 0
  · simp [card_eq_zero.mp h]
  let A := ∑ i ∈ S, f i
  let q := S.card
  have hp : 0 < q := Nat.pos_of_ne_zero h
  have h₁ : 3 * (q * A^3) ≤ q^3 * (∑ i ∈ S, (f i)^3) + 2 * (q * A^3) := by
    calc
      _ = ∑ i ∈ S, (3 * (q * f i) * A^2) := by
        rw [← sum_mul, ← mul_sum, ← mul_sum]
        change _ = 3 * (q * A) * A^2
        ring
      _ ≤ ∑ i ∈ S, ((q * f i)^3 + 2 * A^3) := sum_le_sum fun i _ => young _ _
      _ = _ := by
        simp only [sum_add_distrib, mul_pow, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id]
        dsimp only [q]
  apply Nat.le_of_mul_le_mul_left _ hp
  change q * A^3 ≤ q * (q^2 * ∑ i ∈ S, f i ^ 3)
  rw [← mul_assoc, ← pow_succ', show 2+1 = (3:ℕ) from rfl]
  omega

variable {α : Type*}

private theorem sum_floor {U T : Finset α} {f : α → ℕ} {k r : ℕ}
    (sub : U ⊆ T) (size : r ≤ U.card) (h : ∀ i ∈ U, k ≤ f i) :
    r * k ≤ ∑ i ∈ T, f i := by
  calc
    _ ≤ U.card * k := Nat.mul_le_mul_right _ size
    _ = ∑ _i ∈ U, k := by simp
    _ ≤ ∑ i ∈ U, f i := sum_le_sum h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

private theorem sum_ceil {T : Finset α} {f : α → ℕ} {k : ℕ}
    (h : ∀ i ∈ T, f i ≤ k) : (∑ i ∈ T, f i) ≤ T.card * k := by
  simpa using sum_le_sum h

variable [DecidableEq α]

/-- Count ordered compatible triples at one center, then over all centers. -/
theorem truncated_moment (S : Finset α) (N F : α → Finset α) (B : ℕ)
    (hN : ∀ c ∈ S, N c ⊆ S) (hF : ∀ b ∈ S, (F b).card ≤ 3)
    (hcommon : ∀ b ∈ S, ∀ d ∈ S, ∀ e ∈ S, d ∉ F b → e ∉ F b → e ∉ F d →
      (S.filter fun c => b ∈ N c ∧ d ∈ N c ∧ e ∈ N c).card ≤ B) :
    (∑ c ∈ S, ((N c).card - 6)^3) ≤ S.card^3 * B := by
  let T := S ×ˢ (S ×ˢ S)
  let W : α → α × α × α → ℕ := fun c t =>
    if t.2.1 ∉ F t.1 ∧ t.2.2 ∉ F t.1 ∧ t.2.2 ∉ F t.2.1 then
      if t.1 ∈ N c ∧ t.2.1 ∈ N c ∧ t.2.2 ∈ N c then 1 else 0
    else 0
  calc
    _ ≤ ∑ c ∈ S, ∑ t ∈ T, W c t := by
      apply sum_le_sum
      intro c hc
      let r := (N c).card - 6
      change r^3 ≤ ∑ t ∈ S ×ˢ (S ×ˢ S), W c t
      rw [sum_product, show r^3 = r * (r * (r * 1)) by ring]
      apply sum_floor (hN c hc) (Nat.sub_le _ 6)
      intro b hb
      have h₁ := hF b (hN c hc hb)
      rw [sum_product]
      have hdsize : r ≤ (N c \ F b).card :=
        le_trans (Nat.sub_le_sub_left (by omega : (F b).card ≤ 6) _) (le_card_sdiff _ _)
      apply sum_floor (Subset.trans sdiff_subset (hN c hc)) hdsize
      intro d hd
      obtain ⟨hd, hdb⟩ := mem_sdiff.mp hd
      have h₂ := hF d (hN c hc hd)
      have hu : (F b ∪ F d).card ≤ 6 := le_trans (card_union_le _ _) (by omega)
      have hesize : r ≤ (N c \ (F b ∪ F d)).card :=
        le_trans (Nat.sub_le_sub_left hu _) (le_card_sdiff _ _)
      apply sum_floor (Subset.trans sdiff_subset (hN c hc)) hesize
      intro e he
      obtain ⟨he, he'⟩ := mem_sdiff.mp he
      have heb : e ∉ F b := fun h => he' (mem_union.mpr (.inl h))
      have hed : e ∉ F d := fun h => he' (mem_union.mpr (.inr h))
      simp [W, hb, hd, he, hdb, heb, hed]
    _ = ∑ t ∈ T, ∑ c ∈ S, W c t := sum_comm
    _ ≤ T.card * B := by
      apply sum_ceil
      rintro ⟨b,d,e⟩ ht
      obtain ⟨hb,hd,he⟩ : b ∈ S ∧ d ∈ S ∧ e ∈ S := by simpa [T] using ht
      by_cases H : d ∉ F b ∧ e ∉ F b ∧ e ∉ F d
      · simp only [W, if_pos H, sum_boole, Nat.cast_id]
        exact hcommon b hb d hd e he H.1 H.2.1 H.2.2
      · simp [W, H]
    _ = _ := by simp only [T, card_product]; ring

/-- An integral form of the sharp excess bound. -/
theorem degree_excess (S : Finset α) (N F : α → Finset α) (B : ℕ)
    (hN : ∀ c ∈ S, N c ⊆ S) (hF : ∀ b ∈ S, (F b).card ≤ 3)
    (hcommon : ∀ b ∈ S, ∀ d ∈ S, ∀ e ∈ S, d ∉ F b → e ∉ F b → e ∉ F d →
      (S.filter fun c => b ∈ N c ∧ d ∈ N c ∧ e ∈ N c).card ≤ B) :
    ((∑ c ∈ S, (N c).card) - 6*S.card)^3 ≤ B * S.card^5 := by
  have hl : (∑ c ∈ S, (N c).card) ≤ 6*S.card + ∑ c ∈ S, ((N c).card - 6) := by
    calc
      _ ≤ ∑ c ∈ S, (6 + ((N c).card - 6)) := sum_le_sum (by intros; omega)
      _ = _ := by rw [sum_add_distrib]; simp [mul_comm]
  calc
    _ ≤ (∑ c ∈ S, ((N c).card - 6))^3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ _ := cube_sum S _
    _ ≤ S.card^2 * (S.card^3 * B) :=
        Nat.mul_le_mul_left _ (truncated_moment S N F B hN hF hcommon)
    _ = _ := by ring

end Erdos657.Counting
