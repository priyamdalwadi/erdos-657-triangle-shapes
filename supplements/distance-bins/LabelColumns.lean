import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-!
# Integer certificates for the two-column construction

For indices i < j < n, place point i at height 2^i, with abscissa 0
when i < a and H = 2^n otherwise. scaledSq is the squared distance
before dividing both coordinates by H. The scale cancels in comparisons.
-/
namespace Columns

def gap (i j : ℕ) := 2^j - 2^i
def across (a i j : ℕ) : Prop := i < a ∧ a ≤ j
instance (a i j : ℕ) : Decidable (across a i j) := by unfold across; infer_instance

def scaledSq (a n i j : ℕ) :=
  (if across a i j then (2^n)^2 else 0) + (gap i j)^2

private theorem double_le {i j : ℕ} (h : i < j) : (2:ℕ)^i * 2 ≤ 2^j := by
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

theorem separate {i j k l : ℕ} (h : j < l) (hk : k < l) : gap i j < gap k l := by
  have a := double_le h
  have b := double_le hk
  have c : 0 < (2:ℕ)^i := Nat.pow_pos (by decide)
  have d : 0 < (2:ℕ)^j := Nat.pow_pos (by decide)
  unfold gap
  omega

theorem unique_gap {i j k l : ℕ} (hi : i < j) (hk : k < l) (he : gap i j = gap k l) :
    i = k ∧ j = l := by
  have hj : j = l := by
    rcases lt_trichotomy j l with h|h|h
    · exact ((separate (i := i) h hk).ne he).elim
    · exact h
    · exact ((separate (i := k) h hi).ne he.symm).elim
  subst l
  have a := double_le hi
  have b := double_le hk
  unfold gap at he
  have p : (2:ℕ)^i = 2^k := by omega
  refine ⟨?_,rfl⟩
  rcases lt_trichotomy i k with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h).ne p).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h).ne p.symm).elim

theorem small {i j n : ℕ} (hj : j < n) : gap i j ^ 2 < ((2:ℕ)^n)^2 := by
  have h := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hj
  have lt : gap i j < 2^n := lt_of_le_of_lt (Nat.sub_le _ _) h
  exact Nat.pow_lt_pow_left lt (by decide)

theorem cross_range {a n i j : ℕ} (hj : j < n) (h : across a i j) :
    ((2:ℕ)^n)^2 ≤ scaledSq a n i j ∧ scaledSq a n i j < 2 * (2^n)^2 := by
  unfold scaledSq
  simp only [h, ↓reduceIte]
  have up := small (i := i) hj
  omega

theorem unique_distance {a n i j k l : ℕ}
    (hi : i < j) (hj : j < n) (hk : k < l) (hl : l < n)
    (he : scaledSq a n i j = scaledSq a n k l) : i = k ∧ j = l := by
  apply unique_gap hi hk
  apply Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0)
  change (gap i j)^2 = (gap k l)^2
  have p := small (i := i) hj
  have q := small (i := k) hl
  unfold scaledSq at he
  split_ifs at he <;> omega

#print axioms separate
#print axioms unique_gap
#print axioms small
#print axioms cross_range
#print axioms unique_distance
end Columns
