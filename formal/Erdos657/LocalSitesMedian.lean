import Mathlib.Data.Finset.Max

/-!
# Separating two integer scales

Discard the median bin and its successor in each coordinate. Every
remaining row and column of the resulting two-by-two table contains at
least a quarter of the original set. Thus one of the two diagonals
has at least an eighth of the original set in each cell.
-/

namespace Erdos657.Lower.LocalSites
open Finset

variable {α : Type*} {S : Finset α} {a b : α → ℤ} {M : ℕ}

private def below (S : Finset α) (a : α → ℤ) (m : ℤ) :=
  S.filter fun x => a x < m

private def above (S : Finset α) (a : α → ℤ) (m : ℤ) :=
  S.filter fun x => m + 1 < a x

private theorem discard_two (ha : ∀ d, (S.filter fun x => a x = d).card ≤ M)
    {T : Finset α} (ht : T ⊆ S) (m : ℤ) :
    T.card ≤ (below T a m).card + (above T a m).card + 2 * M := by
  classical
  let A := S.filter fun x => a x = m
  let B := S.filter fun x => a x = m + 1
  have hsub : T ⊆ (below T a m ∪ above T a m) ∪ (A ∪ B) := by
    intro x hx
    simp only [below, above, A, B, mem_union, mem_filter, hx, ht hx, true_and]
    omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add (card_union_le _ _)
    ((card_union_le _ _).trans ((Nat.add_le_add (ha m) (ha (m+1))).trans_eq (by omega)))

private theorem one_median (hn : S.Nonempty)
    (ha : ∀ d, (S.filter fun x => a x = d).card ≤ M) :
    ∃ m : ℤ, S.card ≤ 2 * (below S a m).card + 2 * M ∧
      S.card ≤ 2 * (above S a m).card + 4 * M := by
  classical
  let L (v : ℤ) := S.filter fun x => a x ≤ v
  let T := S.filter fun x => S.card ≤ 2 * (L (a x)).card
  have ht : T.Nonempty := by
    obtain ⟨x, hx, hmax⟩ := S.exists_max_image a hn
    have hsub : S ⊆ L (a x) := fun y hy => mem_filter.mpr ⟨hy, hmax y hy⟩
    exact ⟨x, mem_filter.mpr ⟨hx, by have := card_le_card hsub; omega⟩⟩
  obtain ⟨x, hx, hmin⟩ := T.exists_min_image a ht
  let m := a x
  have hle : S.card ≤ 2 * (L m).card := (mem_filter.mp hx).2
  have h₁ : (L m).card ≤ (below S a m).card + M := by
    have hsub : L m ⊆ below S a m ∪ (S.filter fun y => a y = m) := by
      intro y hy
      obtain ⟨hy, h⟩ := mem_filter.mp hy
      simp only [below, mem_union, mem_filter, hy, true_and]
      exact h.lt_or_eq
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (ha m) _))
  have h₂ : 2 * (below S a m).card ≤ S.card := by
    by_contra! h
    obtain ⟨y, hy, hmax⟩ := (below S a m).exists_max_image a (card_pos.mp (by omega))
    have hsub : below S a m ⊆ L (a y) :=
      fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, hmax z hz⟩
    have hy' : y ∈ T := mem_filter.mpr ⟨(mem_filter.mp hy).1, by
      have := card_le_card hsub
      omega⟩
    exact (not_lt_of_ge (hmin y hy')) (mem_filter.mp hy).2
  have h₃ := discard_two ha (Subset.rfl : S ⊆ S) m
  exact ⟨m, by omega, by omega⟩

private theorem commute (S : Finset α) (a b : α → ℤ) (m n : ℤ) :
    above (above S b n) a m = above (above S a m) b n ∧
    below (above S b n) a m = above (below S a m) b n ∧
    above (below S b n) a m = below (above S a m) b n ∧
    below (below S b n) a m = below (below S a m) b n := by
  simp only [below, above, filter_filter, and_comm, and_self]

theorem median_split (hm : 0 < M) (hs : 16 * M ≤ S.card)
    (ha : ∀ d, (S.filter fun x => a x = d).card ≤ M)
    (hb : ∀ d, (S.filter fun x => b x = d).card ≤ M) :
    ∃ U ⊆ S, ∃ V ⊆ S, S.card ≤ 8 * U.card ∧ S.card ≤ 8 * V.card ∧
      (∀ x ∈ U, ∀ y ∈ V, a y + 2 < a x) ∧
      ((∀ x ∈ U, ∀ y ∈ V, b y + 2 < b x) ∨ (∀ x ∈ U, ∀ y ∈ V, b x + 2 < b y)) := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨m, h₁, h₂⟩ := one_median hn ha
  obtain ⟨n, h₃, h₄⟩ := one_median hn hb
  have r₁ := discard_two hb (show below S a m ⊆ S from filter_subset _ _) n
  have r₂ := discard_two hb (show above S a m ⊆ S from filter_subset _ _) n
  have c₁ := discard_two ha (show below S b n ⊆ S from filter_subset _ _) m
  have c₂ := discard_two ha (show above S b n ⊆ S from filter_subset _ _) m
  obtain ⟨e₁, e₂, e₃, e₄⟩ := commute S a b m n
  rw [e₃, e₄] at c₁
  rw [e₁, e₂] at c₂
  have diag : (S.card ≤ 8 * (above (above S a m) b n).card ∧
               S.card ≤ 8 * (below (below S a m) b n).card) ∨
              (S.card ≤ 8 * (below (above S a m) b n).card ∧
               S.card ≤ 8 * (above (below S a m) b n).card) := by omega
  rcases diag with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · refine ⟨_, ?_, _, ?_, hu, hv, ?_, Or.inl ?_⟩
    · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
    · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
    · simp only [above, below, mem_filter]; intros; omega
    · simp only [above, below, mem_filter]; intros; omega
  · refine ⟨_, ?_, _, ?_, hu, hv, ?_, Or.inr ?_⟩
    · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
    · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
    · simp only [above, below, mem_filter]; intros; omega
    · simp only [above, below, mem_filter]; intros; omega

/-- A fixed sum forces the second coordinate to have the opposite order.
In this case only the first coordinate needs a bin bound. -/
theorem median_split_constant (hm : 0 < M) (hs : 16 * M ≤ S.card)
    (ha : ∀ d, (S.filter fun x => a x = d).card ≤ M)
    (h : ∀ x ∈ S, ∀ y ∈ S, a x + b x = a y + b y) :
    ∃ U ⊆ S, ∃ V ⊆ S, S.card ≤ 8 * U.card ∧ S.card ≤ 8 * V.card ∧
      (∀ x ∈ U, ∀ y ∈ V, a y + 2 < a x) ∧
      (∀ x ∈ U, ∀ y ∈ V, b x + 2 < b y) := by
  obtain ⟨m, h₁, h₂⟩ := one_median (card_pos.mp (by omega)) ha
  refine ⟨above S a m, filter_subset _ _, below S a m, filter_subset _ _,
    by omega, by omega, ?_, ?_⟩
  · simp only [above, below, mem_filter]; intros; omega
  intro x hx y hy
  obtain ⟨hx, hx'⟩ := mem_filter.mp hx
  obtain ⟨hy, hy'⟩ := mem_filter.mp hy
  have := h x hx y hy
  omega

end Erdos657.Lower.LocalSites
