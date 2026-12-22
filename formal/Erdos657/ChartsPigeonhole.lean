import Erdos657.ChartsSelection

/-!
# Two finite choices of scale

The occupied boxes are allowed to have arbitrarily unequal masses.
The first choice treats product scales. For each substantial product
scale, only a bounded number of individual boxes is then needed. A second
choice controls the total exceptional fraction relative to the final
spread denominator.
-/

namespace Erdos657.Charts
open Finset
open scoped Classical

section Gap

def limit (F : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | k+1, d => limit F k (max d (F d))

theorem limit_ge (F : ℕ → ℕ) (k d : ℕ) : d ≤ limit F k d := by
  induction k generalizing d with
  | zero => exact le_rfl
  | succ k ih => exact (le_max_left d (F d)).trans (ih _)

theorem gap {α : Type*} (F : ℕ → ℕ) (m : α → ℕ) (n k d : ℕ)
    (S : Finset α) (hs : S.card ≤ k) :
    ∃ e, d ≤ e ∧ e ≤ limit F k d ∧ ∀ x ∈ S, n ≤ e * m x ∨ F e * m x < n := by
  induction k generalizing S d with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
    exact ⟨d,le_rfl,le_rfl,fun x hx => (notMem_empty x hx).elim⟩
  | succ k ih =>
    by_cases h : ∀ x ∈ S, n ≤ d * m x ∨ F d * m x < n
    · exact ⟨d,le_rfl,limit_ge _ _ _,h⟩
    push Not at h
    obtain ⟨x,hx,_,hbad⟩ := h
    obtain ⟨e,he,he',hgood⟩ := ih (max d (F d)) (S.erase x)
      (by rw [card_erase_of_mem hx]; omega)
    refine ⟨e,(le_max_left _ _).trans he,he',?_⟩
    intro y hy
    by_cases hy' : y = x
    · subst y
      exact .inl (hbad.trans (Nat.mul_le_mul_right _ ((le_max_right _ _).trans he)))
    · exact hgood y (mem_erase.mpr ⟨hy',hy⟩)

variable {ι : Type*} [DecidableEq ι]

private theorem small_union {S : Finset (Finset ι)} {k n b : ℕ} (hs : S.card ≤ k)
    (h : ∀ s ∈ S, (k+1) * b * s.card < n) :
    b * (S.biUnion id).card ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
  calc
    _ ≤ (k+1) * (b * ∑ s ∈ S, s.card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
    _ = ∑ s ∈ S, (k+1) * b * s.card := by rw [← mul_assoc,mul_sum]
    _ ≤ ∑ _s ∈ S, n := sum_le_sum fun s hx => (h s hx).le
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hs.trans (Nat.le_succ _))

def stage (C k d : ℕ) := (k+1) * (8 * budget C d)

def inner (C k : ℕ) (F : ℕ → ℕ) (d : ℕ) :=
  limit (stage C (k * F d)) (k * F d) (k+1)

def outer (C k : ℕ) (F : ℕ → ℕ) (d : ℕ) := stage C k (inner C k F d)

def outerLimit (C k : ℕ) (F : ℕ → ℕ) := limit (outer C k F) k 1

def denominator (C k : ℕ) (F : ℕ → ℕ) :=
  (range (outerLimit C k F + 1)).sup (inner C k F)

variable [Fintype ι]

/-- A cover by `k` sets. Each set of mass at least `1/d` can be covered
by at most `F d` good boxes. It suffices to know this up to a fixed index. -/
def Cover (C k : ℕ) (F : ℕ → ℕ) (good : Finset ι → Prop) : Prop :=
  ∃ S : Finset (Finset ι), S.card ≤ k ∧ (∀ i, ∃ s ∈ S, i ∈ s) ∧
    ∀ d : ℕ, 1 ≤ d → d ≤ outerLimit C k F →
      ∀ s ∈ S, Fintype.card ι ≤ d * s.card →
      ∃ T : Finset (Finset ι), T.card ≤ F d ∧ (∀ t ∈ T, good t) ∧ s ⊆ T.biUnion id

theorem Cover.trim {C k : ℕ} {F : ℕ → ℕ} {good : Finset ι → Prop}
    (h : Cover C k F good) :
    ∃ (d : ℕ) (T : Finset (Finset ι)), k+1 ≤ d ∧ d ≤ denominator C k F ∧
      (∀ t ∈ T, good t ∧ Fintype.card ι ≤ d * t.card) ∧
      4 * budget C d * (T.biUnion id)ᶜ.card ≤ Fintype.card ι := by
  let n := Fintype.card ι
  obtain ⟨S,hk,hcover,hgood⟩ := h
  obtain ⟨e,he,he',hgap⟩ := gap (outer C k F) card n k 1 S hk
  let B := S.filter fun s => n ≤ e * s.card
  let A := S.filter fun s => ¬n ≤ e * s.card
  have hA : 8 * budget C (inner C k F e) * (A.biUnion id).card ≤ n := by
    apply small_union ((card_filter_le _ _).trans hk)
    intro s hs
    exact (hgap s (mem_filter.mp hs).1).resolve_left (mem_filter.mp hs).2
  have hB (s : Finset ι) (hs : s ∈ B) :
      ∃ T : Finset (Finset ι), T.card ≤ F e ∧ (∀ t ∈ T, good t) ∧ s ⊆ T.biUnion id :=
    hgood e he he' s (mem_filter.mp hs).1 (mem_filter.mp hs).2
  choose! bins hcount hb hsubset using hB
  let V := B.biUnion bins
  have hv : V.card ≤ k * F e := by
    calc
      _ ≤ ∑ s ∈ B, (bins s).card := card_biUnion_le
      _ ≤ ∑ _s ∈ B, F e := sum_le_sum hcount
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hk)
  obtain ⟨d,hd,hd',hgap'⟩ := gap (stage C (k*F e)) card n (k*F e) (k+1) V hv
  let T := V.filter fun t => n ≤ d * t.card
  let E := V.filter fun t => ¬n ≤ d * t.card
  have hE : 8 * budget C d * (E.biUnion id).card ≤ n := by
    apply small_union ((card_filter_le _ _).trans hv)
    intro t ht
    exact (hgap' t (mem_filter.mp ht).1).resolve_left (mem_filter.mp ht).2
  have hadd : (T.biUnion id)ᶜ ⊆ A.biUnion id ∪ E.biUnion id := by
    intro i hi
    obtain ⟨s,hs,his⟩ := hcover i
    by_cases hlarge : n ≤ e * s.card
    · have hs' : s ∈ B := mem_filter.mpr ⟨hs,hlarge⟩
      obtain ⟨t,ht,hit⟩ := mem_biUnion.mp (hsubset s hs' his)
      have htv : t ∈ V := mem_biUnion.mpr ⟨s,hs',ht⟩
      have hsmall : ¬n ≤ d * t.card := fun hh => mem_compl.mp hi
        (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨htv,hh⟩,hit⟩)
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨htv,hsmall⟩,hit⟩))
    · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨hs,hlarge⟩,his⟩))
  refine ⟨d,T,hd,?_,?_,?_⟩
  · exact hd'.trans (le_sup (f := inner C k F) (mem_range.mpr (Nat.lt_succ_of_le he')))
  · intro t ht
    obtain ⟨ht',hm⟩ := mem_filter.mp ht
    obtain ⟨s,hs,hst⟩ := mem_biUnion.mp ht'
    exact ⟨hb s hs t hst,hm⟩
  · have ha : 8 * budget C d * (A.biUnion id).card ≤ n :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (budget_mono C hd'))).trans hA
    have hh := Nat.mul_le_mul_left (budget C d) ((card_le_card hadd).trans (card_union_le _ _))
    rw [mul_add] at hh
    rw [mul_assoc] at ha hE ⊢
    change _ ≤ n
    omega

end Gap
end Erdos657.Charts
