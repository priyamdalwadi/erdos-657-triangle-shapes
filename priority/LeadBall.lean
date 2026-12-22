import BranchAnchor

/-!
# Least radius retaining a prescribed fraction

The candidate radii include zero even when every pair value is positive.
A maximal attained value below a threshold recovers its ball, so the
finite minimum also works among all thresholds.
-/
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P : Finset (Plane K)} {f : Plane K → ℤᵐ⁰}
  {m k : ℕ} {r s : ℤᵐ⁰}

def Quantile (P : Finset (Plane K)) (f : Plane K → ℤᵐ⁰) (m : ℕ) (r : ℤᵐ⁰) : Prop :=
  (∃ o ∈ P, (P.card - (ball P f o r).card) * m ≤ P.card) ∧
  ∀ t < r, ∀ y ∈ P, P.card < (P.card - (ball P f y t).card) * m

theorem quantile_exists (f : Plane K → ℤᵐ⁰) (m : ℕ) (hP : P.Nonempty) :
    ∃ r, Quantile P f m r := by
  let D := insert (0 : ℤᵐ⁰) ((P ×ˢ P).image fun p => f (p.1 - p.2))
  have hz : 0 ∈ D := mem_insert_self _ _
  have hd : D.Nonempty := ⟨_,hz⟩
  have hin (y : Plane K) (hy : y ∈ P) (x : Plane K) (hx : x ∈ P) : f (y-x) ∈ D :=
    mem_insert_of_mem (mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩)
  let A := D.filter fun t => ∃ x ∈ P, (P.card - (ball P f x t).card) * m ≤ P.card
  have ha : A.Nonempty := by
    obtain ⟨x,hx⟩ := hP
    have full : ball P f x (D.max' hd) = P := by
      refine Subset.antisymm (filter_subset _ _) ?_
      exact fun y hy => mem_filter.mpr ⟨hy, le_max' D _ (hin y hy x hx)⟩
    refine ⟨D.max' hd, mem_filter.mpr ⟨max'_mem D hd, x, hx, ?_⟩⟩
    simp [full]
  refine ⟨A.min' ha, (mem_filter.mp (min'_mem A ha)).2, ?_⟩
  intro t ht x hx
  let F := D.filter fun v => v ≤ t
  have hf : F.Nonempty := ⟨0,mem_filter.mpr ⟨hz,zero_le⟩⟩
  have sub : ball P f x t ⊆ ball P f x (F.max' hf) := by
    intro y hy
    obtain ⟨hy,hle⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,le_max' F _ (mem_filter.mpr ⟨hin y hy x hx,hle⟩)⟩
  obtain ⟨he,hle⟩ := mem_filter.mp (max'_mem F hf)
  by_contra! h
  apply ht.not_ge
  refine (min'_le A _ ?_).trans hle
  exact mem_filter.mpr ⟨he,x,hx,(Nat.mul_le_mul_right m
    (Nat.sub_le_sub_left (card_le_card sub) P.card)).trans h⟩

theorem Quantile.mono (a : Quantile P f m r) (b : Quantile P f k s) (h : m ≤ k) :
    r ≤ s := by
  obtain ⟨x,hx,good⟩ := b.1
  exact le_of_not_gt fun lt => (a.2 s lt x hx).not_ge ((Nat.mul_le_mul_left _ h).trans good)

theorem Quantile.open_loss (a : Quantile P f m r) (h : 0 < r) (x : Plane K) (hx : x ∈ P) :
    P.card < (P.card - (P.filter fun y => f (y-x) < r).card) * m := by
  let A := P.filter fun y => f (y-x) < r
  let D := insert (0 : ℤᵐ⁰) (A.image fun y => f (y-x))
  have hd : D.Nonempty := ⟨0,mem_insert_self _ _⟩
  have lt : D.max' hd < r := by
    rcases mem_insert.mp (max'_mem D hd) with hz|hi
    · exact hz.trans_lt h
    obtain ⟨y,hy,he⟩ := mem_image.mp hi
    exact he.symm.trans_lt (mem_filter.mp hy).2
  have sub : A ⊆ ball P f x (D.max' hd) := fun y hy =>
    mem_filter.mpr ⟨(mem_filter.mp hy).1,le_max' D _
      (mem_insert_of_mem (mem_image.mpr ⟨y,hy,rfl⟩))⟩
  exact (a.2 _ lt x hx).trans_le (Nat.mul_le_mul_right m
    (Nat.sub_le_sub_left (card_le_card sub) P.card))

variable [NumberField (complexField K)]

theorem quantile_pos (p : Prime K) (hp : 3 ≤ P.card) (hm : 2 ≤ m)
    (a : Quantile P (radius p) m r) : 0 < r := by
  obtain ⟨x,_,good⟩ := a.1
  by_contra! hr
  have sub : ball P (radius p) x r ⊆ {x} := by
    intro y hy
    apply mem_singleton.mpr
    by_contra hne
    have hz : radius p (y-x) ≠ 0 := (Valuation.ne_zero_iff _).mpr
      (complexCode_ne_zero (sub_ne_zero.mpr hne))
    exact hz (le_antisymm ((mem_filter.mp hy).2.trans hr) zero_le)
  have hc := card_le_card sub
  rw [card_singleton] at hc
  have := (Nat.mul_le_mul_left _ hm).trans good
  omega

end Erdos657.Lower.LocalSites
