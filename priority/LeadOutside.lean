import LeadPool

/-!
# A certificate from each discarded row

A point outside the paired balls is too far in at least one coordinate
from all the retained points. Against many of them the other coordinate
also reaches its threshold. These comparisons give a set of distinct
labels whose product levels exceed every level internal to the retained
set. A retained row can therefore use such a label only against an
exceptional partner.
-/
noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P : Finset (Plane K)}

def rowSet (P : Finset (Plane K)) (x : Plane K) := P.image (lengthLabel x)

section Excess

variable {m k : ℕ} {x o : Plane K} {T : Finset (Plane K)}
  {f g : Plane K → ℤᵐ⁰} {r s : ℤᵐ⁰}

private theorem retained_large (hk : 2*m ≤ k) (sub : T ⊆ P)
    (small : (P.card - T.card) * k ≤ P.card)
    (D : Finset (Plane K)) (hD : D ⊆ P)
    (many : P.card < (P.card - D.card) * m) :
    P.card ≤ (T \ D).card * (2*m) := by
  rw [← card_sdiff_of_subset sub] at small
  rw [← card_sdiff_of_subset hD] at many
  have cover : P \ D ⊆ (P \ T) ∪ (T \ D) := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    by_cases ht : y ∈ T
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ht,hn⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hy,ht⟩)
  have h := many.trans_le (Nat.mul_le_mul_right _ ((card_le_card cover).trans (card_union_le _ _)))
  linarith only [h,(Nat.mul_le_mul_left _ hk).trans small]

private theorem exterior_excess (h : Ultra f) (hk : 2*m ≤ k)
    (sub : T ⊆ P) (small : (P.card - T.card) * k ≤ P.card)
    (inside : ∀ y ∈ T, f (y-o) ≤ r) (far : r < f (x-o))
    (hs : 0 < s) (many : P.card < (P.card - (P.filter fun y => g (y-x) < s).card) * m) :
    ∃ U ⊆ P, P.card ≤ U.card * (2*m) ∧ ∀ y ∈ U, r*s < f (y-x)*g (y-x) := by
  let D := P.filter fun y => g (y-x) < s
  refine ⟨T \ D,sdiff_subset.trans sub,
    retained_large hk sub small D (filter_subset _ _) many,?_⟩
  intro y hy
  obtain ⟨hy,hD⟩ := mem_sdiff.mp hy
  have ge : s ≤ g (y-x) := le_of_not_gt fun e => hD (mem_filter.mpr ⟨sub hy,e⟩)
  rw [h.swap y x,h.long_side ((inside y hy).trans_lt far)]
  exact (mul_lt_mul_of_pos_right far hs).trans_le (mul_le_mul_of_nonneg_left ge zero_le)

end Excess

variable [NumberField (complexField K)]

def Lost (P : Finset (Plane K)) (p : Prime K) (m k : ℕ) (x : Plane K) :=
  ∃ (a b : Plane K) (r s : ℤᵐ⁰), 0 < r ∧ 0 < s ∧
    (P.card - (paired P p a b r s).card) * k ≤ P.card ∧
    (∀ x ∈ P, P.card < (P.card - (P.filter fun y => radius p (y-x) < r).card) * m) ∧
    (∀ x ∈ P, P.card < (P.card - (P.filter fun y =>
      (radius p ∘ mirror) (y-x) < s).card) * m) ∧ x ∉ paired P p a b r s

theorem lost_witness {m k : ℕ} (p : Prime K) (hp : Proper P) (hk : 2*m ≤ k)
    {x : Plane K} (hx : x ∈ P) (h : Lost P p m k x) :
    ∃ B ⊆ P, x ∈ B ∧ B.card*k ≤ P.card ∧
      ∃ A ⊆ rowSet P x, A ⊆ allLabels P ∧ P.card ≤ A.card*(2*m) ∧
        ∀ y ∈ P, y ∉ B → (A ∩ rowSet P y).card*k ≤ P.card := by
  obtain ⟨a,b,r,s,hr,hs,small,many₁,many₂,out⟩ := h
  let f := radius p
  let g := radius p ∘ mirror
  let T := paired P p a b r s
  have sub : T ⊆ P := inter_subset_left.trans (filter_subset _ _)
  have exceed : ∃ U ⊆ P, P.card ≤ U.card*(2*m) ∧
      ∀ y ∈ U, r*s < f (y-x)*g (y-x) := by
    by_cases h₁ : r < f (x-a)
    · exact exterior_excess (ultra_radius p) hk sub small
        (fun _ hy => (mem_filter.mp (mem_inter.mp hy).1).2) h₁ hs (many₂ x hx)
    have h₂ : s < g (x-b) := lt_of_not_ge fun e =>
      out (mem_inter.mpr ⟨mem_filter.mpr ⟨hx,le_of_not_gt h₁⟩,mem_filter.mpr ⟨hx,e⟩⟩)
    obtain ⟨U,hU,big,hi⟩ := exterior_excess (ultra_mirror p) hk sub small
      (fun _ hy => (mem_filter.mp (mem_inter.mp hy).2).2) h₂ hr (many₁ x hx)
    refine ⟨U,hU,big,fun y hy => ?_⟩
    rw [mul_comm r,mul_comm (f _)]
    exact hi y hy
  obtain ⟨U,hU,big,high⟩ := exceed
  let B := P \ T
  let A := U.image (lengthLabel x)
  have bound : B.card*k ≤ P.card := by
    rwa [show B.card = P.card - T.card from card_sdiff_of_subset sub]
  refine ⟨B,sdiff_subset,mem_sdiff.mpr ⟨hx,out⟩,bound,A,image_mono (lengthLabel x) hU,?_,?_,?_⟩
  · intro l hl
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
    exact label_mem hx (hU hy)
  · rw [show A.card = U.card from card_image_of_injOn ((proper_label hp x hx).mono hU)]
    exact big
  intro y hy hB
  have hy' : y ∈ T := Classical.byContradiction fun e => hB (mem_sdiff.mpr ⟨hy,e⟩)
  have lo (z : Plane K) (hz : z ∈ T) : f (z-y)*g (z-y) ≤ r*s := by
    obtain ⟨z₁,z₂⟩ := mem_inter.mp hz
    obtain ⟨y₁,y₂⟩ := mem_inter.mp hy'
    exact mul_le_mul ((ultra_radius p).diameter z₁ y₁)
      ((ultra_mirror p).diameter z₂ y₂) zero_le zero_le
  have cover : A ∩ rowSet P y ⊆ B.image (lengthLabel y) := by
    intro l hl
    obtain ⟨hl,hl'⟩ := mem_inter.mp hl
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hl
    obtain ⟨z,hz,e⟩ := mem_image.mp hl'
    refine mem_image.mpr ⟨z,mem_sdiff.mpr ⟨hz,?_⟩,e⟩
    intro ht
    have same : f (z-y)*g (z-y) = f (w-x)*g (w-x) := by
      simp only [f,g,Function.comp_apply]
      rw [← radius_product,← radius_product]
      exact congrArg (fun l => radius p (l,0)) e
    exact (high w hw).not_ge (same ▸ lo z ht)
  exact (Nat.mul_le_mul_right k ((card_le_card cover).trans card_image_le)).trans bound

#print axioms lost_witness

end Erdos657.Lower.LocalSites
