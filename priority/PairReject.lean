import TensorRegular

/-!
# Removing the test for irregular matches in either orientation
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {ι J : Type} {K : Subfield ℝ} {P : Finset (Plane K)}
  {E : Finset (PairSite K)}

def passes (U : Finset ι) (a : ι → Plane K) (I : Finset J) (u v : J → ι → ℂ)
    (c : ℝ) (E : Finset (PairSite K)) (H : ℕ) :=
  (couples E).filter fun p =>
    ((couples E).filter fun q => spin q = spin p).card ≤ H ∧
    ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
      (a x,a z) = leftPair p → (a y,a w) = rightPair p →
      discrepancy I u v x y z w ≤ c * I.card

def rejects (U : Finset ι) (a : ι → Plane K) (I : Finset J) (u v : J → ι → ℂ)
    (c : ℝ) (E : Finset (PairSite K)) (H : ℕ) :=
  let F := passes U a I u v c E H
  (couples E).filter fun p => p ∉ F ∧ rev p ∉ F


theorem failures_le (hp : Proper P) (sub : E ⊆ P ×ˢ P)
    (U : Finset ι) (a : ι → Plane K) (I : Finset J) (u v : J → ι → ℂ)
    (d c : ℝ) (H : ℕ) :
    (failures U a I u v (adjusted I u v d) c E H).card ≤
      (rejects U a I u v c E H).card + 4 * (irregular U I u v d).card * P.card := by
  let Z := irregular U I u v d
  let M := Z.image (Prod.map a a)
  let Bad := (cycles P P).filter fun p => leftPair p ∈ M ∨ rightPair p ∈ M
  let F := succeeds U a I u v (adjusted I u v d) c E H
  let G := passes U a I u v c E H
  have flagged (p : Quad K) (h : p ∈ G) (fail : p ∉ F) : p ∈ Bad := by
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨couples_sub sub h₁,?_⟩
    by_contra! missing
    apply fail
    refine mem_filter.mpr ⟨h₁,h₂,?_⟩
    intro x hx y hy z hz w hw l r
    refine ⟨?_,?_,h₃ x hx y hy z hz w hw l r⟩
    · by_contra h'
      exact missing.1 (mem_image.mpr ⟨(x,z),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,h'⟩,l⟩)
    · by_contra h'
      exact missing.2 (mem_image.mpr ⟨(y,w),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hw⟩,h'⟩,r⟩)
  have cover : failures U a I u v (adjusted I u v d) c E H ⊆
      rejects U a I u v c E H ∪ (Bad ∪ Bad.image rev) := by
    intro p h
    obtain ⟨hc,hl,hr⟩ := mem_filter.mp h
    by_cases j : p ∈ G
    · exact mem_union_right _ (mem_union_left _ (flagged p j hl))
    by_cases k : rev p ∈ G
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,flagged _ k hr,rev_rev p⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hc,j,k⟩)
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_))
  have bound : Bad.card ≤ 2 * Z.card * P.card := cycles_either hp a Z
  exact (card_union_le _ _).trans ((Nat.add_le_add bound
    (card_image_le.trans bound)).trans_eq (by unfold Z; ring))

end Erdos657.Geometry
