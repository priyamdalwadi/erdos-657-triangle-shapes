import RichLocal

/-!
# Orientation-reversing comparisons

Reflect both sources before taking the ordinary spin. Conjugating
the motion coefficients instead puts these same matches in the
conjugate-target chart on the original point population.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Nr Nr.Sw Nr.Sw.Mt Nr.Dv Nr.DG Nr.Cr Nr.Cr.Tr
open Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P : Finset (Plane K)}

def revSpin (p : Quad K) : Turn K :=
  spin ((mirror p.1.1,mirror p.1.2),p.2)

theorem mirror_inj : Function.Injective (mirror (K := K)) := by
  intro x y e
  simpa [mirror] using congrArg mirror e

theorem revSpin_hits (p : Quad K) (h : p.1.1 ≠ p.1.2) :
    Hit (revSpin p) (mirror p.1.1) p.2.2 ∧ Hit (revSpin p) (mirror p.1.2) p.2.1 :=
  spin_hits ((mirror p.1.1,mirror p.1.2),p.2) (mirror_inj.ne h)

theorem revSpin_unit {p : Quad K} (hp : p ∈ cycles P P) (hne : p.1.1 ≠ p.1.2) :
    UN (motion (revSpin p)) := by
  obtain ⟨h,e⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h₁
  let Q := P ∪ P.image mirror
  have sub : P ⊆ Q := subset_union_left
  apply spin_unit (P := Q) (p := ((mirror p.1.1,mirror p.1.2),p.2)) _ (mirror_inj.ne hne)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨mem_union_right _ (mem_image_of_mem _ hx),mem_union_right _ (mem_image_of_mem _ hy)⟩,
    product_subset_product sub sub h₂⟩, ?_⟩
  refine Eq.trans ?_ e
  simp only [len,mirror,Heron.sq,Prod.fst_sub,Prod.snd_sub]
  ring

def revMotion (g : Turn K) : MC := (conj (g.1 : ℂ),conj (g.2 : ℂ))

theorem revMotion_injective : Function.Injective (revMotion (K := K)) := by
  intro g h e
  exact Prod.ext (Subtype.ext ((starRingEnd ℂ).injective (congrArg Prod.fst e)))
    (Subtype.ext ((starRingEnd ℂ).injective (congrArg Prod.snd e)))

theorem rev_at_image {g : Turn K} {x z : Plane K} (h : Hit g (mirror x) z) :
    At (revMotion g) (embed x) = conj (embed z) := by
  have e := congrArg (starRingEnd ℂ) (at_image h)
  change conj ((g.1 : ℂ) * conj (embed x) + (g.2 : ℂ)) = conj (embed z) at e
  simp only [map_add,map_mul,starRingEnd_self_apply] at e
  exact e

end Erdos657.Geometry
