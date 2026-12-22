import AlphaTwin
import TensorPairs

/-!
# Comparisons between two parallel fibers

Reverse the second edge, so that both matches stay on their original
fibers. Distinct first coordinates on the target edge force a nonzero
coefficient on the source second coordinate in the reversing law.
This also works when the reduced distance product vanishes.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {a b : F} {p : Quad K}

def twinPairs (U V : Finset (Plane K)) := (couples (U ×ˢ V)).image rev

theorem twinPairs_mem (hp : p ∈ twinPairs U V) :
    p.1.1 ∈ U ∧ p.1.2 ∈ V ∧ p.2.2 ∈ U ∧ p.2.1 ∈ V ∧ len p.1 = len p.2.swap := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨hm,eq⟩ := mem_filter.mp hq
  obtain ⟨h₁,h₂⟩ := mem_product.mp hm
  obtain ⟨hx,hy⟩ := mem_product.mp h₁
  obtain ⟨hz,hw⟩ := mem_product.mp h₂
  exact ⟨hx,hy,hz,hw,eq⟩

theorem twinPairs_sub (hu : U ⊆ P) (hv : V ⊆ P) : twinPairs U V ⊆ cycles P P := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have h : q ∈ couples (P ×ˢ P) :=
    filter_subset_filter _ (product_subset_product (product_subset_product hu hv)
      (product_subset_product hu hv)) hq
  apply couples_rev _ h
  intro e he
  exact mem_product.mpr (mem_product.mp he).symm

omit [Field F] in
theorem twin_ne (ne : a ≠ b) (u : ∀ x ∈ U, X x = a) (v : ∀ x ∈ V, X x = b)
    {x y} (hx : x ∈ U) (hy : y ∈ V) : x ≠ y := by
  rintro rfl
  exact ne ((u _ hx).symm.trans (v _ hy))

omit [Field F] in
theorem twinPairs_lower (hu : U ⊆ P) (hv : V ⊆ P) (ne : a ≠ b)
    (u : ∀ x ∈ U, X x = a) (v : ∀ x ∈ V, X x = b) :
    (U.card * V.card)^2 ≤ (distances P).card * (twinPairs U V).card := by
  have inj : Function.Injective (rev (K := K)) := Function.LeftInverse.injective rev_rev
  rw [twinPairs,card_image_of_injective _ inj,← card_product]
  apply couples_lower (product_subset_product hu hv)
  exact fun e he => twin_ne ne u v (mem_product.mp he).1 (mem_product.mp he).2

theorem twinPairs_same (hu : U ⊆ P) (hv : V ⊆ P) (rules : Rules P X Y)
    (ne : a ≠ b) (u : ∀ x ∈ U, X x = a) (v : ∀ x ∈ V, X x = b)
    (hp : p ∈ twinPairs U V) :
    Y p.1.1 - Y p.2.2 = Y p.1.2 - Y p.2.1 := by
  obtain ⟨hx,hy,hz,hw,eq⟩ := twinPairs_mem hp
  have h := rules.prod _ (hu hx) _ (hv hy) _ (hu hz) _ (hv hw) eq
  rw [u _ hx, v _ hy, u _ hz, v _ hw] at h
  have e := mul_left_cancel₀ (sub_ne_zero.mpr ne) h
  linear_combination e

theorem twinPairs_two (hu : U ⊆ P) (hv : V ⊆ P) (rules : Rules P X Y)
    (ne : a ≠ b) (u : ∀ x ∈ U, X x = a) (v : ∀ x ∈ V, X x = b) (g : Turn K) :
    ∃ A B : F × F, ∀ p ∈ twinPairs U V, revSpin p = g →
      ((X p.1.1,Y p.1.1) = A ∨ (X p.1.1,Y p.1.1) = B) ∧
      ((X p.1.2,Y p.1.2) = A ∨ (X p.1.2,Y p.1.2) = B) := by
  by_cases h : ∃ p ∈ twinPairs U V, revSpin p = g
  · obtain ⟨p,hp,rfl⟩ := h
    refine ⟨(a,Y p.1.1),(b,Y p.1.2),?_⟩
    obtain ⟨hx,hy,hz,hw,_⟩ := twinPairs_mem hp
    obtain ⟨h₁,h₂⟩ := revSpin_hits p (twin_ne ne u v hx hy)
    obtain ⟨r,s,nz,law⟩ := rules.reverseX (revSpin p)
    have hr : r ≠ 0 := by
      intro e
      have t := law _ (hu hx) _ (hv hy) _ (hu hz) _ (hv hw) h₁ h₂
      rw [u _ hz,v _ hw,e,zero_mul] at t
      exact (nz.resolve_left (not_not.mpr e)) ((mul_eq_zero.mp t).resolve_right
        (sub_ne_zero.mpr ne))
    intro q hq eq
    obtain ⟨hi,hj,hk,hl,_⟩ := twinPairs_mem hq
    have hit := revSpin_hits q (twin_ne ne u v hi hj)
    rw [eq] at hit
    have eq₁ := law _ (hu hi) _ (hu hx) _ (hu hk) _ (hu hz) hit.1 h₁
    have eq₂ := law _ (hv hj) _ (hv hy) _ (hv hl) _ (hv hw) hit.2 h₂
    rw [u _ hk,u _ hz,sub_self,mul_zero] at eq₁
    rw [v _ hl,v _ hw,sub_self,mul_zero] at eq₂
    exact ⟨Or.inl (Prod.ext (u _ hi)
        (sub_eq_zero.mp ((mul_eq_zero.mp eq₁.symm).resolve_left hr))),
      Or.inr (Prod.ext (v _ hj)
        (sub_eq_zero.mp ((mul_eq_zero.mp eq₂.symm).resolve_left hr)))⟩
  · exact ⟨0,0,fun p hp hg => (h ⟨p,hp,hg⟩).elim⟩

end Erdos657.Geometry.Residues
