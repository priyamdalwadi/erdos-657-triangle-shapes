import AlphaData

/-!
# Parallelism of reduced motion matches

Two matches give a source difference and a target difference. For any
two such comparisons of the same motion the cross products agree.
This identity survives reduction, even if the multiplier is nonintegral.
We choose the coefficients of the resulting homogeneous law only after
reducing the coordinates.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open Erdos657.Geometry.Arrays
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {U : Finset (Plane K)} {F : Type} [Field F]

theorem code_conjugate {a b c d : Plane K}
    (h : complexCode a * complexCode b = complexCode c * complexCode d) :
    complexCode (mirror a) * complexCode (mirror b) =
      complexCode (mirror c) * complexCode (mirror d) := by
  have conj_code (v : Plane K) :
      (complexCode (mirror v) : ℂ) = conj (complexCode v : ℂ) := rfl
  apply Subtype.ext
  rw [Subfield.coe_mul,Subfield.coe_mul,conj_code,conj_code,conj_code,conj_code,
    ← map_mul,← map_mul,← Subfield.coe_mul,← Subfield.coe_mul,h]

variable [NumberField (complexField K)] {p : Prime K} {π : complexField K → F}
  {Z W : Plane K → complexField K} {c d : complexField K}

theorem reduce_products (red : ReductionMap p π)
    {a b c d e f g h : complexField K}
    (ha : p.valuation _ a ≤ 1) (hb : p.valuation _ b ≤ 1)
    (hc : p.valuation _ c ≤ 1) (hd : p.valuation _ d ≤ 1)
    (he : p.valuation _ e ≤ 1) (hf : p.valuation _ f ≤ 1)
    (hg : p.valuation _ g ≤ 1) (hh : p.valuation _ h ≤ 1)
    (eq : (a-b)*(c-d) = (e-f)*(g-h)) :
    (π a-π b)*(π c-π d) = (π e-π f)*(π g-π h) := by
  rw [← (red.ops _ _ ha hb).1,← (red.ops _ _ hc hd).1,
    ← (red.ops _ _ he hf).1,← (red.ops _ _ hg hh).1,
    ← (red.ops _ _ ((p.valuation _).map_sub_le ha hb) ((p.valuation _).map_sub_le hc hd)).2,
    ← (red.ops _ _ ((p.valuation _).map_sub_le he hf) ((p.valuation _).map_sub_le hg hh)).2,eq]

theorem reduced_parallel (red : ReductionMap p π)
    (f : Plane K → Plane K) (φ : Plane K → complexField K)
    (act : ∀ a b c d, complexCode a * complexCode b = complexCode c * complexCode d →
      φ a * φ b = φ c * φ d)
    (hz : ∀ x ∈ U, p.valuation _ (Z x) ≤ 1)
    (hw : ∀ x ∈ U, p.valuation _ (W x) ≤ 1)
    (sz : ∀ x y, Z x - Z y = c * φ (f x - f y))
    (sw : ∀ x y, W x - W y = d * φ (x-y)) :
    Parallel U f (π ∘ Z) (π ∘ W) := by
  intro g
  by_cases pivot : ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U,
      Hit g (f x) z ∧ Hit g (f y) w ∧ π (Z x) ≠ π (Z y)
  · obtain ⟨x,hx,y,hy,z,hz',w,hw',a,b,ne⟩ := pivot
    refine ⟨π (W z)-π (W w),π (Z x)-π (Z y),Or.inr (sub_ne_zero.mpr ne),?_⟩
    intro i hi j hj k hk l hl q r
    have cross : φ (f x-f y)*φ (k-l) = φ (z-w)*φ (f i-f j) :=
      act _ _ _ _ (by rw [b.diff a,r.diff q]; ring)
    refine reduce_products red (hz x hx) (hz y hy) (hw k hk) (hw l hl)
      (hw z hz') (hw w hw') (hz i hi) (hz j hj) ?_
    rw [sz,sw,sw,sz,mul_mul_mul_comm c _ d,mul_mul_mul_comm d _ c,cross,mul_comm c d]
  refine ⟨1,0,Or.inl one_ne_zero,?_⟩
  intro x hx y hy z hz' w hw' a b
  have e : π (Z x) = π (Z y) := by
    by_contra ne
    exact pivot ⟨x,hx,y,hy,z,hz',w,hw',a,b,ne⟩
  simp only [Function.comp_apply,e,sub_self,mul_zero,zero_mul]

#print axioms reduced_parallel

end Erdos657.Geometry.Residues
