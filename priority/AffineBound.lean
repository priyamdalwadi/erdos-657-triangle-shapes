import AffineMetric
import BoundedField

/-!
# Isosceles-free planar sets in affine charts over number fields

No field hypothesis is imposed on the Euclidean metric in the chart.
The equal-distance comparisons recover that metric up to similarity.
-/

noncomputable section
namespace Erdos657.Affine
open Finset Erdos657.Core Reduction Shapes
open scoped Classical Pointwise

theorem transport {P : Finset Point} (hp : Proper P) {o : Point} (ho : o ∈ P)
    {u : Point} (hu : Heron.sq u ≠ 0) {L : Subfield ℝ}
    (ax : ∀ x ∈ P-P, (axes u x).1 ∈ L ∧ (axes u x).2 ∈ L) :
    ∃ R : Finset (L × L), Proper R ∧ R.card = P.card ∧ (distances R).card ≤ (distances P).card := by
  let v (x : P) : L × L :=
    (⟨(axes u (x.val-o)).1,(ax _ (sub_mem_sub x.2 ho)).1⟩,
     ⟨(axes u (x.val-o)).2,(ax _ (sub_mem_sub x.2 ho)).2⟩)
  let R := univ.image v
  let f (t : L) : ℝ := (t : ℝ) * Heron.sq u
  have fd (x y : P) : f (Heron.sq (v x-v y)) = d x y := by
    have he : o+u ≠ o := by
      intro hc
      have : u = 0 := add_left_cancel (hc.trans (add_zero o).symm)
      exact hu (by simp [this,Heron.sq])
    have h := frame_scale he (x : Point) (y : Point)
    unfold frame d at h
    rw [add_sub_cancel_left] at h
    simpa only [f,Heron.sq,Prod.fst_sub,Prod.snd_sub,Subfield.coe_add,_root_.sq,Subfield.coe_mul,
      Subfield.coe_sub,v,axes,Heron.det,d] using h
  have inj : Function.Injective v := by
    intro x y h
    by_contra hne
    apply d_ne (show x.val ≠ y.val from fun h => hne (Subtype.ext h))
    rw [← fd x y, h, fd y y, d_self]
  refine ⟨R, ?_, ?_, ?_⟩
  · intro a ha b hb c hc _ _ ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    obtain ⟨z, _, rfl⟩ := mem_image.mp hc
    have hm := congrArg f ht
    rw [fd, fd, d_symm y x, d_symm z x] at hm
    exact congrArg v (Subtype.ext
      (pin_inj hp x.2 y.2 z.2 hm))
  · rw [show R = univ.image v from rfl, card_image_of_injective _ inj,
      card_univ, Fintype.card_coe]
  · have hf : Function.Injective f :=
      fun _ _ h => Subtype.ext (mul_right_cancel₀ hu h)
    refine card_le_card_of_injOn f ?_ hf.injOn
    intro t ht
    obtain ⟨hn, h⟩ := mem_erase.mp ht
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    refine mem_erase.mpr ⟨fun h => hn (hf (h.trans (show 0 = f 0 by simp [f]))), ?_⟩
    exact mem_image.mpr ⟨(x.val,y.val), mem_product.mpr ⟨x.2, y.2⟩, (fd x y).symm⟩

/-- Uniformity in the number field and in the distortion of the affine chart. -/
theorem area_divergence (C b : ℕ) :
    ∃ n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Proper P →
    ∀ K : Subfield ℝ, DegreeAtMost K b → Areas P K → C*P.card < (distances P).card := by
  obtain ⟨n,t⟩ := triple C
  obtain ⟨m,grow⟩ := Finite.bounded_field C (b*2)
  refine ⟨max n m + 1,?_⟩
  intro P size hp K hk a
  by_contra! hd
  obtain ⟨u,hu,L,bd,ax⟩ := frame_field hk a (t P (by omega) hp hd)
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨R,hr,sz,le⟩ := transport hp ho hu ax
  have big := grow L bd R (by omega) hr
  rw [sz] at big
  exact big.not_ge (le.trans hd)

#print axioms transport
#check area_divergence
#print axioms area_divergence
end Erdos657.Affine
