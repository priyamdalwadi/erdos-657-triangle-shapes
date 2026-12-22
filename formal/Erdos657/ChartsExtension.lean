import Erdos657.ChartsCross
import Erdos657.LocalSitesBatches

/-!
# Extending a split embedding to the complex coordinate field

Adjoining i to the split field is algebraic even before the degree
argument. This permits applying the same two-match incidence estimate
to both the charts and the number-field local measurements.
-/

noncomputable section
namespace Erdos657.Charts
open Finset Rigidity Lower Lower.LocalSites IntermediateField Polynomial
open scoped Classical

variable {ι : Type*}

private theorem extend_algebraic {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (f : F →+* ℂ) :
    ∃ g : E →+* ℂ, ∀ x : F, g (algebraMap F E x) = f x := by
  let : Algebra F ℂ := f.toAlgebra
  let g : E →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom, g.commutes⟩

local instance complexScalars (K : Subfield ℝ) : Algebra K ℂ :=
  (Complex.ofRealHom.comp K.subtype).toAlgebra

theorem image_extension (Q : ι → Core.Point) (f : Core.Image Q) :
    ∃ σ : complexField (Core.realField Q) →+* ℂ,
      (∀ i, σ (complexCode (Core.sites Q i)) = f (Core.split Q i).1) ∧
      (∀ i, σ (complexCode (mirror (Core.sites Q i))) = f (Core.split Q i).2) := by
  let F := Core.SplitField Q
  let K := Core.realField Q
  let L := F⟮Complex.I⟯
  have hi : IsIntegral F Complex.I :=
    ⟨X ^ 2 + C (1 : F), monic_X_pow_add_C _ (by decide : (2 : ℕ) ≠ 0),
      by simp [Complex.I_sq]⟩
  have hf : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hi
  obtain ⟨g,hg⟩ := extend_algebraic (E := L) f.toRingHom
  let E := L.restrictScalars ℚ
  have hF : F ≤ E := fun z hz => L.algebraMap_mem (⟨z,hz⟩ : F)
  have hI : Complex.I ∈ L := mem_adjoin_simple_self F _
  have he : ℚ⟮Complex.I⟯ ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    exact Set.singleton_subset_iff.mpr hI
  have hq : coordField ℚ (Core.complexify Q) ≤ E :=
    (cartesian_le_split ℚ Complex.I_sq (Core.complexify Q)).trans (sup_le hF he)
  let T : IntermediateField K ℂ := { L.toSubfield with
    algebraMap_mem' := fun x => hq x.property }
  have ht : K⟮Complex.I⟯ ≤ T := by
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hI)
  have hc : complexField K ≤ L.toSubfield := ht
  let σ := g.comp (Subfield.inclusion hc)
  refine ⟨σ,?_,?_⟩
  · intro i
    rw [← show g (algebraMap F L (Core.split Q i).1) = f (Core.split Q i).1 from hg _]
    apply congrArg g
    apply Subtype.ext
    change (⟨(Q i).1,(Q i).2⟩ : ℂ) = (↑(Q i).1 : ℂ) + Complex.I * (↑(Q i).2 : ℂ)
    apply Complex.ext <;> simp
  · intro i
    rw [← show g (algebraMap F L (Core.split Q i).2) = f (Core.split Q i).2 from hg _]
    apply congrArg g
    apply Subtype.ext
    change (⟨(Q i).1,-(Q i).2⟩ : ℂ) = (↑(Q i).1 : ℂ) - Complex.I * (↑(Q i).2 : ℂ)
    apply Complex.ext <;> simp

open Erdos657.Core
variable {P G : Finset Point} {o e : G}

theorem sites_data (hGP : G ⊆ P) (hp : Reduction.Proper P) (he : e ≠ o) :
    Function.Injective (sites (array o e)) ∧
    let R := univ.image (sites (array o e))
    Reduction.Proper R ∧ R.card = G.card ∧
        (Shapes.distances R).card ≤ (Shapes.distances P).card := by
  let Q := array o e
  let f (t : realField Q) : ℝ := (t : ℝ) * d e o
  have fd (x y : G) : f (Heron.sq (sites Q x - sites Q y)) = d x y := scale he x y
  have inj : Function.Injective (sites Q) := by
    intro x y h
    by_contra hne
    apply d_ne (show x.val ≠ y.val from fun h => hne (Subtype.ext h))
    rw [← fd x y, h, fd y y, d_self]
  refine ⟨inj, ?_, ?_, ?_⟩
  · intro a ha b hb c hc _ _ ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    obtain ⟨z, _, rfl⟩ := mem_image.mp hc
    have hm := congrArg f ht
    rw [fd, fd, d_symm y x, d_symm z x] at hm
    exact congrArg (sites Q) (Subtype.ext
      (pin_inj hp (hGP x.2) (hGP y.2) (hGP z.2) hm))
  · rw [card_image_of_injective _ inj,
      card_univ, Fintype.card_coe]
  · have hne : d e o ≠ 0 := d_ne fun h => he (Subtype.ext h)
    have hf : Function.Injective f :=
      fun _ _ h => Subtype.ext (mul_right_cancel₀ hne h)
    refine card_le_card_of_injOn f ?_ hf.injOn
    intro t ht
    obtain ⟨hn, h⟩ := mem_erase.mp ht
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    refine mem_erase.mpr ⟨fun h => hn (hf (h.trans (show 0 = f 0 by simp [f]))), ?_⟩
    exact mem_image.mpr ⟨(x.val,y.val), mem_product.mpr ⟨hGP x.2, hGP y.2⟩, (fd x y).symm⟩

theorem pull_opposite [Fintype ι] {K : Subfield ℝ} (X : ι → Plane K)
    (hi : Function.Injective X) {H J : ℕ} {x y : ι → ℂ}
    {A B : Plane K → Plane K → ℤ}
    (ha : ∀ i j, A (X i) (X j) = mark x i j)
    (hb : ∀ i j, B (X i) (X j) = mark y i j)
    (h : Crossed (univ.image X) A B H J) : Opposite x y H J := by
  intro u v U V hu hv hu' hv' s t a b
  have all (i : ι) : X i ∈ univ.image X := mem_image_of_mem _ (mem_univ _)
  have sub (S : Finset ι) : S.image X ⊆ univ.image X := image_mono X (subset_univ _)
  have ne (i : ι) (S : Finset ι) (e : i ∉ S) : X i ∉ S.image X := by
    intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    exact e (hi he ▸ hj)
  have cnt (S : Finset ι) (he : Fintype.card ι ≤ H * S.card) :
      (univ.image X).card ≤ H * (S.image X).card := by
    rwa [card_image_of_injective _ hi,card_image_of_injective _ hi,card_univ]
  have h₁ : Above (fun z => A z (X u)) (U.image X) (V.image X) := by
    intro z hz w hw
    obtain ⟨i,j,rfl⟩ := mem_image.mp hz
    obtain ⟨p,q,rfl⟩ := mem_image.mp hw
    simp only [ha]
    exact a _ j _ q
  have h₂ : Above (fun z => B z (X v)) (V.image X) (U.image X) := by
    intro z hz w hw
    obtain ⟨i,j,rfl⟩ := mem_image.mp hz
    obtain ⟨p,q,rfl⟩ := mem_image.mp hw
    simp only [hb]
    exact b _ j _ q
  obtain ⟨z,hz⟩ := h _ (all u) _ (all v) _ (sub U) _ (sub V)
    (ne u U hu) (ne u V hv) (ne v U hu') (ne v V hv') (cnt U s) (cnt V t) h₁ h₂
  have e : (U.image X).filter (fun i => A i (X u) = z) =
      (U.filter (fun i => mark x i u = z)).image X := by
    rw [filter_image]
    simp only [ha]
  rw [e,card_image_of_injective _ hi,card_image_of_injective _ hi,card_univ] at hz
  exact ⟨z,hz⟩


theorem opposed_of_embedding {Q : ι → Point} [Fintype ι] (f : Core.Image Q)
    (inj : Function.Injective (sites Q)) {H J : ℕ}
    {σ : complexField (Core.realField Q) →+* ℂ}
    (h₁ : ∀ i, σ (complexCode (Core.sites Q i)) = f (Core.split Q i).1)
    (h₂ : ∀ i, σ (complexCode (mirror (Core.sites Q i))) = f (Core.split Q i).2)
    (h : Crossed (univ.image (sites Q)) (primary (infiniteBin σ))
      (secondary (infiniteBin σ)) H J) :
    Opposite (fun i => f (Core.split Q i).1) (fun i => f (Core.split Q i).2) H J := by
  apply pull_opposite _ inj _ _ h
  · intro i j
    simp only [primary,infiniteBin,complexCode_sub,map_sub,h₁,mark]
  · intro i j
    simp only [secondary,infiniteBin,mirror_sub,complexCode_sub,map_sub,h₂,mark]

theorem crossed_of_incidence (inc : SmallIncidence) : CrossedSplit := by
  intro C H
  let B := 2*C+1
  obtain ⟨J,n,h⟩ := inc B (resolution B H)
  refine ⟨2*J + 832*(cost B H)^2,2*n+1,?_⟩
  intro P hn hp hd G hg hsize o e he Q f
  obtain ⟨inj,hp',heq,hd'⟩ := sites_data hg hp he
  let S := univ.image (sites Q)
  have hcnt : S.card = G.card := heq
  have hc : (Shapes.distances S).card ≤ B*S.card := by
    refine hd'.trans (hd.trans ?_)
    rw [hcnt]
    have aux := Nat.mul_le_mul_left C (show P.card ≤ 2*G.card by omega)
    unfold B
    linarith only [aux,Nat.zero_le G.card]
  have hs : n ≤ S.card := by omega
  have hs' : 0 < S.card := by omega
  obtain ⟨E,he',hi⟩ := h _ S hs hp' hc
  obtain ⟨σ,h₁,h₂⟩ := image_extension Q f
  have sp := head_of_incidence (scale_infinite σ)
    (secondary_scale (f := infiniteBin σ) (scale_infinite σ)) (coupled_infinite σ) he' hi
  exact opposed_of_embedding f inj h₁ h₂
    (crossed_of_head hp' hc hs' (scale_infinite σ) (shifts_infinite σ) sp)

theorem regular_of_incidence (inc : SmallIncidence) (graph : GraphExclusion) :
    Derivative.RegularCharts := regular_of_crossed (crossed_of_incidence inc) graph

end Erdos657.Charts
