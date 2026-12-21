import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.Ring

/-!
# Reconstruction and conjugates of a framed core

Finite and algebraic steps of Chapter 33, §§2–3. The two coordinates
are independent after applying a field embedding. No compatibility between that
embedding and complex conjugation is assumed.

The hypotheses about large subsets and rich classes are inputs to reconstruction.
The separate analytic problem of uniform separation of *distinct* arrays is
not part of the reconstruction argument.
-/

namespace Erdos657.Rigidity

variable {ι K : Type*} [Field K]

/-- Squared distance in split coordinates, with no conjugation. -/
def distSq (p a : K × K) : K := (p.1 - a.1) * (p.2 - a.2)

/-- The collinearity determinant of the anchors. -/
def orient (a b c : K × K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def toSplit (j : K) (p : K × K) : K × K :=
  (p.1 + j * p.2, p.1 - j * p.2)

theorem distSq_toSplit {j : K} (hj : j ^ 2 = -1) (p a : K × K) :
    distSq (toSplit j p) (toSplit j a) = (p.1 - a.1) ^ 2 + (p.2 - a.2) ^ 2 := by
  calc
    _ = (p.1 - a.1) ^ 2 - j ^ 2 * (p.2 - a.2) ^ 2 := by
      unfold distSq toSplit
      ring
    _ = _ := by rw [hj]; ring

theorem orient_toSplit (j : K) (a b c : K × K) :
    orient (toSplit j a) (toSplit j b) (toSplit j c) = -2 * j * orient a b c := by
  unfold orient toSplit
  ring

private theorem subtract_anchors {p q a b : K × K}
    (ha : distSq p a = distSq q a) (hb : distSq p b = distSq q b) :
    (p.1 - q.1) * (b.2 - a.2) + (p.2 - q.2) * (b.1 - a.1) = 0 := by
  calc
    _ = distSq p a - distSq q a - (distSq p b - distSq q b) := by
      unfold distSq
      ring
    _ = 0 := by rw [ha, hb]; ring

/-- Subtracting the first anchored equation from each of the others gives
two linear equations with determinant equal to the oriented area up to sign. -/
theorem three_anchors {p q a b c : K × K} (hd : orient a b c ≠ 0)
    (ha : distSq p a = distSq q a) (hb : distSq p b = distSq q b)
    (hc : distSq p c = distSq q c) : p = q := by
  have h₁ := subtract_anchors ha hb
  have h₂ := subtract_anchors ha hc
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    apply sub_eq_zero.mp
    rw [← mul_sub]
    calc
      _ = (b.1 - a.1) * ((p.1 - q.1) * (c.2 - a.2) + (p.2 - q.2) * (c.1 - a.1)) -
          (c.1 - a.1) * ((p.1 - q.1) * (b.2 - a.2) + (p.2 - q.2) * (b.1 - a.1)) := by
            unfold orient
            ring
      _ = 0 := by rw [h₁, h₂]; ring
  · apply mul_left_cancel₀ hd
    apply sub_eq_zero.mp
    rw [← mul_sub]
    calc
      _ = (c.2 - a.2) * ((p.1 - q.1) * (b.2 - a.2) + (p.2 - q.2) * (b.1 - a.1)) -
          (b.2 - a.2) * ((p.1 - q.1) * (c.2 - a.2) + (p.2 - q.2) * (c.1 - a.1)) := by
            unfold orient
            ring
      _ = 0 := by rw [h₁, h₂]; ring

section Rich

open Finset

/-- Distances from a fixed pin are injective. Including the pin itself
uses that distinct original sites have nonzero squared distance. -/
def Proper (P : ι → K × K) : Prop :=
  ∀ i, Function.Injective (fun a => distSq (P i) (P a))

/-- The qualitative consequence of positive covariance used here. -/
def Spans (P : ι → K × K) (W : Finset ι) : Prop :=
  ∀ x y : K, x ≠ 0 ∨ y ≠ 0 → ∀ t : K, ∃ i ∈ W, x * (P i).1 + y * (P i).2 ≠ t

theorem Spans.triple {P : ι → K × K} {W : Finset ι} (h : Spans P W) :
    ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, orient (P a) (P b) (P c) ≠ 0 := by
  obtain ⟨a, ha, _⟩ := h 1 0 (.inl one_ne_zero) 0
  obtain ⟨b, hb, hab⟩ := h 1 0 (.inl one_ne_zero) (P a).1
  have hd : (P b).1 - (P a).1 ≠ 0 := sub_ne_zero.mpr (by simpa using hab)
  obtain ⟨c, hc, hline⟩ := h (-((P b).2 - (P a).2)) ((P b).1 - (P a).1) (.inr hd)
    (-((P b).2 - (P a).2) * (P a).1 + ((P b).1 - (P a).1) * (P a).2)
  refine ⟨a, ha, b, hb, c, hc, ?_⟩
  intro heq
  apply hline
  apply sub_eq_zero.mp
  calc
    _ = orient (P a) (P b) (P c) := by unfold orient; ring
    _ = 0 := heq

/-- An edge of the same class survives completely inside the retained set. -/
def Represented (P : ι → K × K) (U : Finset ι) (i a : ι) : Prop :=
  ∃ u ∈ U, ∃ v ∈ U, distSq (P i) (P a) = distSq (P u) (P v)

/-- Each missing site has three independent anchors with internal representatives. -/
def Anchored (P : ι → K × K) (U : Finset ι) : Prop :=
  ∀ i ∉ U, ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, orient (P a) (P b) (P c) ≠ 0 ∧
    Represented P U i a ∧ Represented P U i b ∧ Represented P U i c

variable [Fintype ι] [DecidableEq ι]

/-- Count **ordered** edges. Each deleted site can destroy at most two
ordered edges of a fixed class, one in each position. -/
def Rich (P : ι → K × K) (U : Finset ι) (i a : ι) : Prop :=
  ∃ E : Finset (ι × ι), 2 * Uᶜ.card < E.card ∧
    ∀ e ∈ E, distSq (P i) (P a) = distSq (P e.1) (P e.2)

theorem Rich.represented {P : ι → K × K} {U : Finset ι} {i a : ι}
    (h : Rich P U i a) (hp : Proper P) : Represented P U i a := by
  obtain ⟨E, hcard, hE⟩ := h
  let A := E.filter (fun e => e.1 ∈ Uᶜ)
  let B := E.filter (fun e => e.2 ∈ Uᶜ)
  have hA : A.card ≤ Uᶜ.card := by
    refine card_le_card_of_injOn Prod.fst (fun e he => (mem_filter.mp he).2) ?_
    intro e he f hf heq
    have hd := (hE e (mem_filter.mp he).1).symm.trans (hE f (mem_filter.mp hf).1)
    rw [heq] at hd
    exact Prod.ext heq (hp f.1 hd)
  have hB : B.card ≤ Uᶜ.card := by
    have symm (p q : K × K) : distSq p q = distSq q p := by unfold distSq; ring
    refine card_le_card_of_injOn Prod.snd (fun e he => (mem_filter.mp he).2) ?_
    intro e he f hf heq
    have hd := (hE e (mem_filter.mp he).1).symm.trans (hE f (mem_filter.mp hf).1)
    rw [symm, symm (P f.1), heq] at hd
    exact Prod.ext (hp f.2 hd) heq
  by_contra hnone
  have hcover : E ⊆ A ∪ B := by
    intro e he
    by_cases hx : e.1 ∈ U
    · have hy : e.2 ∉ U := fun hy => hnone ⟨e.1, hx, e.2, hy, hE e he⟩
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨he, mem_compl.mpr hy⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨he, mem_compl.mpr hx⟩))
  have := (card_le_card hcover).trans (card_union_le A B)
  omega

/-- The numerical hypotheses of §2 suffice for the three-anchor argument. -/
theorem anchored_of_rich {P : ι → K × K} {U : Finset ι}
    (hp : Proper P) (hsize : 8 * Uᶜ.card < Fintype.card ι)
    (hspan : ∀ W : Finset ι, Fintype.card ι ≤ 2 * W.card → Spans P W)
    (hrich : ∀ i, ∃ J : Finset ι, 3 * Fintype.card ι ≤ 4 * J.card ∧
      ∀ a ∈ J, Rich P U i a) : Anchored P U := by
  intro i _
  obtain ⟨J, hJ, h⟩ := hrich i
  have hsub : J \ U ⊆ Uᶜ := fun _ ha => mem_compl.mpr (mem_sdiff.mp ha).2
  have hcard := card_le_card hsub
  have heq := card_sdiff_add_card_inter J U
  obtain ⟨a, ha, b, hb, c, hc, hd⟩ := (hspan (J ∩ U) (by omega)).triple
  exact ⟨a, (mem_inter.mp ha).2, b, (mem_inter.mp hb).2, c, (mem_inter.mp hc).2, hd,
    (h a (mem_inter.mp ha).1).represented hp, (h b (mem_inter.mp hb).1).represented hp,
    (h c (mem_inter.mp hc).1).represented hp⟩

end Rich

section Images

variable {F L : Type*} [Field F] [Field L] [Algebra F K] [Algebra F L]

/-- Separate affine changes include centering, rescaling and phase choices. -/
def normalize (f : K →ₐ[F] L) (s t : L × L) (p : K × K) : L × L :=
  (s.1 * f p.1 + t.1, s.2 * f p.2 + t.2)

theorem distSq_normalize (f : K →ₐ[F] L) (s t : L × L) (p a : K × K) :
    distSq (normalize f s t p) (normalize f s t a) = s.1 * s.2 * f (distSq p a) := by
  simp only [distSq, normalize, map_mul, map_sub]
  ring

theorem orient_normalize (f : K →ₐ[F] L) (s t : L × L) (a b c : K × K) :
    orient (normalize f s t a) (normalize f s t b) (normalize f s t c) =
      s.1 * s.2 * f (orient a b c) := by
  simp only [orient, normalize, map_mul, map_sub]
  ring

/-- Agreement on a retained set propagates to the entire core. The scale
products for the two embeddings need not agree. -/
theorem extend_agreement {P : ι → K × K} {U : Finset ι} (ha : Anchored P U)
    {f g : K →ₐ[F] L} {s t r w : L × L} (hr : r.1 * r.2 ≠ 0)
    (h : ∀ i ∈ U, normalize f s t (P i) = normalize g r w (P i)) :
    ∀ i, normalize f s t (P i) = normalize g r w (P i) := by
  intro i
  by_cases hi : i ∈ U
  · exact h i hi
  obtain ⟨a, haU, b, hbU, c, hcU, hd, ha', hb', hc'⟩ := ha i hi
  have hdist (j : ι) (hj : j ∈ U) (hrep : Represented P U i j) :
      distSq (normalize f s t (P i)) (normalize g r w (P j)) =
      distSq (normalize g r w (P i)) (normalize g r w (P j)) := by
    obtain ⟨u, hu, v, hv, he⟩ := hrep
    calc
      _ = distSq (normalize f s t (P u)) (normalize f s t (P v)) := by
        rw [← h j hj, distSq_normalize, distSq_normalize, he]
      _ = distSq (normalize g r w (P u)) (normalize g r w (P v)) := by
        rw [h u hu, h v hv]
      _ = _ := by rw [distSq_normalize, distSq_normalize, he]
  refine three_anchors ?_ (hdist a haU ha') (hdist b hbU hb') (hdist c hcU hc')
  rw [orient_normalize]
  exact mul_ne_zero hr ((map_ne_zero_iff g g.injective).mpr hd)

/-- The generators of the split-coordinate field. -/
def coordinates (P : ι → K × K) : Set K :=
  Set.range (fun i => (P i).1) ∪ Set.range (fun i => (P i).2)

/-- A fixed frame makes the map from embeddings to normalized restrictions
injective, even modulo arbitrary invertible changes of the two coordinates. -/
theorem embedding_eq_of_normalized {P : ι → K × K} {U : Finset ι} (ha : Anchored P U)
    {o e : ι} (ho : P o = (0, 0)) (he : P e = (1, 1))
    (hgen : IntermediateField.adjoin F (coordinates P) = ⊤)
    {f g : K →ₐ[F] L} {s t r w : L × L} (hr : r.1 * r.2 ≠ 0)
    (h : ∀ i ∈ U, normalize f s t (P i) = normalize g r w (P i)) : f = g := by
  have hall := extend_agreement ha hr h
  have ht : t = w := by simpa [ho, normalize] using hall o
  subst w
  have hs : s = r := by
    have he' := hall e
    simp only [he, normalize, map_one, mul_one, Prod.mk.injEq] at he'
    exact Prod.ext (add_right_cancel he'.1) (add_right_cancel he'.2)
  subst s
  have hp (i : ι) : f (P i).1 = g (P i).1 ∧ f (P i).2 = g (P i).2 := by
    have hi := hall i
    simp only [normalize, Prod.mk.injEq] at hi
    exact ⟨mul_left_cancel₀ (mul_ne_zero_iff.mp hr).1 (add_right_cancel hi.1),
           mul_left_cancel₀ (mul_ne_zero_iff.mp hr).2 (add_right_cancel hi.2)⟩
  apply AlgHom.ext
  intro x
  have hx : x ∈ IntermediateField.adjoin F (coordinates P) := by rw [hgen]; trivial
  refine IntermediateField.adjoin_induction F (p := fun y _ => f y = g y)
    ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hp i).1
    · exact (hp i).2
  · intro y
    rw [f.commutes, g.commutes]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro x _ hx
    rw [map_inv₀, map_inv₀, hx]
  · intro x y _ _ hx hy
    rw [map_mul, map_mul, hx, hy]

end Images

section Midpoint

/-- First variation of the product along an ordered edge. -/
def variation (X V : ι → K × K) (i j : ι) : K :=
  ((X i).1 - (X j).1) * ((V i).2 - (V j).2) +
    ((X i).2 - (X j).2) * ((V i).1 - (V j).1)

def midpoint (X Y : ι → K × K) (i : ι) : K × K :=
  (((X i).1 + (Y i).1) / 2, ((X i).2 + (Y i).2) / 2)

def velocity (X Y : ι → K × K) (t : K) (i : ι) : K × K :=
  (((Y i).1 - (X i).1) / t, ((Y i).2 - (X i).2) / t)

theorem midpoint_identity [CharZero K] (X Y : ι → K × K) (t : K) (i j : ι) :
    variation (midpoint X Y) (velocity X Y t) i j =
      (distSq (Y i) (Y j) - distSq (X i) (X j)) / t := by
  unfold variation midpoint velocity distSq
  ring

/-- Comparisons hold exactly at the midpoint, before passage to a limit. -/
theorem variation_eq [CharZero K] {X Y : ι → K × K} (t : K) {i j u v : ι}
    (hX : distSq (X i) (X j) = distSq (X u) (X v))
    (hY : distSq (Y i) (Y j) = distSq (Y u) (Y v)) :
    variation (midpoint X Y) (velocity X Y t) i j =
    variation (midpoint X Y) (velocity X Y t) u v := by
  rw [midpoint_identity, midpoint_identity, hX, hY]

/-- In split coordinates every infinitesimal similarity is diagonal. -/
theorem infinitesimal_diagonal {a b c d s : K}
    (h : ∀ x y : K, x * (c * x + d * y) + y * (a * x + b * y) = s * (x * y)) :
    b = 0 ∧ c = 0 ∧ a + d = s := by
  have hb : b = 0 := by simpa using h 0 1
  have hc : c = 0 := by simpa using h 1 0
  exact ⟨hb, hc, by simpa [hb, hc, add_comm] using h 1 1⟩

/-- Applied to each coordinate of an affine infinitesimal similarity, with
`Y` the conjugate of `X`. Only the indicated moments are needed. Functions
may be taken modulo almost-everywhere equality in an algebra of bounded
random variables, with expectation as the linear functional `E`. -/
theorem affine_velocity_zero {A : Type*} [CommRing A] [Algebra K A]
    (E : A →ₗ[K] K) {X Y U : A} {a b : K} (haff : U = a • X + b • (1 : A))
    (hone : E 1 = 1) (hx : E X = 0) (hu : E U = 0)
    (hxx : E (Y * X) = 1) (hxu : E (Y * U) = 0) : U = 0 := by
  have hb : b = 0 := by simpa [haff, hx, hone] using hu
  have h : U = a • X := by simpa [hb] using haff
  have ha : a = 0 := by simpa [h, mul_smul_comm, hxx] using hxu
  simpa [ha] using h

end Midpoint

section Conjugates

open MvPolynomial

variable {F L : Type*} [Field F] [Field L] [Algebra F K] [Algebra F L]

/-- Translate all indeterminates by the same integer. The reverse translation
gives a left inverse, independently of the size of the index set. -/
private theorem shift_injective (F ι : Type*) [Field F] (n : ℕ) :
    Function.Injective (aeval (R := F) (fun i : ι => X i + (n : MvPolynomial ι F))) := by
  let f := aeval (R := F) (fun i : ι => X i + (n : MvPolynomial ι F))
  let g := aeval (R := F) (fun i : ι => X i - (n : MvPolynomial ι F))
  have h : g.comp f = AlgHom.id F (MvPolynomial ι F) := by
    ext i
    simp [g, f]
  have hi : Function.LeftInverse g f := fun x => DFunLike.congr_fun h x
  exact hi.injective

/-- A nonempty algebraically independent family generates a field with
infinitely many embeddings into any characteristic-zero field already
containing a copy of the ambient field. -/
theorem infinite_embeddings_of_independent [CharZero L] (f : K →ₐ[F] L)
    {x : ι → K} (hx : AlgebraicIndependent F x) (i : ι) :
    Infinite (IntermediateField.adjoin F (Set.range x) →ₐ[F] L) := by
  let shift (n : ℕ) := aeval (R := F) (fun j : ι => X j + (n : MvPolynomial ι F))
  let eval (n : ℕ) : MvPolynomial ι F →ₐ[F] L := (f.comp (aeval x)).comp (shift n)
  have hinj (n : ℕ) : Function.Injective (eval n) :=
    f.injective.comp (Function.Injective.comp (algebraicIndependent_iff_injective_aeval.mp hx)
      (shift_injective F ι n))
  let φ (n : ℕ) : IntermediateField.adjoin F (Set.range x) →ₐ[F] L :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial ι F)) (hinj n)).comp hx.reprField
  let u := hx.aevalEquivField
    (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (X i))
  have hu (n : ℕ) : φ n u = f (x i) + n := by
    simp [φ, u, AlgebraicIndependent.reprField, eval, shift]
  refine Infinite.of_injective φ ?_
  intro n m h
  have hval : f (x i) + n = f (x i) + m := by rw [← hu, ← hu, h]
  exact Nat.cast_injective (R := L) (add_left_cancel hval)

/-- Finiteness of the set of embeddings alone forces algebraicity, provided
at least one embedding exists. No finite generation hypothesis is needed. -/
theorem algebraic_of_finite_embeddings [CharZero L] [IsAlgClosed L]
    (f : K →ₐ[F] L) [Finite (K →ₐ[F] L)] : Algebra.IsAlgebraic F K := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F K
  apply hx.isEmpty_iff_isAlgebraic.mp
  refine ⟨fun i => ?_⟩
  let A := IntermediateField.adjoin F (Set.range x)
  have : Algebra.IsAlgebraic A K := hx.isAlgebraic_field
  have : Finite (A →ₐ[F] L) :=
    Finite.of_surjective (fun g : K →ₐ[F] L => g.domRestrict A)
      IsAlgClosed.surjective_domRestrict_of_isAlgebraic
  have : Infinite (A →ₐ[F] L) := infinite_embeddings_of_independent f hx.1 i
  exact not_finite (A →ₐ[F] L)

/-- A finite coding of all conjugates gives a degree bound, starting from a
finitely generated field with no algebraicity assumption. -/
theorem degree_of_embedding_code [CharZero F] [CharZero L] [IsAlgClosed L]
    {S : Set K} (hS : S.Finite) (hgen : IntermediateField.adjoin F S = ⊤)
    (f : K →ₐ[F] L) {B : Type*} [Fintype B]
    (code : (K →ₐ[F] L) → B) (hinj : Function.Injective code) :
    FiniteDimensional F K ∧ Module.finrank F K ≤ Fintype.card B := by
  have : Finite (K →ₐ[F] L) := Finite.of_injective code hinj
  have : Algebra.IsAlgebraic F K := algebraic_of_finite_embeddings f
  have : Finite S := hS
  have hfin : FiniteDimensional F (IntermediateField.adjoin F S) :=
    IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  rw [hgen] at hfin
  have : FiniteDimensional F K :=
    Module.Finite.of_surjective (IntermediateField.topEquiv.toLinearEquiv.toLinearMap)
      IntermediateField.topEquiv.surjective
  refine ⟨inferInstance, ?_⟩
  rw [← AlgHom.card F K L]
  exact Fintype.card_le_of_injective code hinj

/-- Combine anchor reconstruction and conjugate counting. The analytic
inputs are explicit. On any chart, a common packing cell puts the two
normalized arrays closer than `δ`, and arrays that close coincide up to
separate affine changes. This allows the alignments to depend on the pair. -/
theorem degree_of_packing [CharZero F] [CharZero L] [IsAlgClosed L] [Finite ι]
    {P : ι → K × K} {o e : ι} (ho : P o = (0, 0)) (he : P e = (1, 1))
    (hgen : IntermediateField.adjoin F (coordinates P) = ⊤) (f₀ : K →ₐ[F] L)
    {I B D : Type*} [Fintype I] [Fintype B] [Preorder D]
    (U : I → Finset ι) (ha : ∀ k, Anchored P (U k))
    (chart : (K →ₐ[F] L) → I) (s t : (K →ₐ[F] L) → L × L)
    (hs : ∀ f, (s f).1 * (s f).2 ≠ 0)
    (d : I → (ι → L × L) → (ι → L × L) → D) (δ : D)
    (hpack : ∀ k, ∃ bin : (ι → L × L) → B, ∀ f g, chart f = k → chart g = k →
      bin (normalize f (s f) (t f) ∘ P) = bin (normalize g (s g) (t g) ∘ P) →
      d k (normalize f (s f) (t f) ∘ P) (normalize g (s g) (t g) ∘ P) < δ)
    (hsep : ∀ k f g, chart f = k → chart g = k →
      d k (normalize f (s f) (t f) ∘ P) (normalize g (s g) (t g) ∘ P) < δ →
      ∃ a b : L × L, ∀ i ∈ U k, normalize f a b (P i) = normalize g (s g) (t g) (P i)) :
    FiniteDimensional F K ∧ Module.finrank F K ≤ Fintype.card I * Fintype.card B := by
  let bin (k : I) := (hpack k).choose
  let code (f : K →ₐ[F] L) := (chart f, bin (chart f) (normalize f (s f) (t f) ∘ P))
  have hinj : Function.Injective code := by
    intro f g h
    have hk : chart f = chart g := congrArg Prod.fst h
    have hb : bin (chart f) (normalize f (s f) (t f) ∘ P) =
        bin (chart g) (normalize g (s g) (t g) ∘ P) := congrArg Prod.snd h
    rw [← hk] at hb
    have hclose := (hpack (chart f)).choose_spec f g rfl hk.symm hb
    obtain ⟨a, b, hab⟩ := hsep (chart f) f g rfl hk.symm hclose
    exact embedding_eq_of_normalized (ha (chart f)) ho he hgen (hs g) hab
  have hfinite : (coordinates P).Finite := (Set.finite_range _).union (Set.finite_range _)
  rw [← Fintype.card_prod]
  exact degree_of_embedding_code hfinite hgen f₀ code hinj

end Conjugates

section Cartesian

open IntermediateField Polynomial

variable (F : Type*) [Field F] [Algebra F K]

/-- The coordinate field in a common overfield. For a planar configuration
take `F = ℚ`, `K = ℂ` and the original Cartesian coordinates inside `ℂ`. -/
def coordField (P : ι → K × K) : IntermediateField F K :=
  IntermediateField.adjoin F (coordinates P)

theorem cartesian_le_split [CharZero K] {j : K} (hj : j ^ 2 = -1) (P : ι → K × K) :
    coordField F P ≤ coordField F (toSplit j ∘ P) ⊔ F⟮j⟯ := by
  let E := coordField F (toSplit j ∘ P) ⊔ F⟮j⟯
  have hj' : j ∈ E := le_sup_right (a := coordField F (toSplit j ∘ P))
    (b := F⟮j⟯) (mem_adjoin_simple_self F j)
  have htwo : (2 : K) ∈ E := by rw [← one_add_one_eq_two]; exact E.add_mem E.one_mem E.one_mem
  have hv (i : ι) : (toSplit j (P i)).1 ∈ E ∧ (toSplit j (P i)).2 ∈ E := by
    have hle : coordField F (toSplit j ∘ P) ≤ E := le_sup_left
    exact ⟨hle (subset_adjoin F _ (.inl ⟨i, rfl⟩)), hle (subset_adjoin F _ (.inr ⟨i, rfl⟩))⟩
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · have hx : (P i).1 = ((toSplit j (P i)).1 + (toSplit j (P i)).2) / 2 := by
      unfold toSplit
      ring
    change (P i).1 ∈ E
    rw [hx]
    exact E.div_mem (E.add_mem (hv i).1 (hv i).2) htwo
  · have hy : (P i).2 = j * ((toSplit j (P i)).2 - (toSplit j (P i)).1) / 2 := by
      calc
        _ = -(j ^ 2) * (P i).2 := by rw [hj]; ring
        _ = _ := by unfold toSplit; ring
    change (P i).2 ∈ E
    rw [hy]
    exact E.div_mem (E.mul_mem hj' (E.sub_mem (hv i).2 (hv i).1)) htwo

/-- Adjoining a square root of `-1` costs at most a factor of two in
degree. In particular this transfers the bound to the Cartesian field. -/
theorem cartesian_degree [CharZero K] {j : K} (hj : j ^ 2 = -1) (P : ι → K × K)
    (hfin : FiniteDimensional F (coordField F (toSplit j ∘ P))) :
    FiniteDimensional F (coordField F P) ∧
      Module.finrank F (coordField F P) ≤ 2 * Module.finrank F (coordField F (toSplit j ∘ P)) := by
  have hm := monic_X_pow_add_C (1 : F) (by decide : (2 : ℕ) ≠ 0)
  have he : aeval j (X ^ 2 + C (1 : F)) = 0 := by simp [hj]
  have hint : IsIntegral F j := ⟨_, hm, he⟩
  have : FiniteDimensional F F⟮j⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hdeg : Module.finrank F F⟮j⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.min F j hm he)).trans_eq natDegree_X_pow_add_C
  have hle := cartesian_le_split F hj P
  refine ⟨Module.Finite.of_injective (inclusion hle).toLinearMap (inclusion hle).injective, ?_⟩
  rw [mul_comm]
  exact (finrank_le_of_le_right hle).trans
    ((finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ hdeg))

end Cartesian

end Erdos657.Rigidity
