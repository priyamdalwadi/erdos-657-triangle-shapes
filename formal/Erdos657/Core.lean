import Erdos657.Reduction
import Erdos657.Rigidity
import Erdos657.Selection
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Tactic.FieldSimp

/-!
# From geometric estimates for normalized images to the core reduction

This file uses `Selection` to extract the core, fixes its frame, constructs
the split-coordinate field and its actual generators, and descends the
Cartesian coordinates to a subfield of the reals. The required estimates
on normalized arrays are stated separately below.
-/

namespace Erdos657.Core
open Finset Rigidity Selection
noncomputable section

abbrev Point := ℝ × ℝ

def d (x y : Point) := Heron.sq (x - y)

theorem d_symm (x y : Point) : d x y = d y x := by
  simp only [d, Heron.sq, Prod.fst_sub, Prod.snd_sub]
  ring

@[simp] theorem d_self (x : Point) : d x x = 0 := by simp [d, Heron.sq]

theorem d_ne {x y : Point} (h : x ≠ y) : d x y ≠ 0 := by
  intro he
  have h₁ := sq_nonneg (x - y).1
  have h₂ := sq_nonneg (x - y).2
  unfold d Heron.sq at he
  exact h (sub_eq_zero.mp (Prod.ext (sq_eq_zero_iff.mp (by linarith))
    (sq_eq_zero_iff.mp (by linarith))))

theorem pin_inj {P : Finset Point} (hp : Reduction.Proper P) {x : Point} (hx : x ∈ P) :
    Set.InjOn (d x) (P : Set Point) := by
  intro y hy z hz h
  by_cases hxy : x = y
  · subst y
    rw [d_self] at h
    exact by_contra fun hxz => d_ne hxz h.symm
  by_cases hxz : x = z
  · subst z
    rw [d_self] at h
    exact (d_ne hxy h).elim
  rw [d_symm x y, d_symm x z] at h
  exact hp x hx y hy z hz hxy hxz h

theorem select {P : Finset Point} {C : ℕ} (hn : 16 ≤ P.card)
    (hp : Reduction.Proper P) (hD : (Shapes.distances P).card ≤ C * P.card) :
    ∃ G ⊆ P, 7 * P.card ≤ 8 * G.card ∧ RichRows d (cutoff C P.card) G := by
  apply select_core P d (Shapes.distances P) C hn hD
  · exact fun _ hx => (pin_inj hp hx).mono (fun _ hy => (mem_erase.mp hy).2)
  intro x hx y hy
  obtain ⟨hne, hy⟩ := mem_erase.mp hy
  exact mem_erase.mpr ⟨d_ne hne.symm, mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩

/-- Translate the first label to the origin and divide by the vector between
the two labels, writing complex division in real coordinates. -/
def frame (o e x : Point) : Point :=
  let a := e - o
  let b := x - o
  ((a.1 * b.1 + a.2 * b.2) / d e o, (a.1 * b.2 - a.2 * b.1) / d e o)

@[simp] theorem frame_zero (o e : Point) : frame o e o = (0, 0) := by simp [frame]

theorem frame_one {o e : Point} (he : e ≠ o) : frame o e e = (1, 0) := by
  have h := div_self (d_ne he)
  change (((e - o).1 * (e - o).1 + (e - o).2 * (e - o).2) / d e o,
    ((e - o).1 * (e - o).2 - (e - o).2 * (e - o).1) / d e o) = _
  rw [← sq, ← sq, show (e - o).1 * (e - o).2 - (e - o).2 * (e - o).1 = 0 by ring,
    zero_div]
  exact Prod.ext h rfl

theorem frame_scale {o e : Point} (he : e ≠ o) (x y : Point) :
    d (frame o e x) (frame o e y) * d e o = d x y := by
  have hd := d_ne he
  change Heron.sq (frame o e x - frame o e y) * d e o = Heron.sq (x - y)
  simp only [frame, Heron.sq, Prod.fst_sub, Prod.snd_sub]
  field_simp
  simp only [d, Heron.sq, Prod.fst_sub, Prod.snd_sub]
  ring

variable {ι : Type*}

def complexify (Q : ι → Point) (i : ι) : ℂ × ℂ := ((Q i).1, (Q i).2)

abbrev SplitField (Q : ι → Point) :=
  coordField ℚ (toSplit Complex.I ∘ complexify Q)

def split (Q : ι → Point) (i : ι) : SplitField Q × SplitField Q :=
  (⟨(toSplit Complex.I (complexify Q i)).1,
     IntermediateField.subset_adjoin ℚ _ (.inl ⟨i, rfl⟩)⟩,
   ⟨(toSplit Complex.I (complexify Q i)).2,
     IntermediateField.subset_adjoin ℚ _ (.inr ⟨i, rfl⟩)⟩)

theorem split_generates (Q : ι → Point) :
    IntermediateField.adjoin ℚ (coordinates (split Q)) = ⊤ := by
  apply IntermediateField.lift_injective (SplitField Q)
  erw [IntermediateField.lift_top]
  unfold IntermediateField.lift
  erw [IntermediateField.adjoin_map]
  have h : (SplitField Q).val '' coordinates (split Q) =
      coordinates (toSplit Complex.I ∘ complexify Q) := by
    simp only [coordinates, Set.image_union, ← Set.range_comp]
    rfl
  rw [h]
  rfl

theorem split_dist (Q : ι → Point) (i j : ι) :
    (SplitField Q).val (distSq (split Q i) (split Q j)) = (d (Q i) (Q j) : ℂ) := by
  change distSq (toSplit Complex.I (complexify Q i)) (toSplit Complex.I (complexify Q j)) = _
  rw [distSq_toSplit Complex.I_sq]
  simp [complexify, d, Heron.sq]

theorem split_zero {Q : ι → Point} {i : ι} (hi : Q i = (0, 0)) : split Q i = (0, 0) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [split, toSplit, complexify, hi]

theorem split_one {Q : ι → Point} {i : ι} (hi : Q i = (1, 0)) : split Q i = (1, 1) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [split, toSplit, complexify, hi]

/-- Pull the Cartesian field back along the usual inclusion of the reals. -/
def realField (Q : ι → Point) : Subfield ℝ :=
  (coordField ℚ (complexify Q)).toSubfield.comap Complex.ofRealHom

def sites (Q : ι → Point) (i : ι) : realField Q × realField Q :=
  (⟨(Q i).1, show (complexify Q i).1 ∈ coordField ℚ (complexify Q) from
      IntermediateField.subset_adjoin ℚ _ (.inl ⟨i, rfl⟩)⟩,
   ⟨(Q i).2, show (complexify Q i).2 ∈ coordField ℚ (complexify Q) from
      IntermediateField.subset_adjoin ℚ _ (.inr ⟨i, rfl⟩)⟩)

theorem real_degree {Q : ι → Point} {B : ℕ} (hfin : FiniteDimensional ℚ (SplitField Q))
    (hdeg : Module.finrank ℚ (SplitField Q) ≤ B) : Reduction.DegreeAtMost (realField Q) (2 * B) := by
  obtain ⟨hf, hc⟩ := cartesian_degree ℚ Complex.I_sq (complexify Q) hfin
  let E := coordField ℚ (complexify Q)
  let f : realField Q →+* E :=
    (Complex.ofRealHom.comp (realField Q).subtype).codRestrict E fun x => x.2
  let L := f.toRatAlgHom.toLinearMap
  have hi : Function.Injective L := f.injective
  exact ⟨Module.Finite.of_injective L hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans
      (hc.trans (Nat.mul_le_mul_left 2 hdeg))⟩

section Framed

variable {P G : Finset Point} {o e : G}

def array (o e : G) (x : G) : Point := frame o e x

theorem scale (he : e ≠ o) (x y : G) : d (array o e x) (array o e y) * d e o = d x y :=
  frame_scale (fun h => he (Subtype.ext h)) x y

theorem split_eq (he : e ≠ o) (x y u v : G) :
    distSq (split (array o e) x) (split (array o e) y) =
    distSq (split (array o e) u) (split (array o e) v) ↔ d x y = d u v := by
  have hi : Function.Injective (SplitField (array o e)).val :=
    (SplitField (array o e)).val.injective
  rw [← hi.eq_iff, split_dist, split_dist,
    Complex.ofReal_inj, ← mul_left_inj' (d_ne (show e.val ≠ o.val from fun h =>
      he (Subtype.ext h))), scale he, scale he]

/-- All original distance classes are preserved. This argument uses the
common nonzero factor and does not require that the factor lie in the
new real field. -/
theorem transfer (hGP : G ⊆ P) (hp : Reduction.Proper P) (he : e ≠ o) :
    ∃ R : Finset (realField (array o e) × realField (array o e)),
      Reduction.Proper R ∧ R.card = G.card ∧
        (Shapes.distances R).card ≤ (Shapes.distances P).card := by
  let Q := array o e
  let R := univ.image (sites Q)
  let f (t : realField Q) : ℝ := (t : ℝ) * d e o
  have fd (x y : G) : f (Heron.sq (sites Q x - sites Q y)) = d x y := scale he x y
  have inj : Function.Injective (sites Q) := by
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
    exact congrArg (sites Q) (Subtype.ext
      (pin_inj hp (hGP x.2) (hGP y.2) (hGP z.2) hm))
  · rw [show R = univ.image (sites Q) from rfl, card_image_of_injective _ inj,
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

theorem anchored (hGP : G ⊆ P) (hp : Reduction.Proper P) (he : e ≠ o)
    {m : ℕ} (hr : RichRows d m G) {U : Finset G}
    (hsize : 8 * Uᶜ.card < G.card) (hdel : 2 * Uᶜ.card < m)
    (hspan : ∀ W : Finset G, G.card ≤ 2 * W.card → Spans (split (array o e)) W) :
    Anchored (split (array o e)) U := by
  apply anchored_of_rich
  · intro x y z h
    have hd := (split_eq he x y x z).mp h
    exact Subtype.ext (pin_inj hp (hGP x.2) (hGP y.2) (hGP z.2) hd)
  · rwa [Fintype.card_coe]
  · simpa only [Fintype.card_coe] using hspan
  intro i
  obtain ⟨J, hJ, hs, hr'⟩ := hr i i.2
  let place (x : J) : G := ⟨x.val, hJ x.2⟩
  have hi : Function.Injective place :=
    fun _ _ h => Subtype.ext (congrArg (fun z : G => z.val) h)
  refine ⟨J.attach.image place, ?_, ?_⟩
  · rw [Fintype.card_coe, card_image_of_injective _ hi, card_attach]
    exact hs
  intro a ha
  obtain ⟨y, _, rfl⟩ := mem_image.mp ha
  let E := edges d G (d i y)
  let move (z : E) : G × G :=
    (⟨z.val.1, (mem_offDiag.mp (mem_filter.mp z.2).1).1⟩,
      ⟨z.val.2, (mem_offDiag.mp (mem_filter.mp z.2).1).2.1⟩)
  have hm : Function.Injective move := by
    intro z w h
    exact Subtype.ext (Prod.ext (congrArg (fun p : G × G => p.1.val) h)
      (congrArg (fun p : G × G => p.2.val) h))
  refine ⟨E.attach.image move, ?_, ?_⟩
  · rw [card_image_of_injective _ hm, card_attach]
    exact hdel.trans_le (hr' y y.2)
  intro z hz
  obtain ⟨w, _, rfl⟩ := mem_image.mp hz
  exact (split_eq he _ _ _ _).mpr (mem_filter.mp w.2).2.symm

end Framed

/-! ## Geometric estimates still required

Packing is at one fixed positive resolution for bounded normalized images.
The separation statement concerns ordinary distances between representatives
and permits an independent phase adjustment in each coordinate.
-/

abbrev Image (Q : ι → Point) := SplitField Q →ₐ[ℚ] ℂ

def gap (U : Finset ι) (X Y : ι → ℂ × ℂ) : ℝ :=
  (∑ i ∈ U, (‖(X i).1 - (Y i).1‖ ^ 2 + ‖(X i).2 - (Y i).2‖ ^ 2)) / U.card

def Normalized (U : Finset ι) (R : ℝ) (X : ι → ℂ × ℂ) : Prop :=
  (∑ i ∈ U, (X i).1) = 0 ∧ (∑ i ∈ U, (X i).2) = 0 ∧
  (∑ i ∈ U, ‖(X i).1‖ ^ 2) = U.card ∧ (∑ i ∈ U, ‖(X i).2‖ ^ 2) = U.card ∧
  ∀ i ∈ U, ‖(X i).1‖ ≤ R ∧ ‖(X i).2‖ ≤ R

def row (Q : ι → Point) (f : Image Q) (s t : ℂ × ℂ) :=
  normalize f s t ∘ split Q

/-- Boundedly many cells suffice at any prescribed resolution. Only
images of the split-coordinate field are used. -/
def Packing : Prop :=
  ∀ C : ℕ, ∀ R δ : ℝ, 0 < δ → ∃ B n₀ : ℕ, ∀ P : Finset Point,
    n₀ ≤ P.card → Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card →
    ∃ bin : (G → ℂ × ℂ) → Fin B,
      ∀ (f g : Image (array o e)) (s t a b : ℂ × ℂ),
      let X := row (array o e) f s t
      let Y := row (array o e) g a b
      Normalized U R X → Normalized U R Y → bin X = bin Y → gap U X Y < δ

/-- One bounded list of large subconfigurations for all embeddings. The
number of cells and the number of embeddings do not occur in this input. -/
def SeparatedCharts (Q : ι → Point) [Fintype ι] [DecidableEq ι]
    (m A : ℕ) (R δ : ℝ) : Prop :=
  ∃ (U : Fin A → Finset ι) (k : Image Q → Fin A) (s t : Image Q → ℂ × ℂ),
    (∀ i, 8 * (U i)ᶜ.card < Fintype.card ι ∧ 2 * (U i)ᶜ.card < m) ∧
    (∀ f, (s f).1 * (s f).2 ≠ 0) ∧
    (∀ f, Normalized (U (k f)) R (row Q f (s f) (t f))) ∧
    ∀ i f g, k f = i → k g = i →
      gap (U i) (row Q f (s f) (t f)) (row Q g (s g) (t g)) < δ →
      ∃ a b : ℂ × ℂ, ∀ x ∈ U i,
        normalize f a b (split Q x) = normalize g (s g) (t g) (split Q x)

def Separation : Prop :=
  ∀ C : ℕ, ∃ A n₀ : ℕ, ∃ R δ : ℝ, 0 < δ ∧ ∀ P : Finset Point,
    n₀ ≤ P.card → Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → RichRows d (cutoff C P.card) G →
    ∀ o e : G, e ≠ o → SeparatedCharts (array o e) (cutoff C P.card) A R δ

/-- The qualitative consequence of the physical covariance estimate. -/
def Noncollinearity : Prop :=
  ∀ C : ℕ, ∃ n₀ : ℕ, ∀ P : Finset Point,
    n₀ ≤ P.card → Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    ∀ W : Finset G, G.card ≤ 2 * W.card → Spans (split (array o e)) W

theorem core_of_estimates (line : Noncollinearity) (pack : Packing) (sep : Separation) :
    Reduction.CoreReduction := by
  intro C
  obtain ⟨A, n₁, R, δ, hd, hs⟩ := sep C
  obtain ⟨B, n₂, hb⟩ := pack C R δ hd
  obtain ⟨n₃, hl⟩ := line C
  refine ⟨2 * (A * B), n₁ + n₂ + n₃ + 16, ?_⟩
  intro P hn hp hD
  obtain ⟨G, hG, hlarge, hrows⟩ := select (by omega) hp hD
  obtain ⟨o, ho, e, he, hne⟩ := one_lt_card.mp (show 1 < G.card by omega)
  let x : G := ⟨o, ho⟩
  let y : G := ⟨e, he⟩
  have hy : y ≠ x := fun h => hne (congrArg Subtype.val h.symm)
  obtain ⟨U, k, s, t, hU, hscale, hnorm, hsep⟩ :=
    hs P (by omega) hp hD G hG hlarge hrows x y hy
  have hsize (i : Fin A) : 8 * (U i)ᶜ.card < G.card := by
    simpa only [Fintype.card_coe] using (hU i).1
  have ha (i : Fin A) := anchored hG hp hy hrows (hsize i) (hU i).2
    (hl P (by omega) hp hD G hG hlarge x y hy)
  have hz : array x y x = (0, 0) := frame_zero _ _
  have hone : array x y y = (1, 0) := frame_one (fun h => hy (Subtype.ext h))
  have hdeg : FiniteDimensional ℚ (SplitField (array x y)) ∧
      Module.finrank ℚ (SplitField (array x y)) ≤ A * B := by
    rw [← Fintype.card_fin A, ← Fintype.card_fin B]
    refine degree_of_packing (split_zero hz) (split_one hone) (split_generates _)
      (SplitField (array x y)).val U ha k s t hscale (fun i => gap (U i)) δ ?_ hsep
    intro i
    obtain ⟨bin, hbin⟩ := hb P (by omega) hp hD G hG hlarge x y hy (U i) (hsize i)
    refine ⟨bin, fun f g hf hg hfg =>
      hbin f g (s f) (t f) (s g) (t g) ?_ ?_ hfg⟩
    · rw [← hf]
      exact hnorm f
    · rw [← hg]
      exact hnorm g
  obtain ⟨S, hproper, hcard, hq⟩ := transfer hG hp hy
  exact ⟨_, real_degree hdeg.1 hdeg.2, S, hproper, by omega, hq⟩

end
end Erdos657.Core
