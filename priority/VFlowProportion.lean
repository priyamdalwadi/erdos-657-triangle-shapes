import VFlowDispersed

/-!
# One proportional pair of embeddings suffices

The scale and edges on which proportionality holds may vary with the
list. The sample size and the required density are uniform in the
number of sites.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

open Core Rigidity Sampling

variable {P G : Finset Point}

def proportional (o e : G) (f g : Image (array o e)) (a : ℂ) :=
  G.attach.offDiag.filter (fun p => f (edgeLength o e p) = a * g (edgeLength o e p))

theorem proportional_le {o e : G} (f g : Image (array o e)) {a : ℂ} (ha : a ≠ 0) :
    (proportional o e f g a).card^2 ≤ (ratioAgreements o e f g).card := by
  rw [pow_two,← card_product]
  apply card_le_card
  rintro ⟨p,q⟩ hpq
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨p₁,p₂⟩ := mem_filter.mp hp
  obtain ⟨q₁,q₂⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨mem_product.mpr ⟨p₁,q₁⟩,?_⟩
  simp only [relative,map_div₀,p₂,q₂,mul_div_mul_left _ _ ha]

theorem separated_scales (pack : Core.Packing) (charts : Derivative.RegularCharts)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes) (C k t : ℕ) :
    ∃ n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
      (Shapes.distances P).card ≤ C*P.card →
      ∀ G ⊆ P, ∀ o e : G, e ≠ o →
      ∃ w : Fin t → Image (array o e), ∀ i j, i ≠ j → ∀ a : ℂ, a ≠ 0 →
      k * (proportional o e (w i) (w j) a).card < P.card^2 := by
  obtain ⟨N,get⟩ := dispersed pack charts arith many C (k^2) t
  refine ⟨N,?_⟩
  intro P hn hp hd G sub o e he
  obtain ⟨w,sep⟩ := get P hn hp hd G sub o e he
  refine ⟨w,?_⟩
  intro i j ne a ha
  by_contra! big
  have h := Nat.pow_le_pow_left big 2
  rw [mul_pow] at h
  exact (not_le_of_gt (sep i j ne)) (h.trans (Nat.mul_le_mul_left _ (proportional_le _ _ ha)))

def ProportionalPair : Prop :=
  ∀ C : ℕ, ∃ k t n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card →
    Reduction.Proper P → (Shapes.distances P).card ≤ C*P.card →
    ∃ G ⊆ P, ∃ o e : G, e ≠ o ∧ ∀ w : Fin t → Image (array o e),
    ∃ i j, i ≠ j ∧ ∃ a : ℂ, a ≠ 0 ∧
      P.card^2 ≤ k * (proportional o e (w i) (w j) a).card

theorem planar_of_proportional (pack : Core.Packing) (charts : Derivative.RegularCharts)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes)
    (pair : ProportionalPair) : Reduction.PlanarDivergence := by
  intro C
  obtain ⟨k,t,n₀,get⟩ := pair C
  obtain ⟨n₁,sep⟩ := separated_scales pack charts arith many C k t
  refine ⟨n₀+n₁,?_⟩
  intro P hn hp
  by_contra! hd
  obtain ⟨G,sub,o,e,he,h⟩ := get P (by omega) hp hd
  obtain ⟨w,b⟩ := sep P (by omega) hp hd G sub o e he
  obtain ⟨i,j,ne,a,ha,dense⟩ := h w
  exact (not_le_of_gt (b i j ne a ha)) dense

#print axioms separated_scales
#print axioms planar_of_proportional
end Erdos657.Velocity.Flux
