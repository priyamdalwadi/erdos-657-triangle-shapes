import VFlowFinish

/-!
# A scalar alternative to velocity rigidity

A bound on the number of images of each individual framed squared
distance suffices. The code used for a given distance may vary with it.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {Y Z W : ι → Vec} {S : Finset Λ} {A C α : ℝ}

open Core

def FewValues (Q : ι → Point) (b : ℕ) : Prop :=
  ∀ i j, ∃ read : Image Q → Fin b, ∀ f g, read f = read g →
    f (distSq (split Q i) (split Q j)) = g (distSq (split Q i) (split Q j))

theorem degree_of_few [Finite ι] {Q : ι → Point} {T : Finset (SplitField Q)}
    {M b : ℕ} (hb : 0 < b) {code : Image Q → Fin M} (bound : T.card ≤ M)
    (samples : TrueSamples Q T) (inj : Coded Q T code) (few : FewValues Q b) :
    FiniteDimensional ℚ (SplitField Q) ∧ Module.finrank ℚ (SplitField Q) ≤ M*b^M := by
  have pick (z : T) : ∃ read : Image Q → Fin b, ∀ f g, read f = read g → f z.val = g z.val := by
    obtain ⟨i,j,e⟩ := samples _ z.property
    rw [← e]
    exact few i j
  choose read test using pick
  let encode : Image Q → Fin M × (T → Fin b) := fun f => (code f,fun z => read z f)
  have sep : Function.Injective encode := by
    intro f g eq
    refine inj f g (congrArg Prod.fst eq) ?_
    intro z hz
    exact test ⟨z,hz⟩ f g (congrArg (fun t => t.2 ⟨z,hz⟩) eq)
  have fin : (coordinates (split Q)).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨h,d⟩ := degree_of_embedding_code fin (split_generates Q) (SplitField Q).val encode sep
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at d
  exact ⟨h,d.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hb bound))⟩

def ScalarImages : Prop :=
  ∀ C : ℕ, ∃ b n₀ : ℕ, 0 < b ∧ ∀ P : Finset Point, n₀ ≤ P.card →
    Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G →
    ∃ o e : G, e ≠ o ∧ FewValues (Core.array o e) b

theorem core_of_scalar (pack : Core.Packing) (charts : RegularCharts)
    (scalar : ScalarImages) : Reduction.CoreReduction := by
  intro C
  obtain ⟨M,n₁,get⟩ := coded_charts pack charts C
  obtain ⟨b,n₂,hb,values⟩ := scalar C
  refine ⟨2*(M*b^M),n₁+n₂+16,?_⟩
  intro P hn hp hd
  obtain ⟨G,sub,big,rich⟩ := Core.select (by omega) hp hd
  obtain ⟨o,e,he,few⟩ := values P (by omega) hp hd G sub big rich
  obtain ⟨T,bound,samples,code,inj⟩ := get P (by omega) hp hd G sub big rich o e he
  obtain ⟨fin,deg⟩ := degree_of_few hb bound samples inj few
  obtain ⟨S,hproper,hcard,hq⟩ := transfer sub hp he
  exact ⟨_,real_degree fin deg,S,hproper,by omega,hq⟩

#print axioms core_of_scalar
end Erdos657.Velocity.Flux
