import DriveNextVelocity
import DriveFinish

/-!
# The rich-class test on rows controlled by finitely many distances

Both restrictions on the fields are consequences of regularity. No
uniform degree bound on the finite extensions is assumed.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb Algebra Core
open scoped Classical ComplexConjugate

def SampledDecay : Prop :=
  ∀ C k : ℕ, ∀ R α κ : ℝ, 0 < α → 0 < κ → ∀ θ : ℝ, 0 < θ → ∃ n₀ : ℕ, ∃ K : ℕ,
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → 2 * Uᶜ.card < Selection.cutoff C P.card →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec),
    let X := Core.row Q f s t
    Core.Normalized U R X → Regular U Q X α κ →
    trdeg ℚ (Core.SplitField Q) ≤ k → trdeg ℚ (Core.realField Q) ≤ k →
    ∀ B : Finset ℂ, B.card ≤ k →
    (∀ z ∈ B, ∃ i ∈ U, ∃ j ∈ U, f (distSq (Core.split Q i) (Core.split Q j)) = z) →
    (∀ K : Subfield ℂ, (∀ z ∈ B, z ∈ K) →
      ∃ F : IntermediateField K ℂ, FiniteDimensional K F ∧ ∀ z, f z ∈ F) →
    let d := fun x y : G => Core.d x y
    Decay U (largeLabels U (insert 0 (Shapes.distances P)) d θ) d X (κ/2) K


theorem rich_of_sampled (test : SampledDecay) : RichDecay := by
  intro C R α κ ha hk θ ht
  obtain ⟨k,m,fields⟩ := velocity_fields C R α κ hk
  obtain ⟨n,K,rule⟩ := test C k R α κ ha hk θ ht
  refine ⟨n+m,K,?_⟩
  intro P hn hp hd G sub big rich o e he U size cut Q f s t X hx reg
  obtain ⟨a,b,B,small,hit,fin⟩ := fields P (by omega) hp hd G sub big rich o e he U size cut
    f s t hx reg
  exact rule P (by omega) hp hd G sub big rich o e he U size cut f s t hx reg a b B small hit fin

theorem velocity_of_sampled (test : SampledDecay) : VelocityRigidity :=
  velocity_of_rich (rich_of_sampled test)

#print axioms velocity_of_sampled
end Erdos657.Velocity.Flux
