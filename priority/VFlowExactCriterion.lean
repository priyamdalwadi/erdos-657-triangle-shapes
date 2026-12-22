import VFlowExactRecover

/-!
# A criterion using independently fitted models at the pins
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Core Rigidity Derivative
open scoped Classical Pointwise

variable {P G : Finset Point} {o e : G} {W : Finset G}

open PinTest

def PredictablePair : Prop :=
  ∀ C : ℕ, ∃ k t n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card →
    Reduction.Proper P → (Shapes.distances P).card ≤ C*P.card →
    ∃ G ⊆ P, ∃ o e : G, e ≠ o ∧ ∀ w : Fin t → Image (array o e),
    ∃ i j, i ≠ j ∧ ∃ A B D U : G → ℂ,
      P.card^2 ≤ k * count G.attach G.attach
        (Predict (frameImage o e (w i)) (frameImage o e (w j)) A B D U)

theorem proportional_of_predictable (h : PredictablePair) : ProportionalPair := by
  intro C
  obtain ⟨k,t,n₀,get⟩ := h C
  obtain ⟨M,N,row⟩ := prediction_recovery C k
  refine ⟨M,t,n₀+N,?_⟩
  intro P hn hp hd
  obtain ⟨G,sub,o,e,he,test⟩ := get P (by omega) hp hd
  refine ⟨G,sub,o,e,he,?_⟩
  intro w
  obtain ⟨i,j,ne,A,B,D,U,b⟩ := test w
  exact ⟨j,i,ne.symm,row P (by omega) hp hd G sub o e he _ _ A B D U b⟩

theorem separated_predictions (pack : Core.Packing) (charts : RegularCharts)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes) (C k t : ℕ) :
    ∃ n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
      (Shapes.distances P).card ≤ C*P.card → ∀ G ⊆ P, ∀ o e : G, e ≠ o →
      ∃ w : Fin t → Image (array o e), ∀ i j, i ≠ j → ∀ A B D U : G → ℂ,
      k * count G.attach G.attach
        (Predict (frameImage o e (w i)) (frameImage o e (w j)) A B D U) < P.card^2 := by
  obtain ⟨M,N,row⟩ := prediction_recovery C k
  obtain ⟨N',sep⟩ := separated_scales pack charts arith many C M t
  refine ⟨N+N',?_⟩
  intro P hn hp hd G sub o e he
  obtain ⟨w,separate⟩ := sep P (by omega) hp hd G sub o e he
  refine ⟨w,?_⟩
  intro i j ne A B D U
  by_contra! dense
  obtain ⟨c,nz,b⟩ := row P (by omega) hp hd G sub o e he _ _ A B D U dense
  exact (not_le_of_gt (separate j i ne.symm c nz)) b

theorem planar_of_predictable (pack : Core.Packing) (charts : RegularCharts)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes)
    (h : PredictablePair) : Reduction.PlanarDivergence :=
  planar_of_proportional pack charts arith many (proportional_of_predictable h)

#print axioms separated_predictions
#print axioms planar_of_predictable
end Erdos657.Velocity.Flux
