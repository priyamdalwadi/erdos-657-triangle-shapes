import VFlowExactPins

/-!
# Predicting one array's squared distances from the other array

The two coefficients and intercept may be chosen independently at each
pin. There is also one arbitrary additive correction per target.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Core Rigidity Derivative
open scoped Classical Pointwise

variable {P G : Finset Point} {o e : G} {W : Finset G}

def Predict {ι : Type} (X Y : ι → Vec) (A B D U : ι → ℂ) (x y : ι) : Prop :=
  lengthSq Y x y = A y*(X x).1 + B y*(X x).2 + D y + U x

theorem affine_prediction {X Y : G → Vec} {A B D U : G → ℂ} {i j k : G}
    (det : orient (Y i) (Y j) (Y k) ≠ 0)
    (h : ∀ x ∈ W, Predict X Y A B D U x i ∧ Predict X Y A B D U x j ∧ Predict X Y A B D U x k) :
    ∃ a b t, AffineOn W X Y a b t := by
  let u (y : G) := (Y y).1 - (Y i).1
  let v (y : G) := (Y y).2 - (Y i).2
  let E (y : G) := D y - (Y y).1*(Y y).2
  let d := u j*v k - v j*u k
  have nz : d ≠ 0 := det
  let l (F : G → ℂ) := (u j*(F i-F k) - u k*(F i-F j))/d
  let r (F : G → ℂ) := (v k*(F i-F j) - v j*(F i-F k))/d
  have eq (x y : G) (hi : Predict X Y A B D U x i) (hy : Predict X Y A B D U x y) :
      v y*(Y x).1 + u y*(Y x).2 =
      (A i - A y)*(X x).1 + (B i - B y)*(X x).2 + (E i - E y) := by
    simp only [Predict,lengthSq,distSq] at hi hy
    unfold u v E
    linear_combination hi - hy
  refine ⟨(l A,r B),(l B,r A),(l E,r E),?_⟩
  intro x hx
  obtain ⟨hi,hj,hk⟩ := h x hx
  have a := eq x j hi hj
  have b := eq x k hi hk
  apply Prod.ext
  · change (Y x).1 = l A*(X x).1+l B*(X x).2+l E
    unfold l
    field_simp
    unfold d
    linear_combination u j*b - u k*a
  · change (Y x).2 = r B*(X x).2+r A*(X x).1+r E
    unfold r
    field_simp
    unfold d
    linear_combination v k*a - v j*b

#print axioms affine_prediction
end Erdos657.Velocity.Flux
