import VFlowExactCollide

/-!
# A sufficient condition on independently normalized real projections

At one pivot a, subtracting distances to a and to y gives an affine
linear function of x with direction y-a. Every direction has its own
scale and translation. Only a positive density of the readings is used.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Core Rigidity Derivative
open scoped Classical Pointwise

variable {P G : Finset Point} {o e : G} {W : Finset G}

open PinTest

def readings (P : Finset Point) (a : P) (s b : P → ℝ) (m : ℕ) :=
  count P.attach P.attach (fun x y => SmallValue (s y * (d x y - d x a) + b y) m)

def ProjectionRich : Prop :=
  ∀ C : ℕ, ∃ k m n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C*P.card →
    ∃ a : P, ∃ s b : P → ℝ, (∀ y, s y ≠ 0) ∧ P.card^2 ≤ k * readings P a s b m

theorem predictable_of_projections (h : ProjectionRich) : PredictablePair := by
  intro C
  obtain ⟨k,m,n₀,get⟩ := h C
  refine ⟨k*(m+1)^2,m+1,n₀+2,?_⟩
  intro P hn hp hd
  obtain ⟨a,s,b,nz,dense⟩ := get P (by omega) hp hd
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < P.card by omega)
  let o : P := ⟨y,hy⟩
  let e : P := ⟨x,hx⟩
  have he : e ≠ o := fun eq => ne (congrArg Subtype.val eq)
  refine ⟨P,Subset.rfl,o,e,he,?_⟩
  intro w
  choose g u v nonzero transfer using fun i => project_transfer he a s b nz (w i)
  let z (x y : P) := s y * (d x y - d x a) + b y
  have pos : 0 < P.card := by omega
  obtain ⟨i,j,neq,bound⟩ := collisions P.attach z g
    (Nat.pos_of_mul_pos_left ((pow_pos pos 2).trans_le dense))
  let F := fun i => frameImage o e (w i)
  obtain ⟨A,B,D,U,predict⟩ := project_predict (F i) (F j) a (u i) (v i) (u j) (v j) (nonzero j)
  refine ⟨i,j,neq,A,B,D,U,?_⟩
  rw [mul_assoc]
  apply dense.trans
  apply Nat.mul_le_mul_left
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro x _
  apply card_le_card
  intro y h
  obtain ⟨hy,eq⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hy,predict x y ?_⟩
  rw [← transfer i x y,← transfer j x y]
  exact eq

theorem planar_of_projections (pack : Core.Packing) (charts : RegularCharts)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes)
    (h : ProjectionRich) : Reduction.PlanarDivergence :=
  planar_of_predictable pack charts arith many (predictable_of_projections h)

#print axioms predictable_of_projections
#print axioms planar_of_projections
end Erdos657.Velocity.Flux
