import VFlowExactShadow

/-!
# Individual degrees after arbitrary row and column offsets

The offsets can be unrelated at the two ends of each ordered pair.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Core Rigidity Derivative
open scoped Classical Pointwise

variable {P G : Finset Point} {o e : G} {W : Finset G}

open PinTest

def adjustedValues (P : Finset Point) (s : ℝ) (u v : P → ℝ) (m : ℕ) :=
  count P.attach P.attach (fun x y => SmallValue (s * d x y + u x + v y) m)

theorem offset_predict {ι : Type} (X Y : ι → Vec) (r s : ℂ)
    (u v p q : ι → ℂ) (nz : s ≠ 0) :
    ∃ A B D U, ∀ x y, r * lengthSq X x y + u x + v y = s * lengthSq Y x y + p x + q y →
      Predict X Y A B D U x y := by
  refine ⟨fun y => -(r * (X y).2)/s,fun y => -(r * (X y).1)/s,
    fun y => (r*(X y).1*(X y).2 + v y - q y)/s,
    fun x => (r*(X x).1*(X x).2 + u x - p x)/s,?_⟩
  intro x y eq
  simp only [Predict,lengthSq,distSq]
  simp only [lengthSq,distSq] at eq
  field_simp
  linear_combination -eq

theorem offset_transfer (he : e ≠ o) (s : ℝ) (u v : G → ℝ) (nz : s ≠ 0)
    (f : Image (array o e)) : ∃ (g : ℂ →ₐ[ℚ] ℂ) (c : ℂ) (p q : G → ℂ), c ≠ 0 ∧
    ∀ x y : G, g ((s * d x y + u x + v y : ℝ) : ℂ) =
      c * lengthSq (frameImage o e f) x y + p x + q y := by
  obtain ⟨g,hg⟩ := extend_images o e f
  refine ⟨g,g (s : ℂ)*g (d e o : ℂ),fun x => g (u x : ℂ),fun y => g (v y : ℂ),?_,?_⟩
  · have ne : d e o ≠ 0 := d_ne (fun eq => he (Subtype.ext eq))
    exact mul_ne_zero ((map_ne_zero_iff g g.injective).mpr (Complex.ofReal_ne_zero.mpr nz))
      ((map_ne_zero_iff g g.injective).mpr (Complex.ofReal_ne_zero.mpr ne))
  intro x y
  rw [Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_mul,map_add,map_add,map_mul,
    lift_image_len he f hg x y,mul_assoc]

theorem offset_pair {a b : P} (he : b ≠ a) {k m : ℕ} (s : ℝ) (u v : P → ℝ) (nz : s ≠ 0)
    (dense : P.card^2 ≤ k*adjustedValues P s u v m)
    (w : Fin (m+1) → Image (array a b)) :
    ∃ i j, i ≠ j ∧ ∃ A B D U : P → ℂ, P.card^2 ≤ k*(m+1)^2 * count P.attach P.attach
      (Predict (frameImage a b (w i)) (frameImage a b (w j)) A B D U) := by
  choose g c p q nonzero transfer using fun i => offset_transfer he s u v nz (w i)
  let z (x y : P) := s * d x y + u x + v y
  have pos : 0 < P.card := card_pos.mpr ⟨a,a.property⟩
  obtain ⟨i,j,neq,bound⟩ := collisions P.attach z g
    (Nat.pos_of_mul_pos_left ((pow_pos pos 2).trans_le dense))
  let F := fun i => frameImage a b (w i)
  obtain ⟨A,B,D,U,predict⟩ := offset_predict (F i) (F j) (c i) (c j)
    (p i) (q i) (p j) (q j) (nonzero j)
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

theorem sparse_offsets (pack : Core.Packing) (charts : RegularCharts)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes) (C k m : ℕ) :
    ∃ n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C*P.card →
    ∀ s : ℝ, s ≠ 0 → ∀ u v : P → ℝ, k * adjustedValues P s u v m < P.card^2 := by
  obtain ⟨N,avoid⟩ := separated_predictions pack charts arith many C (k*(m+1)^2) (m+1)
  refine ⟨N+2,?_⟩
  intro P hn hp hd s nz u v
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < P.card by omega)
  let a : P := ⟨y,hy⟩
  let b : P := ⟨x,hx⟩
  have he : b ≠ a := fun eq => ne (congrArg Subtype.val eq)
  obtain ⟨w,sep⟩ := avoid P (by omega) hp hd P Subset.rfl a b he
  by_contra! dense
  obtain ⟨i,j,neq,A,B,D,U,big⟩ := offset_pair he s u v nz dense w
  exact (not_le_of_gt (sep _ _ neq A B D U)) big

#print axioms sparse_offsets
end Erdos657.Velocity.Flux
