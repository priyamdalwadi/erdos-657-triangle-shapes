import VFlowExactCriterion

/-!
# Extending the embeddings to test independently scaled projection values
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Core Rigidity Derivative
open scoped Classical Pointwise

variable {P G : Finset Point} {o e : G} {W : Finset G}

open Cardinal
open scoped Cardinal

theorem extend_images (o e : G) (f : Image (array o e)) :
    ∃ g : ℂ →ₐ[ℚ] ℂ, ∀ z : SplitField (array o e),
      g ((SplitField (array o e)).val z) = f z := by
  let Q := array o e
  let S := coordinates (toSplit Complex.I ∘ complexify Q)
  have fin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have : Finite S := fin
  have cnt : #(SplitField Q) ≤ ℵ₀ := (IntermediateField.cardinalMk_adjoin_le ℚ S).trans
    (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  obtain ⟨g,hg⟩ := complex_extension (AlgHom.id ℚ ℂ) (SplitField Q) cnt f
  exact ⟨g,fun z => DFunLike.congr_fun hg z⟩

theorem lift_image_len (he : e ≠ o) (f : Image (array o e))
    {g : ℂ →ₐ[ℚ] ℂ}
    (h : ∀ z : SplitField (array o e),g ((SplitField (array o e)).val z) = f z)
    (x y : G) : g (d x y : ℂ) = g (d e o : ℂ)*lengthSq (frameImage o e f) x y := by
  rw [← scale he x y,Complex.ofReal_mul,map_mul,image_len,← h (edgeLength o e (x,y))]
  simp only [edgeLength,split_dist,mul_comm]

def project {ι : Type} (X : ι → Vec) (a : ι) (s b : ι → ℂ) (x y : ι) :=
  s y * (lengthSq X x y - lengthSq X x a) + b y

theorem project_transfer (he : e ≠ o) (a : G) (s b : G → ℝ) (nz : ∀ y, s y ≠ 0)
    (f : Image (array o e)) : ∃ (g : ℂ →ₐ[ℚ] ℂ) (u v : G → ℂ), (∀ y, u y ≠ 0) ∧
    ∀ x y : G, g ((s y * (d x y - d x a) + b y : ℝ) : ℂ) =
      project (frameImage o e f) a u v x y := by
  obtain ⟨g,hg⟩ := extend_images o e f
  refine ⟨g,fun y => g (s y : ℂ)*g (d e o : ℂ),fun y => g (b y : ℂ),?_,?_⟩
  · intro y
    have ne : d e o ≠ 0 := d_ne (fun eq => he (Subtype.ext eq))
    exact mul_ne_zero ((map_ne_zero_iff g g.injective).mpr (Complex.ofReal_ne_zero.mpr (nz y)))
      ((map_ne_zero_iff g g.injective).mpr (Complex.ofReal_ne_zero.mpr ne))
  intro x y
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,map_add,map_mul,map_sub,
    lift_image_len he f hg x y,lift_image_len he f hg x a]
  unfold project
  ring

theorem project_predict {ι : Type} (X Y : ι → Vec) (a : ι)
    (r s u v : ι → ℂ) (nz : ∀ y, u y ≠ 0) :
    ∃ A B D U, ∀ x y, project X a r s x y = project Y a u v x y →
      Predict X Y A B D U x y := by
  refine ⟨fun y => (r y*((X a).2-(X y).2))/u y,
    fun y => (r y*((X a).1-(X y).1))/u y,
    fun y => (r y*((X y).1*(X y).2-(X a).1*(X a).2) + s y - v y)/u y,
    fun x => lengthSq Y x a,?_⟩
  intro x y eq
  simp only [Predict,lengthSq,distSq]
  simp only [project,lengthSq,distSq] at eq
  have := nz y
  field_simp
  linear_combination -eq

#print axioms project_transfer
#print axioms project_predict
end Erdos657.Velocity.Flux
