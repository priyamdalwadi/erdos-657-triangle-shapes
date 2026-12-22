import DriveNextRecover

/-!
# Finite extension for an entire framed image from one retained chart
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


theorem normalize_mem (T : Subfield ℂ) {Q : ι → Core.Point} {f : Core.Image Q}
    {o e : ι} (ho : Q o = (0,0)) (he : Q e = (1,0))
    {s t : Vec} (hs : s.1 * s.2 ≠ 0) (ha : Anchored (Core.split Q) U)
    (h : ∀ i ∈ U, (Core.row Q f s t i).1 ∈ T ∧ (Core.row Q f s t i).2 ∈ T) :
    ∀ z, f z ∈ T := by
  have all := anchored_mem T hs ha h
  have zero := all o
  have one := all e
  simp only [Core.row,Function.comp_apply,Rigidity.normalize,Core.split_zero ho,Core.split_one he,
    map_zero,map_one,mul_zero,mul_one,zero_add] at zero one
  have s₁ : s.1 ∈ T := by simpa using T.sub_mem one.1 zero.1
  have s₂ : s.2 ∈ T := by simpa using T.sub_mem one.2 zero.2
  apply split_mem
  intro i
  obtain ⟨h₁,h₂⟩ := all i
  simp only [Core.row,Function.comp_apply,Rigidity.normalize] at h₁ h₂
  constructor
  · simpa only [add_sub_cancel_right,inv_mul_cancel_left₀ (left_ne_zero_of_mul hs)]
      using T.mul_mem (T.inv_mem s₁) (T.sub_mem h₁ zero.1)
  · simpa only [add_sub_cancel_right,inv_mul_cancel_left₀ (right_ne_zero_of_mul hs)]
      using T.mul_mem (T.inv_mem s₂) (T.sub_mem h₂ zero.2)

theorem finite_frame {Q : ι → Core.Point} {f : Core.Image Q}
    {o e : ι} (ho : Q o = (0,0)) (he : Q e = (1,0))
    {s t : Vec} (hs : s.1 * s.2 ≠ 0) (ha : Anchored (Core.split Q) U)
    {K : Subfield ℂ} {q : ℂ} (hq : q ≠ 0)
    (h : FiniteChart U (Core.row Q f s t) K q) :
    ∃ F : IntermediateField K ℂ, FiniteDimensional K F ∧ ∀ z, f z ∈ F := by
  obtain ⟨a,b,ab,F,fin,mem,_⟩ := h
  refine ⟨F,fin,?_⟩
  let r := (a*s.1,b*s.2)
  let w := (a*t.1,b*t.2)
  have hr : r.1 * r.2 ≠ 0 := by
    rw [show r.1 * r.2 = q * (s.1 * s.2) by rw [← ab]; unfold r; ring]
    exact mul_ne_zero hq hs
  apply normalize_mem F.toSubfield ho he hr ha (t := w)
  intro i hi
  simpa only [Core.row,Function.comp_apply,Rigidity.normalize,r,w,mul_add,← mul_assoc]
    using! mem i hi

#print axioms finite_frame
end Erdos657.Velocity.Flux
