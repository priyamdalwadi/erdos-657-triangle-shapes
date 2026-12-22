import DriveStable
import Mathlib.RingTheory.Unramified.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A finite-extension test via derivations on the coordinate field
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


theorem finite_of_vanishing {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.EssFiniteType K L] (h : ∀ D : Derivation K L L, D = 0) :
    FiniteDimensional K L := by
  have no (x : KaehlerDifferential K L) : x = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff L x).mp
    intro φ
    let e := KaehlerDifferential.linearMapEquivDerivation K L (M := L)
    have z : φ = 0 := e.injective ((h _).trans (map_zero e).symm)
    rw [z]
    rfl
  let : Algebra.FormallyUnramified K L := ⟨⟨fun x y => (no x).trans (no y).symm⟩⟩
  exact Algebra.FormallyUnramified.finite_of_free K L

theorem finite_of_generator_test (K : Subfield ℂ) (S : Finset ℂ)
    (h : ∀ D : Derivation K (IntermediateField.adjoin K (S : Set ℂ))
      (IntermediateField.adjoin K (S : Set ℂ)),
      ∀ z : IntermediateField.adjoin K (S : Set ℂ), (z : ℂ) ∈ S → D z = 0) :
    FiniteDimensional K (IntermediateField.adjoin K (S : Set ℂ)) := by
  let F := IntermediateField.adjoin K (S : Set ℂ)
  let : Algebra.EssFiniteType K F := IntermediateField.essFiniteType_iff.mpr ⟨S,rfl⟩
  apply finite_of_vanishing
  intro D
  ext z : 1
  change D z = 0
  refine IntermediateField.adjoin_induction K (s := (S : Set ℂ))
    (p := fun x hx => D ⟨x,hx⟩ = 0) (fun x hx => h _ _ hx) ?_ ?_ ?_ ?_ z.property
  · exact fun x => D.map_algebraMap x
  · intro x y hx hy h₁ h₂
    change D ((⟨x,hx⟩ : F) + ⟨y,hy⟩) = 0
    rw [map_add,h₁,h₂,zero_add]
  · intro x hx h₁
    let a : F := ⟨x,hx⟩
    change D a⁻¹ = 0
    by_cases ha : a = 0
    · rw [ha,inv_zero,map_zero]
    have e := D.leibniz a a⁻¹
    have e₁ : D 1 = 0 := by simp
    change D a = 0 at h₁
    rw [mul_inv_cancel₀ ha,e₁,h₁,smul_zero,add_zero,smul_eq_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left ha
  · intro x y hx hy h₁ h₂
    change D ((⟨x,hx⟩ : F) * ⟨y,hy⟩) = 0
    rw [D.leibniz,h₁,h₂,smul_zero,smul_zero,zero_add]

#print axioms finite_of_generator_test
end Erdos657.Velocity.Flux
