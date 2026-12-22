import VFlowRefine
import VFlowDegree

/-!
# Descent to the field of the sampled values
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

private theorem descent {F K : Type} [Field F] [Field K] [CharZero F]
    [Algebra F K] [Algebra F ℂ] [FiniteDimensional F K]
    (z : K) (h : ∀ f g : K →ₐ[F] ℂ, f z = g z) : z ∈ Set.range (algebraMap F K) := by
  let L := IntermediateField.adjoin F ({z} : Set K)
  have sub : Module.finrank F L ≤ 1 := by
    rw [← AlgHom.card F L ℂ]
    apply Fintype.card_le_one_iff.mpr
    intro a b
    have surj : Function.Surjective (fun f : K →ₐ[F] ℂ => f.domRestrict L) :=
      IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    obtain ⟨f,rfl⟩ := surj a
    obtain ⟨g,rfl⟩ := surj b
    apply AlgHom.ext
    intro x
    change f (x : K) = g (x : K)
    refine IntermediateField.adjoin_induction F (s := ({z} : Set K))
      (p := fun u _ => f u = g u) ?_ ?_ ?_ ?_ ?_ x.property
    · rintro _ (rfl : _ = z)
      exact h f g
    · intro x
      rw [f.commutes,g.commutes]
    · intro u v _ _ hu hv
      rw [map_add,map_add,hu,hv]
    · intro u _ hu
      rw [map_inv₀,map_inv₀,hu]
    · intro u v _ _ hu hv
      rw [map_mul,map_mul,hu,hv]
  have eq : L = ⊥ := IntermediateField.finrank_eq_one_iff.mp
    (le_antisymm sub (Nat.one_le_of_lt Module.finrank_pos))
  exact IntermediateField.mem_bot.mp (IntermediateField.adjoin_simple_eq_bot_iff.mp eq)

theorem fixed_lengths_mem {Q : ι → Point} (T : Finset (SplitField Q))
    (fin : FiniteDimensional (IntermediateField.adjoin ℚ (T : Set (SplitField Q))) (SplitField Q))
    (h : ∀ f, Fixed Q T f → LengthFixed Q f) :
    ∀ i j, distSq (split Q i) (split Q j) ∈ IntermediateField.adjoin ℚ (T : Set (SplitField Q)) := by
  let K := SplitField Q
  let F := IntermediateField.adjoin ℚ (T : Set K)
  let emb : F →ₐ[ℚ] ℂ := K.val.comp F.val
  let : Algebra F ℂ := emb.toRingHom.toAlgebra
  let : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq (fun x => (emb.commutes x).symm)
  have rule (f : K →ₐ[F] ℂ) : LengthFixed Q (f.restrictScalars ℚ) := by
    apply h
    intro z hz
    let u : F := ⟨z,IntermediateField.subset_adjoin ℚ _ hz⟩
    exact f.commutes u
  intro i j
  obtain ⟨x,hx⟩ := descent (F := F) (distSq (split Q i) (split Q j))
    (fun f g => ((rule f) i j).trans ((rule g) i j).symm)
  rw [← hx]
  exact x.property

#print axioms fixed_lengths_mem
end Erdos657.Velocity.Flux
