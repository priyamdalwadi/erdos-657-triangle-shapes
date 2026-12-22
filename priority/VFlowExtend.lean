import VFlowPivot
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Real.Cardinality

/-!
# Extending complex embeddings of individual observables

The ambient field need not be algebraic. Only the field from which
we extend the map is required to be countable.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

open Cardinal
open scoped Cardinal

theorem complex_extension {K : Type} [Field K] [Algebra ℚ K] (v : K →ₐ[ℚ] ℂ)
    (L : IntermediateField ℚ K) (count : #L ≤ ℵ₀) :
    Function.Surjective (fun f : K →ₐ[ℚ] ℂ => f.domRestrict L) := by
  intro g
  letI : Algebra L ℂ := g.toRingHom.toAlgebra
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' L K
  obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' L ℂ
  have unc : ℵ₀ < #ℂ := lt_of_lt_of_le (aleph0_lt_mk (α := ℝ))
    (mk_le_of_injective Complex.ofReal_injective)
  have bound : #ι ≤ #κ := (mk_le_of_injective hx.1.injective).trans
    ((mk_le_of_injective v.injective).trans_eq
      (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' y hy count unc))
  obtain ⟨e⟩ : Nonempty (ι ↪ κ) := bound
  let A := IntermediateField.adjoin L (Set.range x)
  have : Algebra.IsAlgebraic A K := hx.isAlgebraic_field
  let f : A →ₐ[L] ℂ :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial ι L))
      (algebraicIndependent_iff_injective_aeval.mp (hy.1.comp e e.injective))).comp hx.1.reprField
  obtain ⟨p,_⟩ := (IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := K)) f
  refine ⟨p.toRingHom.toRatAlgHom,AlgHom.ext (fun z => ?_)⟩
  exact p.commutes z

#print axioms complex_extension
end Erdos657.Velocity.Flux
