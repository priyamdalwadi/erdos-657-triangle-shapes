import VFlowExtend

/-!
# Bounded images of a scalar force a polynomial of bounded degree
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

open Cardinal Rigidity
open scoped Cardinal

variable {K : Type} [Field K] [CharZero K]

def SmallOrbit (z : K) (m : ℕ) : Prop :=
  ∃ read : (K →ₐ[ℚ] ℂ) → Fin m, ∀ f g, read f = read g → f z = g z

theorem orbit_degree (v : K →ₐ[ℚ] ℂ) {m : ℕ} {z : K} (small : SmallOrbit z m) :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ p.natDegree ≤ m ∧ aeval z p = 0 := by
  let L := IntermediateField.adjoin ℚ ({z} : Set K)
  have count : #L ≤ ℵ₀ := (IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  obtain ⟨read,sep⟩ := small
  obtain ⟨rep,inv⟩ := (complex_extension v L count).hasRightInverse
  let code := read ∘ rep
  have inj : Function.Injective code := by
    intro f g eq
    have val : rep f z = rep g z := sep _ _ eq
    rw [← inv f,← inv g]
    apply AlgHom.ext
    intro a
    change rep f (a : K) = rep g (a : K)
    refine IntermediateField.adjoin_induction ℚ (s := ({z} : Set K))
      (p := fun u _ => rep f u = rep g u) ?_ ?_ ?_ ?_ ?_ a.property
    · rintro _ (rfl : _ = z)
      exact val
    · intro x
      rw [(rep f).commutes,(rep g).commutes]
    · intro u v _ _ hu hv
      rw [map_add,map_add,hu,hv]
    · intro u _ hu
      rw [map_inv₀,map_inv₀,hu]
    · intro u v _ _ hu hv
      rw [map_mul,map_mul,hu,hv]
  have : Finite (L →ₐ[ℚ] ℂ) := Finite.of_injective code inj
  have : Algebra.IsAlgebraic ℚ L := algebraic_of_finite_embeddings (v.domRestrict L)
  let a : L := ⟨z,IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hz : IsIntegral ℚ z := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral.map L.val
  have fin : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hz
  refine ⟨minpoly ℚ z,minpoly.ne_zero hz,?_,minpoly.aeval ℚ z⟩
  rw [← IntermediateField.adjoin.finrank hz, ← AlgHom.card ℚ L ℂ]
  exact (Fintype.card_le_of_injective code inj).trans_eq (Fintype.card_fin _)

#print axioms orbit_degree
end Erdos657.Velocity.Flux
