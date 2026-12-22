import Replayed
import Erdos657.Reduction

/-!
# A uniform bound for square values of sextics

Project 08 supplies a uniform count on affine plane models over number fields.
Its rational-distance application specializes to ℚ. Here we keep the coefficient
field arbitrary and take a finite maximum over its possible degrees.
-/

namespace Erdos657.Arithmetic

open Polynomial Corollaries.Curves Corollaries.RationalDistanceSets
open _root_.Arithmetic.CurveBounds

private theorem irreducible_equation {F : Type} [Field F] {f : F[X]}
    (hsq : Squarefree f) (hd : f.natDegree = 6) :
    Irreducible (X ^ 2 - C f : F[X][X]) := by
  have hm := monic_X_pow_sub_C f (two_ne_zero : (2 : ℕ) ≠ 0)
  have h₂ : (X ^ 2 - C f : F[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three h₂.ge (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun g hg => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hg
  have hu : IsUnit g := hsq g ((sq g).symm.trans hg).dvd
  rw [← hg, natDegree_pow, natDegree_eq_zero_of_isUnit hu] at hd
  omega

private theorem degree_equation {F : Type} [Field F] {f : F[X]}
    (hd : f.natDegree = 6) : DegreeLe (X ^ 2 - C f : F[X][X]) 6 := by
  refine ⟨by rw [natDegree_X_pow_sub_C]; norm_num, fun i => ?_⟩
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

private theorem uniform_of_models (G : ℕ → ℕ) (count : NumberFieldGenusCondition G)
    (models : IsOpenImmersionIsIntegralCondition) (genus : CharZeroSquarefreeCondition_5) :
    Reduction.SquareUniformity := by
  intro b
  refine ⟨(Finset.range (b + 1)).sup (fun d => G (6 + d)), ?_⟩
  intro F hF f hsq hd T hT
  let : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hF.1 }
  obtain ⟨K, _, _, t, y, hm⟩ := models F (X ^ 2 - C f) (irreducible_equation hsq hd)
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  obtain ⟨hc, hg⟩ := genus F K f t y hsq hd hm
  have bound := count 6 F K (X ^ 2 - C f) t y hc hg hm (degree_equation hd)
    (monic_X_pow_sub_C f two_ne_zero).isPrimitive
  have roots : {p : F × F | (X ^ 2 - C f : F[X][X]).evalEval p.1 p.2 = 0} =
      {p : F × F | p.2 ^ 2 = f.eval p.1} := by
    ext p
    simp [evalEval_C, sub_eq_zero]
  rw [roots] at bound
  have inj := ENat.card_le_card_of_injective (Heron.liftAbscissas f T hT).injective
  have hcard : T.card ≤ G (6 + Module.finrank ℚ F) := by
    simpa using inj.trans bound
  exact hcard.trans (Finset.le_sup (f := fun d => G (6 + d))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hF.2)))

-- The second field is the affine-model estimate. The kernel export contains
-- the recursor even when the source projection `finsuppEqAdd` is absent.
private theorem affine_count {G : ℕ → ℕ} (h : DegreeIntegralIntegralData G) :
    NumberFieldGenusCondition G :=
  @DegreeIntegralIntegralData.rec G (fun _ => NumberFieldGenusCondition G)
    (fun _ affine _ _ _ _ => affine) h

/-- Every real subfield of degree at most b has the same square-value bound,
including square values equal to zero. -/
theorem square_uniformity : Reduction.SquareUniformity :=
  uniform_of_models degreeBound (affine_count elimInProof_3) algebraMapRatFunc_3
    (hspanHconst TranscendentalAlgebraAdjoinAdjoinTheory.corollariesCurves
      corollariesInProof_320 transcendentalFinrank keyValuationSubring)

end Erdos657.Arithmetic
