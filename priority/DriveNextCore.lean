import DriveNextRank
import Erdos657.Lines

/-!
# A core with bounded transcendence degree, without velocity rigidity

This conclusion is weaker than bounded degree over the rationals.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

open Algebra Core

set_option maxHeartbeats 900000 in
theorem real_trdeg (Q : ι → Point) :
    trdeg ℚ (realField Q) ≤ trdeg ℚ (SplitField Q) := by
  let K := SplitField Q
  let F := IntermediateField.adjoin K ({Complex.I} : Set ℂ)
  have int : IsIntegral K Complex.I := by
    exact ⟨Polynomial.X^2 + Polynomial.C (1 : K),Polynomial.monic_X_pow_add_C _ (by decide),by simp [Complex.I_sq]⟩
  have fin : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional int
  have hle : coordField ℚ (complexify Q) ≤ F.restrictScalars ℚ := by
    apply (cartesian_le_split ℚ Complex.I_sq (complexify Q)).trans
    refine sup_le ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
    · exact fun x hx => F.algebraMap_mem (⟨x,hx⟩ : K)
    · rintro x (rfl : x = Complex.I)
      exact IntermediateField.mem_adjoin_simple_self K Complex.I
  let g : realField Q →+* F :=
    (Complex.ofRealHom.comp (realField Q).subtype).codRestrict F fun x => hle x.property
  refine (trdeg_le_of_injective g.toRatAlgHom g.injective).trans ?_
  rw [← trdeg_add_eq ℚ K,trdeg_eq_zero (R := K) (A := F),add_zero]

theorem bounded_trdeg_core (charts : RegularCharts) (C : ℕ) :
    ∃ k n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
      (Shapes.distances P).card ≤ C * P.card →
      ∃ K : Subfield ℝ, trdeg ℚ K ≤ k ∧ ∃ S : Finset (K × K),
        Reduction.Proper S ∧ 7 * P.card ≤ 8 * S.card ∧
        (Shapes.distances S).card ≤ (Shapes.distances P).card := by
  obtain ⟨A,n₁,R,α,κ,_,hk,hs⟩ := charts C
  obtain ⟨k,get⟩ := chart_trdeg C R α κ hk
  obtain ⟨n₂,hl⟩ := noncollinearity C
  refine ⟨k,n₁+n₂+16,?_⟩
  intro P hn hp hD
  obtain ⟨G,hG,hlarge,hrows⟩ := Core.select (by omega) hp hD
  obtain ⟨o,ho,e,he,hne⟩ := one_lt_card.mp (show 1 < G.card by omega)
  let x : G := ⟨o,ho⟩
  let y : G := ⟨e,he⟩
  have hy : y ≠ x := fun h => hne (congrArg Subtype.val h.symm)
  obtain ⟨U,j,s,t,hU,hscale,hnorm,hreg⟩ := hs P (by omega) hp hD G hG hlarge hrows x y hy
  let Q := Core.array x y
  let f := (SplitField Q).val
  have hsize : 8 * (U (j f))ᶜ.card < G.card := by
    simpa only [Fintype.card_coe] using (hU (j f)).1
  have ha := anchored hG hp hy hrows hsize (hU (j f)).2 (hl P (by omega) hp hD G hG hlarge x y hy)
  have bound := get P hp hD G hG hlarge x y hy _ hsize ha f _ _ (hscale f) (hnorm f) (hreg f)
  obtain ⟨S,hproper,hcard,hq⟩ := transfer hG hp hy
  exact ⟨realField Q,(real_trdeg Q).trans bound,S,hproper,by omega,hq⟩

#print axioms real_trdeg
#print axioms bounded_trdeg_core
end Erdos657.Velocity.Flux
