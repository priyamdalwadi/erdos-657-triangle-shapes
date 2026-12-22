import DriveNextChart

/-!
# A transcendence-degree bound independent of the chart size
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

open Algebra

theorem generated_trdeg (B : Finset ℂ) :
    trdeg ℚ (IntermediateField.adjoin ℚ (B : Set ℂ)) ≤ B.card := by
  let K := IntermediateField.adjoin ℚ (B : Set ℂ)
  let j : B → K := fun z => ⟨z.val,IntermediateField.subset_adjoin ℚ _ z.property⟩
  let S := Algebra.adjoin ℚ (Set.range j)
  have alg : Algebra.IsAlgebraic S K := by
    constructor
    intro z
    refine IntermediateField.adjoin_induction ℚ (s := (B : Set ℂ))
      (p := fun x h => IsAlgebraic S (⟨x,h⟩ : K)) ?_ ?_ ?_ ?_ ?_ z.property
    · intro x hx
      have mem : j ⟨x,hx⟩ ∈ S := Algebra.subset_adjoin (Set.mem_range_self _)
      exact isAlgebraic_algebraMap (⟨_,mem⟩ : S)
    · intro x
      exact isAlgebraic_algebraMap (⟨_,S.algebraMap_mem x⟩ : S)
    · exact fun _ _ _ _ hx hy => hx.add hy
    · exact fun _ _ hx => hx.inv
    · exact fun _ _ _ _ hx hy => hx.mul hy
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (Set.range j)).trans ?_
  exact (Cardinal.mk_range_le (f := j)).trans_eq (by rw [Cardinal.mk_fintype,Fintype.card_coe])

theorem trdeg_bound {Q : ι → Core.Point} {f : Core.Image Q} {B : Finset ℂ}
    (h : ∀ K : Subfield ℂ, (∀ z ∈ B, z ∈ K) →
      ∃ F : IntermediateField K ℂ, FiniteDimensional K F ∧ ∀ z, f z ∈ F) :
    trdeg ℚ (Core.SplitField Q) ≤ B.card := by
  let K := (IntermediateField.adjoin ℚ (B : Set ℂ)).toSubfield
  obtain ⟨F,hF,mem⟩ := h K (fun _ hz => IntermediateField.subset_adjoin ℚ _ hz)
  let g : Core.SplitField Q →ₐ[ℚ] F := f.codRestrict (F.toSubalgebra.restrictScalars ℚ) mem
  refine (trdeg_le_of_injective g g.injective).trans ?_
  rw [← trdeg_add_eq ℚ K,trdeg_eq_zero (R := K) (A := F),add_zero]
  exact generated_trdeg B

theorem chart_trdeg (C : ℕ) (R α κ : ℝ) (hk : 0 < κ) :
    ∃ k : ℕ, ∀ P : Finset Core.Point, Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card →
    let Q := Core.array o e
    Anchored (Core.split Q) U → ∀ (f : Core.Image Q) (s t : Vec), s.1 * s.2 ≠ 0 →
    Core.Normalized U R (Core.row Q f s t) → Regular U Q (Core.row Q f s t) α κ →
    trdeg ℚ (Core.SplitField Q) ≤ k := by
  obtain ⟨k,get⟩ := sampled_field C R α κ hk
  refine ⟨k,?_⟩
  intro P hp hd G sub big o e he U size Q ha f s t hs hx reg
  obtain ⟨B,b,_,h⟩ := get P hp hd G sub big o e he U size ha f s t hs hx reg
  exact (trdeg_bound h).trans (Nat.cast_le.mpr b)

#print axioms chart_trdeg
end Erdos657.Velocity.Flux
