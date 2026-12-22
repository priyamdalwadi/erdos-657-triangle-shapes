import VFlowScalar

/-!
# An alternative scalar hypothesis in the original real plane

The polynomial may be chosen separately for each pair. No field
containing the values, nor a bound on their heights, is prescribed.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {Y Z W : ι → Vec} {S : Finset Λ} {A C α : ℝ}

open Core Polynomial

def RatioBound : Prop :=
  ∀ C : ℕ, ∃ b n₀ : ℕ, 0 < b ∧ ∀ P : Finset Point, n₀ ≤ P.card →
    Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G →
    ∃ o e : G, e ≠ o ∧ ∀ i j : G, ∃ p : Polynomial ℚ,
      p ≠ 0 ∧ p.natDegree ≤ b ∧ aeval (Core.d i j / Core.d e o) p = 0

theorem code_of_root {Q : ι → Point} {b : ℕ} (i j : ι)
    (h : ∃ p : Polynomial ℚ, p ≠ 0 ∧ p.natDegree ≤ b ∧ aeval (Core.d (Q i) (Q j)) p = 0) :
    ∃ read : Image Q → Fin b, ∀ f g, read f = read g →
      f (distSq (split Q i) (split Q j)) = g (distSq (split Q i) (split Q j)) := by
  obtain ⟨p,hp,deg,root⟩ := h
  let z := distSq (split Q i) (split Q j)
  have eq : aeval z p = 0 := by
    have inj : Function.Injective (SplitField Q).val := (SplitField Q).val.injective
    apply inj
    rw [← aeval_algHom_apply,map_zero,show (SplitField Q).val z = _ from split_dist Q i j]
    change aeval (algebraMap ℝ ℂ (Core.d (Q i) (Q j))) p = 0
    rw [aeval_algebraMap_apply,root,map_zero]
  let S := (p.aroots ℂ).toFinset
  have count : Fintype.card S ≤ b := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans deg))
  have mem (f : Image Q) : f z ∈ S :=
    Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp,by rw [aeval_algHom_apply,eq,map_zero]⟩)
  let code : S ↪ Fin b := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb count)
  exact ⟨fun f => code ⟨f z,mem f⟩,fun f g e => congrArg Subtype.val (code.injective e)⟩

theorem few_of_roots {Q : ι → Point} {b : ℕ}
    (h : ∀ i j, ∃ p : Polynomial ℚ, p ≠ 0 ∧ p.natDegree ≤ b ∧
      aeval (Core.d (Q i) (Q j)) p = 0) : FewValues Q b := by
  exact fun i j => code_of_root i j (h i j)

theorem scalar_of_ratio (h : RatioBound) : ScalarImages := by
  intro C
  obtain ⟨b,n₀,hb,get⟩ := h C
  refine ⟨b,n₀,hb,?_⟩
  intro P hn hp hd G sub big rich
  obtain ⟨o,e,he,rule⟩ := get P hn hp hd G sub big rich
  refine ⟨o,e,he,few_of_roots ?_⟩
  intro i j
  have z : Core.d e o ≠ 0 := Core.d_ne (fun e => he (Subtype.ext e))
  have r := (eq_div_iff z).mpr (Core.scale he i j)
  rw [r]
  exact rule i j

theorem core_of_ratio (pack : Core.Packing) (charts : RegularCharts)
    (h : RatioBound) : Reduction.CoreReduction := core_of_scalar pack charts (scalar_of_ratio h)

#print axioms core_of_ratio
end Erdos657.Velocity.Flux
