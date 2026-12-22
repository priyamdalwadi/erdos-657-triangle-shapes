import VFlowFrame
import VFlowFixed

/-!
# Uniform generation of the entire field of framed squared distances

The sample is chosen once and works for all embeddings. There are
at most two possible orientations over the field of the sampled values.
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

def Measured (Q : ι → Point) (T : Finset (SplitField Q)) : Prop :=
  let F := IntermediateField.adjoin ℚ (T : Set (SplitField Q))
  TrueSamples Q T ∧ (∀ i j, distSq (split Q i) (split Q j) ∈ F) ∧
    FiniteDimensional F (SplitField Q) ∧ Module.finrank F (SplitField Q) ≤ 2

theorem length_generation (pack : Core.Packing) (charts : RegularCharts) (C : ℕ) :
    ∃ M n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    let Q := Core.array o e
    ∃ T : Finset (SplitField Q), T.card ≤ M ∧ Measured Q T := by
  obtain ⟨M,n₀,get⟩ := coded_charts pack charts C
  refine ⟨M + M,n₀,?_⟩
  intro P hn hp hd G sub big rows o e he Q
  obtain ⟨T,b,valid,code,inj⟩ := get P hn hp hd G sub big rows o e he
  obtain ⟨E,c,sample,fix⟩ := refine_code valid inj
  obtain ⟨flag,two⟩ := two_choices (Q := Q) (o := o) (e := e)
    (Core.frame_zero _ _) (Core.frame_one (fun eq => he (Subtype.ext eq)))
  obtain ⟨fin,degree⟩ := relative_degree_fixed E flag
    (fun f g h hf hg => two f g h (fix f hf) (fix g hg))
  rw [Fintype.card_fin] at c
  exact ⟨E,c.trans (Nat.add_le_add_right b _),sample,fixed_lengths_mem E fin fix,fin,
    by simpa using degree⟩

#print axioms length_generation
end Erdos657.Velocity.Flux
