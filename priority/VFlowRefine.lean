import VFlowCode

/-!
# One additional squared length per code value

We compare with the inclusion of the framed field. By ruling out the
single possible bad embedding in each cell, the chosen lengths force
every squared length, including outside the sampled charts.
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

def Fixed (Q : ι → Point) (T : Finset (SplitField Q)) (f : Image Q) : Prop :=
  ∀ z ∈ T, f z = z.val

def LengthFixed (Q : ι → Point) (f : Image Q) : Prop :=
  ∀ i j, f (distSq (split Q i) (split Q j)) = (distSq (split Q i) (split Q j)).val

theorem refine_code {Q : ι → Point} {T : Finset (SplitField Q)} {J : Type} [Fintype J]
    {code : Image Q → J} (samples : TrueSamples Q T) (h : Coded Q T code) :
    ∃ E : Finset (SplitField Q), E.card ≤ T.card + Fintype.card J ∧ TrueSamples Q E ∧
      ∀ f, Fixed Q E f → LengthFixed Q f := by
  have pick (b : J) : ∃ E : Finset (SplitField Q), E.card ≤ 1 ∧ TrueSamples Q E ∧
      ∀ f, code f = b → Fixed Q T f → Fixed Q E f → LengthFixed Q f := by
    by_cases p : ∃ f, code f = b ∧ Fixed Q T f ∧ ¬ LengthFixed Q f
    · obtain ⟨f,hf,fix,bad⟩ := p
      unfold LengthFixed at bad
      push Not at bad
      obtain ⟨i,j,bad⟩ := bad
      let z := distSq (split Q i) (split Q j)
      refine ⟨{z},by simp,?_,?_⟩
      · intro y hy
        exact ⟨i,j,(mem_singleton.mp hy).symm⟩
      intro g hg ok kill
      have eq := h f g (hf.trans hg.symm) (fun u hu => (fix _ hu).trans (ok _ hu).symm)
      subst g
      exact False.elim (bad (kill z (mem_singleton_self _)))
    exact ⟨∅,by simp,by intro z hz; simp at hz,
      fun f hf fix _ => Classical.byContradiction fun bad => p ⟨f,hf,fix,bad⟩⟩
  choose s bs valid enough using pick
  refine ⟨T ∪ univ.biUnion s,(card_union_le _ _).trans (Nat.add_le_add_left ?_ _),?_,?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum fun i _ => bs i).trans_eq ?_)
    simp
  · intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact samples z hz
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    exact valid i z h
  intro f fix
  exact enough (code f) f rfl (fun z hz => fix z (mem_union_left _ hz))
    (fun z hz => fix z (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,hz⟩)))

#print axioms refine_code
end Erdos657.Velocity.Flux
