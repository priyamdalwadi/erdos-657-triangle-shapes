import SpecChoice

/-!
# Greedy selection of a common approximating space

The construction stops once no admissible unit vector in the
orthogonal complement passes the cutoff γ.
-/

noncomputable section
namespace Erdos657.Velocity.Spec
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {F : Finset (ι → Vec)}
  {d : ι → ι → Λ} {X V W Z : ι → Vec} {τ σ γ β : ℝ}


def Modes (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec) (γ : ℝ)
    (F : Finset (ι → Vec)) : Prop :=
  VelocityFrame U F id ∧ ∀ W ∈ F, Gauge U X W ∧ Defect U d X W γ

def Approx (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec) (β : ℝ)
    (F : Finset (ι → Vec)) : Prop :=
  ∀ V, Gauge U X V → meanEnergy U V = 1 → ∀ τ, 0 ≤ τ → Defect U d X V τ →
    ∃ T ∈ Submodule.span ℂ (F : Set (ι → Vec)), Gauge U X (V-T) ∧ Free U F (V-T) ∧
      meanEnergy U (V-T) ≤ 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ Defect U d X (V-T) t ∧
        t + β ≤ 2^F.card * (τ + β)

structure Greedy (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec) (γ β : ℝ)
    (F : Finset (ι → Vec)) : Prop where
  modes : Modes U d X γ F
  approx : Approx U d X β F
  stop : ¬ ∃ t ∈ scores U F d X, t ≤ γ

theorem insert_frame (hn : U.Nonempty) (frame : VelocityFrame U F id)
    (free : Free U F W) (hw : meanEnergy U W = 1) :
    W ∉ F ∧ VelocityFrame U (insert W F) id := by
  have hW : W ∉ F := by
    intro h
    have e := free _ h
    rw [pair_one hn hw] at e
    exact (Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne') e
  refine ⟨hW,?_⟩
  intro i hi j hj
  rcases mem_insert.mp hi with e|hi
  · subst i
    rcases mem_insert.mp hj with e|hj
    · subst j
      rw [ite_eq_left rfl]
      exact pair_one hn hw
    rw [ite_eq_right (show W ≠ j from fun e => hW (e.symm ▸ hj))]
    change velocityPair U W j = _
    rw [pair_swap,free _ hj,map_zero]
  rcases mem_insert.mp hj with e|hj
  · subst j
    rw [ite_eq_right (show i ≠ W from fun e => hW (e ▸ hi))]
    exact free _ hi
  exact frame i hi j hj

theorem extend (hn : U.Nonempty) (hb : 0 < β)
    (family : Modes U d X γ F) (approx : Approx U d X β F)
    (active : ∃ t ∈ scores U F d X, t ≤ γ) :
    ∃ W ∉ F, Modes U d X γ (insert W F) ∧ Approx U d X β (insert W F) := by
  obtain ⟨σ,⟨hs,W,gw,free,hw,sw⟩,sg,best⟩ := pick_score hb active
  obtain ⟨fresh,frame⟩ := insert_frame hn family.1 free hw
  refine ⟨W,fresh,⟨frame,?_⟩,?_⟩
  · intro Z hZ
    rcases mem_insert.mp hZ with e|m
    · exact e.symm ▸ (show Gauge U X W ∧ Defect U d X W γ from ⟨gw,defect_weak sw sg⟩)
    exact family.2 Z m
  intro V gv mv τ ht sv
  obtain ⟨T,hT,gt,ft,mt,t,pt,st,b⟩ := approx V gv mv τ ht sv
  let a := coeff U W (V-T)
  have inc : (F : Set (ι → Vec)) ⊆ ((insert W F : Finset (ι → Vec)) : Set (ι → Vec)) :=
    fun _ h => mem_insert_of_mem h
  refine ⟨T + a • W,Submodule.add_mem _ (Submodule.span_mono inc hT)
    (Submodule.smul_mem _ a (Submodule.subset_span (mem_insert_self W F))),?_⟩
  rw [← sub_sub]
  refine ⟨gt.remove gw a,?_,?_,2*t+β,by positivity,remove_small hn hb hs hw sw best gt ft mt pt st,?_⟩
  · intro Z hZ
    rcases mem_insert.mp hZ with e|m
    · rw [e]
      exact orthogonal_remove hn hw (V-T)
    rw [pair_sub,ft _ m,free _ m,mul_zero,sub_zero]
  · exact (le_add_of_nonneg_right (sq_nonneg ‖a‖)).trans
      ((pythagoras hn hw (V-T)).le.trans mt)
  · rw [card_insert_of_notMem fresh,pow_succ]
    linarith only [b]

theorem greedy_exists (hn : U.Nonempty) (hb : 0 < β) {K : ℕ}
    (limit : ∀ F, Modes U d X γ F → F.card ≤ K) :
    ∃ F, Greedy U d X γ β F := by
  have aux (k : ℕ) : ∀ F, Modes U d X γ F → Approx U d X β F → K ≤ F.card + k →
      ∃ A, Greedy U d X γ β A := by
    induction k with
    | zero =>
      intro F hf ha hk
      refine ⟨F,hf,ha,?_⟩
      intro active
      obtain ⟨W,hw,plus,_⟩ := extend hn hb hf ha active
      have h := limit _ plus
      rw [card_insert_of_notMem hw] at h
      omega
    | succ k ih =>
      intro F hf ha hk
      by_cases active : ∃ t ∈ scores U F d X, t ≤ γ
      · obtain ⟨W,hw,plus,a⟩ := extend hn hb hf ha active
        exact ih _ plus a (by rw [card_insert_of_notMem hw]; omega)
      exact ⟨F,hf,ha,active⟩
  refine aux K ∅ ⟨by simp [VelocityFrame],by simp⟩ ?_ (by simp)
  intro V gv mv τ ht sv
  refine ⟨0,Submodule.zero_mem _,?_⟩
  rw [sub_zero]
  exact ⟨gv,by simp [Free],mv.le,τ,ht,sv,by simp⟩

#print axioms greedy_exists

end Erdos657.Velocity.Spec
