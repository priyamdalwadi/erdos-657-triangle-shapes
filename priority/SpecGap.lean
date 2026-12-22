import SpecGreedy

/-!
# Reduction to testing the span of the selected modes
-/

noncomputable section
namespace Erdos657.Velocity.Spec
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {F : Finset (ι → Vec)}
  {d : ι → ι → Λ} {X V W Z : ι → Vec} {τ σ γ β : ℝ}


def SpanGap (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec)
    (F : Finset (ι → Vec)) (δ : ℝ) : Prop :=
  ∀ T ∈ Submodule.span ℂ (F : Set (ι → Vec)), meanEnergy U T = 1 → ¬ Defect U d X T δ

theorem Greedy.approximate (h : Greedy U d X γ β F) (hg : 0 < γ) (hb : 0 < β)
    (gv : Gauge U X V) (mv : meanEnergy U V = 1) (ht : 0 ≤ τ) (sv : Defect U d X V τ) :
    ∃ T ∈ Submodule.span ℂ (F : Set (ι → Vec)),
      meanEnergy U (V-T) ≤ (2^F.card * (τ+β) / γ)^2 ∧
      Defect U d X T (τ + 2^F.card * (τ+β)) := by
  obtain ⟨T,hT,gt,ft,_,t,pt,st,b⟩ := h.approx V gv mv τ ht sv
  have e : t ≤ 2^F.card * (τ+β) := (le_add_of_nonneg_right hb.le).trans b
  refine ⟨T,hT,(terminal_bound hg h.stop gt ft pt st).trans ?_,?_⟩
  · exact pow_le_pow_left₀ (div_nonneg pt hg.le) (div_le_div_of_nonneg_right e hg.le) _
  · have a := defect_remove sv (defect_weak st e) 1
    rwa [one_smul,sub_sub_cancel,norm_one,one_mul] at a

private theorem large_projection (V T : ι → Vec) (h : meanEnergy U V = 1)
    (k : meanEnergy U (V-T) ≤ 1/4) : 1/4 ≤ meanEnergy U T := by
  have e : meanEnergy U V ≤ 2 * (meanEnergy U T + meanEnergy U (V-T)) := by
    unfold meanEnergy
    rw [← add_div,← mul_div_assoc,← sum_add_distrib,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun x _ => ?_
    have a := energy_sub (T x) (T x - V x)
    rw [sub_sub_cancel] at a
    simp only [Pi.sub_apply,energy,Prod.fst_sub,Prod.snd_sub] at a ⊢
    rwa [norm_sub_rev (T x).1 (V x).1,norm_sub_rev (T x).2 (V x).2] at a
  linarith only [e,h,k]

theorem Greedy.gap {δ : ℝ} (h : Greedy U d X γ β F) (hg : 0 < γ) (hb : 0 < β)
    (hd : 0 < δ) (test : SpanGap U d X F δ)
    (ht : 0 ≤ τ) (size : 2^F.card * (τ+β) ≤ γ/2)
    (bound : τ + 2^F.card * (τ+β) ≤ δ/2)
    (gv : Gauge U X V) (mv : meanEnergy U V = 1) : ¬ Defect U d X V τ := by
  intro sv
  obtain ⟨T,hT,close,st⟩ := h.approximate hg hb gv mv ht sv
  have a : meanEnergy U (V-T) ≤ 1/4 := by
    have b : 2^F.card * (τ+β) / γ ≤ 1/2 := (div_le_iff₀ hg).mpr (by linarith only [size])
    refine close.trans ((pow_le_pow_left₀ (by positivity) b 2).trans_eq ?_)
    norm_num
  have large := large_projection V T mv a
  let r := Real.sqrt (meanEnergy U T)
  have hr : 1/2 ≤ r :=
    (Real.le_sqrt (by norm_num) (energy_zero_le U T)).mpr (by linarith only [large])
  have mem : rescale T r ∈ Submodule.span ℂ (F : Set (ι → Vec)) := by
    have eq : rescale T r = (r : ℂ)⁻¹ • T := by
      funext x
      apply Prod.ext <;> simp only [rescale,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,div_eq_inv_mul]
    rw [eq]
    exact Submodule.smul_mem _ _ hT
  exact test _ mem (rescale_unit (by linarith only [large])) (rescale_defect (defect_weak st bound) hd hr)

#print axioms Greedy.approximate
#print axioms Greedy.gap

end Erdos657.Velocity.Spec
