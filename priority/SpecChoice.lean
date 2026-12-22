import SpecProject

/-!
# Choosing a mode in the orthogonal complement

At each step minimize the uniform comparison error up to an additive
tolerance β. Subtracting that mode times the projection coefficient
increases the defect bound τ to at most 2τ + β.
-/

noncomputable section
namespace Erdos657.Velocity.Spec
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {F : Finset (ι → Vec)}
  {d : ι → ι → Λ} {X V W Z : ι → Vec} {τ σ γ β : ℝ}


def scores (U : Finset ι) (F : Finset (ι → Vec)) (d : ι → ι → Λ)
    (X : ι → Vec) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ W, Gauge U X W ∧ Free U F W ∧ meanEnergy U W = 1 ∧ Defect U d X W t}

theorem pick_score (hb : 0 < β) (h : ∃ t ∈ scores U F d X, t ≤ γ) :
    ∃ σ ∈ scores U F d X, σ ≤ γ ∧ ∀ t ∈ scores U F d X, σ ≤ t + β := by
  obtain ⟨r,hr,hg⟩ := h
  let T := scores U F d X
  have bdd : BddBelow T := ⟨0,fun _ ht => ht.1⟩
  have lo (t : ℝ) (ht : t ∈ T) : sInf T ≤ t := csInf_le bdd ht
  by_cases h' : r ≤ sInf T + β
  · exact ⟨r,hr,hg,fun t ht => h'.trans (add_le_add (lo t ht) le_rfl)⟩
  obtain ⟨s,hs,hb'⟩ := exists_lt_of_csInf_lt (show T.Nonempty from ⟨r,hr⟩)
    (show sInf T < sInf T + β by linarith only [hb])
  exact ⟨s,hs,(hb'.trans (lt_of_not_ge h')).le.trans hg,
    fun t ht => hb'.le.trans (add_le_add (lo t ht) le_rfl)⟩

theorem rescaled_score (hv : Gauge U X V) (free : Free U F V)
    (pos : 0 < meanEnergy U V) (ht : 0 ≤ τ) (small : Defect U d X V τ) :
    τ / Real.sqrt (meanEnergy U V) ∈ scores U F d X := by
  let r := Real.sqrt (meanEnergy U V)
  have hr : 0 < r := Real.sqrt_pos.mpr pos
  refine ⟨div_nonneg ht hr.le,rescale V r,
    ⟨rescale_centered hv.1 r,rescale_orthogonal hv.2 r⟩,?_,rescale_unit pos,?_⟩
  · intro W hw
    simp only [velocityPair,rescale,← mul_div_assoc,← add_div,← sum_div]
    exact (show velocityPair U W V / r = 0 by rw [free W hw,zero_div])
  intro i hi j hj k hk l hl e
  have eq (x y : ι) : variation X (rescale V r) x y = variation X V x y / r := by
    simp only [variation,rescale,← sub_div,← mul_div_assoc,add_div]
  rw [eq,eq,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact div_le_div_of_nonneg_right (small i hi j hj k hk l hl e) hr.le

theorem remove_small (hn : U.Nonempty) (hb : 0 < β)
    (hs : 0 ≤ σ) (hw : meanEnergy U W = 1) (sw : Defect U d X W σ)
    (best : ∀ t ∈ scores U F d X, σ ≤ t + β)
    (hv : Gauge U X V) (free : Free U F V) (size : meanEnergy U V ≤ 1)
    (ht : 0 ≤ τ) (small : Defect U d X V τ) :
    Defect U d X (V - coeff U W V • W) (2*τ + β) := by
  let r := Real.sqrt (meanEnergy U V)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have sq : r^2 = meanEnergy U V := Real.sq_sqrt (energy_zero_le _ _)
  have r1 : r ≤ 1 := by nlinarith only [sq,size]
  have le : ‖coeff U W V‖ ≤ r := by
    apply le_of_sq_le_sq _ hr
    rw [sq,← pythagoras hn hw V]
    exact le_add_of_nonneg_left (energy_zero_le _ _)
  have e : r * σ ≤ τ + β := by
    rcases (energy_zero_le U V).lt_or_eq with pos | z
    · have h := best _ (rescaled_score hv free pos ht small)
      have hr' : 0 < r := Real.sqrt_pos.mpr pos
      have a : r * σ ≤ r * (τ/r + β) := mul_le_mul_of_nonneg_left h hr
      rw [mul_add,mul_div_cancel₀ _ hr'.ne'] at a
      exact a.trans (add_le_add le_rfl (mul_le_of_le_one_left hb.le r1))
    · have : r = 0 := by unfold r; rw [← z,Real.sqrt_zero]
      rw [this,zero_mul]
      exact add_nonneg ht hb.le
  apply defect_weak (defect_remove small sw _)
  linarith only [(mul_le_mul_of_nonneg_right le hs).trans e]

theorem terminal_bound (hg : 0 < γ) (stop : ¬ ∃ t ∈ scores U F d X, t ≤ γ)
    (hv : Gauge U X V) (free : Free U F V) (ht : 0 ≤ τ) (small : Defect U d X V τ) :
    meanEnergy U V ≤ (τ/γ)^2 := by
  rcases (energy_zero_le U V).lt_or_eq with pos | z
  · have notle : ¬ τ / Real.sqrt (meanEnergy U V) ≤ γ :=
      fun e => stop ⟨_,rescaled_score hv free pos ht small,e⟩
    have h := (lt_div_iff₀ (Real.sqrt_pos.mpr pos)).mp (lt_of_not_ge notle)
    have e := (le_div_iff₀' hg).mpr h.le
    exact (Real.sq_sqrt pos.le).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) e 2)
  · rw [← z]
    exact sq_nonneg _

#print axioms remove_small
#print axioms terminal_bound

end Erdos657.Velocity.Spec
