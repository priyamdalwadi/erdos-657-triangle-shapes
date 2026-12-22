import SpecFrame

/-!
# Orthogonal projection of a velocity off one unit mode
-/

noncomputable section
namespace Erdos657.Velocity.Spec
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {F : Finset (ι → Vec)}
  {d : ι → ι → Λ} {X V W Z : ι → Vec} {τ σ γ β : ℝ}


def Gauge (U : Finset ι) (X V : ι → Vec) : Prop :=
  Centered U V ∧ Orthogonal U X V

def Free (U : Finset ι) (F : Finset (ι → Vec)) (V : ι → Vec) : Prop :=
  ∀ W ∈ F, velocityPair U W V = 0

def coeff (U : Finset ι) (W V : ι → Vec) : ℂ :=
  velocityPair U W V / U.card

theorem energy_zero_le (U : Finset ι) (V : ι → Vec) : 0 ≤ meanEnergy U V :=
  div_nonneg (sum_nonneg fun _ _ => energy_nonneg _) (by positivity)

theorem pair_swap (U : Finset ι) (V W : ι → Vec) :
    velocityPair U V W = conj (velocityPair U W V) := by
  simp only [velocityPair,map_sum,map_add,map_mul,starRingEnd_self_apply,mul_comm]

theorem pair_sub (U : Finset ι) (V W Z : ι → Vec) (a : ℂ) :
    velocityPair U Z (V - a • W) = velocityPair U Z V - a * velocityPair U Z W := by
  simp only [velocityPair,Pi.sub_apply,Pi.smul_apply,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem pair_self (U : Finset ι) (V : ι → Vec) :
    velocityPair U V V = ((∑ x ∈ U, energy (V x) : ℝ) : ℂ) := by
  simp only [velocityPair,energy,Complex.ofReal_sum,Complex.ofReal_add,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self]

theorem pair_one (hn : U.Nonempty) (hv : meanEnergy U V = 1) :
    velocityPair U V V = (U.card : ℂ) := by
  rw [pair_self,(div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne' :
    (U.card : ℝ) ≠ 0)).mp hv,Complex.ofReal_natCast]

theorem orthogonal_remove (hn : U.Nonempty) (hw : meanEnergy U W = 1) (V : ι → Vec) :
    velocityPair U W (V - coeff U W V • W) = 0 := by
  rw [pair_sub,pair_one hn hw,coeff,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr
    (card_pos.mpr hn).ne'),sub_self]

theorem pythagoras (hn : U.Nonempty) (hw : meanEnergy U W = 1) (V : ι → Vec) :
    meanEnergy U (V - coeff U W V • W) + ‖coeff U W V‖^2 = meanEnergy U V := by
  let a := coeff U W V
  let Z := V - a • W
  have hz : velocityPair U W Z = 0 := orthogonal_remove hn hw V
  have hN : (U.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne'
  have e : velocityPair U Z Z = velocityPair U V V - conj a * a * U.card := by
    have ha : velocityPair U W V = a * U.card := (div_mul_cancel₀ _ hN).symm
    have e₁ : velocityPair U Z Z = velocityPair U Z V := by
      change velocityPair U Z (V - a • W) = _
      rw [pair_sub,pair_swap U Z W,hz,map_zero,mul_zero,sub_zero]
    rw [e₁,pair_swap U Z V]
    change conj (velocityPair U V (V - a • W)) = _
    rw [pair_sub,pair_swap U V W,map_sub,map_mul,starRingEnd_self_apply,ha,← pair_swap]
    ring
  rw [pair_self,pair_self] at e
  have er : (∑ x ∈ U, energy (Z x)) = (∑ x ∈ U, energy (V x)) - ‖a‖^2 * U.card := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self,Complex.ofReal_natCast]
    exact e
  change (∑ x ∈ U, energy (Z x)) / U.card + ‖a‖^2 = _
  rw [er,sub_div,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne'),sub_add_cancel]
  rfl

theorem Gauge.remove (hv : Gauge U X V) (hw : Gauge U X W) (a : ℂ) :
    Gauge U X (V - a • W) := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hv
  obtain ⟨⟨k₁,k₂⟩,⟨k₃,k₄⟩⟩ := hw
  unfold corr at h₃ h₄ k₃ k₄
  simp only [Gauge,Centered,Orthogonal,corr,Pi.sub_apply,Pi.smul_apply,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_sub,sum_sub_distrib,← mul_sum,
    h₁,h₂,h₃,h₄,k₁,k₂,mul_zero,sub_zero,true_and]
  simp_rw [mul_left_comm _ a,← mul_sum,k₃,k₄,mul_zero]
  simp

theorem defect_weak (h : Defect U d X V τ) (e : τ ≤ σ) : Defect U d X V σ :=
  fun i hi j hj k hk l hl eq => (h i hi j hj k hk l hl eq).trans e

theorem defect_remove (hv : Defect U d X V τ) (hw : Defect U d X W σ) (a : ℂ) :
    Defect U d X (V - a • W) (τ + ‖a‖*σ) := by
  have eq (x y : ι) : variation X (V - a • W) x y =
      variation X V x y - a * variation X W x y := by
    simp only [variation,Pi.sub_apply,Pi.smul_apply,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  intro x hx y hy z hz w hw' he
  rw [eq,eq,sub_sub_sub_comm,← mul_sub]
  refine (norm_sub_le _ _).trans (add_le_add (hv x hx y hy z hz w hw' he) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hw x hx y hy z hz w hw' he) (norm_nonneg _)

#print axioms pythagoras
#print axioms defect_remove

end Erdos657.Velocity.Spec
