import VFlowProbe

/-!
# A mixed secant identity

The two slots of the linearization base may be taken from different
images. This preserves exact cancellation on the sampled classes.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {Y Z W : ι → Vec} {S : Finset Λ} {A C α : ℝ}


def mix (Y Z : ι → Vec) (i : ι) : Vec := ((Z i).1,(Y i).2)

def sec (Y Z : ι → Vec) (c a : ℂ) (i : ι) : Vec :=
  ((Y i).1 - c*(Z i).1,c*(Y i).2 - a*(Z i).2)

theorem sec_variation (Y Z : ι → Vec) (c a : ℂ) (i j : ι) :
    variation (mix Y Z) (sec Y Z c a) i j = distSq (Y i) (Y j) - a * distSq (Z i) (Z j) := by
  simp only [variation,mix,sec,distSq]
  ring

private theorem snd_nonzero (hn : U.Nonempty) (hy : Core.Normalized U R Y)
    (h : ∀ i ∈ U, (Y i).2 = 0) : False := by
  have n : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  rw [← hy.2.2.2.1,sum_eq_zero (fun i hi => by simp [h i hi])] at n
  exact lt_irrefl _ n

theorem sec_unique (hn : U.Nonempty) (test : LocalTest U d X η S)
    (hy : Core.Normalized U R Y) (hz : Core.Normalized U R Z)
    (ny : ∀ i ∈ U, energy (Y i - X i) ≤ η/2)
    (nz : ∀ i ∈ U, energy (Z i - X i) ≤ η/2)
    (same : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, ∀ l ∈ U,
      d i j = d k l → distSq (Y i) (Y j) = distSq (Y k) (Y l) ∧
        distSq (Z i) (Z j) = distSq (Z k) (Z l))
    {a : ℂ} (ha : a ≠ 0)
    (hit : ∀ i ∈ U, ∀ j ∈ U, d i j ∈ S → distSq (Y i) (Y j) = a * distSq (Z i) (Z j)) :
    ∃ b : Vec, ∀ i ∈ U, rotate b Z i = Y i := by
  have near (i) (hi : i ∈ U) : energy (mix Y Z i - X i) ≤ η := by
    have p := ny i hi
    have q := nz i hi
    simp only [energy,mix,Prod.fst_sub,Prod.snd_sub] at p q ⊢
    linarith only [p,q,sq_nonneg ‖(Y i).1 - (X i).1‖,sq_nonneg ‖(Z i).2 - (X i).2‖]
  let p := corr U (fun i => (X i).2) (fun i => (Y i).2)
  let q := corr U (fun i => (X i).2) (fun i => (Z i).2)
  have hp : p ≠ 0 := by
    intro z
    let W : ι → Vec := fun i => (-(Z i).1,(Y i).2)
    have cent : Centered U W := by
      simp only [Centered,W,sum_neg_distrib,hy.2.1,hz.1,neg_zero,and_self]
    have ev (i j : ι) : variation (mix Y Z) W i j = 0 := by
      simp only [variation,mix,W]; ring
    have h := test _ near W cent z
      (fun i _ j _ k _ l _ _ => (ev i j).trans (ev k l).symm) (fun i _ j _ _ => ev i j)
    exact snd_nonzero hn hy (fun i hi => congrArg Prod.snd (h i hi))
  let c := (a*q)/p
  have cent : Centered U (sec Y Z c a) := by
    simp only [Centered,sec,sum_sub_distrib,← mul_sum,hy.1,hz.1,hy.2.1,hz.2.1,
      mul_zero,sub_zero,and_self]
  have ortho : corr U (fun i => (X i).2) (fun i => (sec Y Z c a i).2) = 0 := by
    have e : c * p - a * q = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hp)
    simp only [corr,sec,mul_sub,sum_sub_distrib]
    rw [← e]
    simp only [p,q,corr,mul_sum]
    exact congrArg₂ (· - ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)
      (sum_congr rfl fun i _ => mul_left_comm _ _ _)
  have h := test _ near (sec Y Z c a) cent ortho (by
    intro i hi j hj k hk l hl eq
    obtain ⟨e,f⟩ := same _ hi _ hj _ hk _ hl eq
    rw [sec_variation,sec_variation,e,f]) (by
    intro i hi j hj e
    rw [sec_variation,hit i hi j hj e,sub_self])
  have eq₁ (i) (hi : i ∈ U) : (Y i).1 = c * (Z i).1 :=
    sub_eq_zero.mp (congrArg Prod.fst (h i hi))
  have eq₂ (i) (hi : i ∈ U) : c * (Y i).2 = a * (Z i).2 :=
    sub_eq_zero.mp (congrArg Prod.snd (h i hi))
  have hc : c ≠ 0 := by
    intro z
    apply snd_nonzero hn hz
    intro i hi
    apply mul_left_cancel₀ ha
    rw [← eq₂ i hi,z,zero_mul,mul_zero]
  refine ⟨(c,a/c),fun i hi => Prod.ext (eq₁ _ hi).symm ?_⟩
  change a / c * (Z i).2 = (Y i).2
  rw [div_mul_eq_mul_div,← eq₂ i hi,mul_div_cancel_left₀ _ hc]

#print axioms sec_unique
end Erdos657.Velocity.Flux
