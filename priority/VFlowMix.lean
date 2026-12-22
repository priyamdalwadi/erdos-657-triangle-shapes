import VFlowOrbit

/-!
# Finite mixtures of field embeddings

A distribution is built by iterated averaging. It suffices to retain its
one-dimensional marginals, even when the coordinates are dependent.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

namespace Sampling

variable {ι K : Type} [Field K] [CharZero K] {z : ι → K}

def blend (u v : ℂ →₀ ℝ) := (1/2 : ℝ) • (u + v)

inductive Mix (z : ι → K) : (ι → ℂ →₀ ℝ) → Prop
  | atom (f : K →ₐ[ℚ] ℂ) : Mix z (fun i => Finsupp.single (f (z i)) 1)
  | mean {u v} (hu : Mix z u) (hv : Mix z v) : Mix z (fun i => blend (u i) (v i))

theorem blend_apply (u v : ℂ →₀ ℝ) (x : ℂ) : blend u v x = (u x + v x)/2 := by
  simp only [blend,Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul]
  ring

theorem Mix.bound {u} (h : Mix z u) (i : ι) (S : Finset ℂ) :
    ∑ x ∈ S, u i x ≤ 1 := by
  induction h with
  | atom f =>
    simp only [Finsupp.single_apply]
    rw [sum_ite_eq]
    split <;> norm_num
  | mean hu hv a b =>
    simp only [blend_apply,← sum_div,sum_add_distrib]
    linarith

theorem Mix.pick {u} (h : Mix z u) (S : Finset ι) (v : ι → ℂ) :
    ∃ f : K →ₐ[ℚ] ℂ, ((S.filter fun i => f (z i) = v i).card : ℝ) ≤ ∑ i ∈ S, u i (v i) := by
  induction h with
  | atom f =>
    refine ⟨f,?_⟩
    simp only [card_filter,Finsupp.single_apply,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact le_rfl
  | @mean u w hu hw a b =>
    simp only [blend_apply,← sum_div,sum_add_distrib]
    obtain ⟨f,hf⟩ := a
    obtain ⟨g,hg⟩ := b
    rcases le_total (∑ i ∈ S, u i (v i)) (∑ i ∈ S, w i (v i)) with h|h
    · exact ⟨f,by linarith⟩
    · exact ⟨g,by linarith⟩

theorem Mix.push {u} (h : Mix z u) (g : ℂ →ₐ[ℚ] ℂ) :
    Mix z (fun i => Finsupp.mapDomain g (u i)) := by
  induction h with
  | atom f =>
    simp only [Finsupp.mapDomain_single]
    exact Mix.atom (g.comp f)
  | mean hu hv a b =>
    simp only [blend,Finsupp.mapDomain_smul,Finsupp.mapDomain_add]
    exact a.mean b

def energy (u : ℂ →₀ ℝ) : ℝ := ∑ x ∈ u.support, (u x)^2

theorem energy_push (u : ℂ →₀ ℝ) (g : ℂ →ₐ[ℚ] ℂ) :
    energy (Finsupp.mapDomain g u) = energy u := by
  unfold energy
  have hg : Function.Injective g := g.injective
  rw [Finsupp.mapDomain_support_of_injective hg,sum_image hg.injOn]
  simp [Finsupp.mapDomain_apply_of_injective hg]

private theorem energy_expand (u : ℂ →₀ ℝ) (S : Finset ℂ) (h : u.support ⊆ S) :
    energy u = ∑ x ∈ S, (u x)^2 := by
  apply sum_subset h
  intro x _ hx
  simp [Finsupp.notMem_support_iff.mp hx]

theorem energy_loss (u v : ℂ →₀ ℝ) (x : ℂ) :
    4*energy (blend u v) + (u x - v x)^2 ≤ 2*energy u + 2*energy v := by
  let S := insert x ((blend u v).support ∪ (u.support ∪ v.support))
  rw [energy_expand (blend u v) S (by unfold S; grind),
    energy_expand u S (by unfold S; grind),energy_expand v S (by unfold S; grind)]
  have sub : (u x - v x)^2 ≤ ∑ y ∈ S, (u y - v y)^2 :=
    single_le_sum (f := fun y => (u y - v y)^2) (fun _ _ => sq_nonneg _) (mem_insert_self _ _)
  apply (add_le_add_right sub _).trans
  simp only [mul_sum,← sum_add_distrib,blend_apply]
  exact sum_le_sum fun _ _ => by apply le_of_eq; ring

#print axioms energy_loss
end Sampling
end Erdos657.Velocity.Flux
