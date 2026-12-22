import VFlowMix

/-!
# A simultaneous bound on the largest marginal masses

Near a minimizer of the total collision probability, pushing the
distribution along any complex embedding causes little change to any
atom. Each atom with many distinct images therefore has small mass.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

namespace Sampling

variable {ι K : Type} [Field K] [CharZero K] {z : ι → K}

def total (S : Finset ι) (u : ι → ℂ →₀ ℝ) := ∑ i ∈ S, energy (u i)

theorem loss (S : Finset ι) (u : ι → ℂ →₀ ℝ) (g : ℂ →ₐ[ℚ] ℂ)
    {i : ι} (hi : i ∈ S) (x : ℂ) :
    4*total S (fun j => blend (u j) (Finsupp.mapDomain g (u j))) +
      (u i (g x) - u i x)^2 ≤ 4*total S u := by
  have hg : Function.Injective g := g.injective
  have sub : (u i (g x) - u i x)^2 ≤ ∑ j ∈ S, (u j (g x) - u j x)^2 :=
    single_le_sum (f := fun j => (u j (g x) - u j x)^2) (fun _ _ => sq_nonneg _) hi
  apply (add_le_add_right sub _).trans
  simp only [total,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have q := energy_loss (u j) (Finsupp.mapDomain g (u j)) (g x)
  rw [energy_push,Finsupp.mapDomain_apply_of_injective hg] at q
  linarith

theorem stable_mix (f : K →ₐ[ℚ] ℂ) (S : Finset ι) (z : ι → K)
    {δ : ℝ} (pos : 0 < δ) : ∃ u, Mix z u ∧
    ∀ i ∈ S, ∀ x, ∀ g : ℂ →ₐ[ℚ] ℂ, u i x ≤ u i (g x) + δ := by
  let A := {a : ℝ | ∃ u, Mix z u ∧ total S u = a}
  have ne : A.Nonempty := ⟨_,_,Mix.atom f,rfl⟩
  have low : BddBelow A := by
    use 0
    rintro _ ⟨u,_,rfl⟩
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨_,⟨u,hu,rfl⟩,bound⟩ := exists_lt_of_csInf_lt ne
    (show sInf A < sInf A + δ^2/4 by linarith [sq_pos_of_pos pos])
  refine ⟨u,hu,?_⟩
  intro i hi x g
  have mn := csInf_le low (show total S _ ∈ A from ⟨_,hu.mean (hu.push g),rfl⟩)
  nlinarith [loss S u g hi x]

def Moves (x : ℂ) (m : ℕ) : Prop :=
  ∃ w : Fin m → (ℂ →ₐ[ℚ] ℂ), Function.Injective fun j => w j x

theorem flat_mix (f : K →ₐ[ℚ] ℂ) (S : Finset ι) (z : ι → K) {m : ℕ} (hm : 0 < m) :
    ∃ u, Mix z u ∧ ∀ i ∈ S, ∀ x, Moves x m → m*u i x ≤ 2 := by
  have pm : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨u,hu,stable⟩ := stable_mix f S z (inv_pos.mpr pm)
  refine ⟨u,hu,?_⟩
  rintro i hi x ⟨w,inj⟩
  let V := univ.image (fun j => w j x)
  have card : V.card = m := by
    unfold V
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have each : ∀ y ∈ V, u i x ≤ u i y + (m : ℝ)⁻¹ := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact stable i hi x (w j)
  have a := sum_le_sum each
  rw [sum_add_distrib,sum_const,sum_const,card,nsmul_eq_mul,nsmul_eq_mul,mul_inv_cancel₀ pm.ne'] at a
  linarith [hu.bound i V]

theorem avoid (f : K →ₐ[ℚ] ℂ) (S : Finset ι) (z : ι → K)
    {m : ℕ} (hm : 0 < m) (v : ι → ℂ) (h : ∀ i ∈ S, Moves (v i) m) :
    ∃ g : K →ₐ[ℚ] ℂ, m * (S.filter fun i => g (z i) = v i).card ≤ 2*S.card := by
  obtain ⟨u,hu,flat⟩ := flat_mix f S z hm
  obtain ⟨g,hg⟩ := hu.pick S v
  refine ⟨g,?_⟩
  have a := sum_le_sum fun i hi => flat i hi _ (h i hi)
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_comm _ (2:ℝ)] at a
  exact_mod_cast (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) m)).trans a

#print axioms avoid
end Sampling
end Erdos657.Velocity.Flux
