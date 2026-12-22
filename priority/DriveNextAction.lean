import DriveNextField
import DriveNextProbe

/-!
# Derivations on a rescaled chart

The first coordinate at one site is fixed at one. A derivative that fixes
the selected lengths can then carry no infinitesimal rotation.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


variable {K : Subfield ℂ} {F : Type} [Field F] [Algebra K F] {S : Finset Λ}

private theorem centered_derivative (σ : F →ₐ[K] ℂ) (δ : Derivation K F F)
    {x : ι → ℂ} {y : ι → F} {a : ℂ} (h : ∀ i ∈ U, σ (y i) = a * x i)
    (cx : ∑ i ∈ U, x i = 0) : ∑ i ∈ U, σ (δ (y i)) / a = 0 := by
  have inj : Function.Injective σ := σ.injective
  have z : (∑ i ∈ U, y i) = 0 := by
    apply inj
    rw [map_zero,map_sum,sum_congr rfl h,← mul_sum,cx,mul_zero]
  rw [← sum_div,← map_sum,← map_sum,z,map_zero,map_zero,zero_div]

theorem coordinates_vanish (σ : F →ₐ[K] ℂ) (δ : Derivation K F F)
    (hX : Centered U X) (test : ExactProbes U d X S)
    (same : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, ∀ l ∈ U,
      d i j = d k l → distSq (X i) (X j) = distSq (X k) (X l))
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (anchor : ∀ i ∈ U, ∀ j ∈ U, d i j ∈ S → a * b * distSq (X i) (X j) ∈ K)
    {o : ι} (ho : o ∈ U) (h₀ : a * (X o).1 = 1)
    (Y : ι → F × F) (h₁ : ∀ i ∈ U, σ (Y i).1 = a * (X i).1)
    (h₂ : ∀ i ∈ U, σ (Y i).2 = b * (X i).2) :
    ∀ i ∈ U, δ (Y i).1 = 0 ∧ δ (Y i).2 = 0 := by
  have inj : Function.Injective σ := σ.injective
  let V := fun i => (σ (δ (Y i).1) / a, σ (δ (Y i).2) / b)
  have cent : Centered U V := ⟨centered_derivative σ δ h₁ hX.1,centered_derivative σ δ h₂ hX.2⟩
  have eq (i) (hi : i ∈ U) (j) (hj : j ∈ U) :
      σ (distSq (Y i) (Y j)) = a * b * distSq (X i) (X j) := by
    simp only [distSq,map_mul,map_sub,h₁ i hi,h₁ j hj,h₂ i hi,h₂ j hj]
    ring
  have dd (i) (hi : i ∈ U) (j) (hj : j ∈ U) :
      σ (δ (distSq (Y i) (Y j))) = a * b * variation X V i j := by
    simp only [V,variation,distSq,δ.leibniz,smul_eq_mul,map_add,map_mul,map_sub,
      h₁ i hi,h₁ j hj,h₂ i hi,h₂ j hj]
    field_simp
  have van (z : F) (hz : σ z ∈ K) : δ z = 0 := by
    have e : z = algebraMap K F ⟨σ z,hz⟩ := by
      apply inj
      rw [σ.commutes]
      rfl
    rw [e,δ.map_algebraMap]
  have hab := mul_ne_zero ha hb
  obtain ⟨c,r⟩ := test V cent (by
    intro i hi j hj k hk l hl e
    have u : distSq (Y i) (Y j) = distSq (Y k) (Y l) := by
      apply inj
      rw [eq _ hi _ hj,eq _ hk _ hl,same _ hi _ hj _ hk _ hl e]
    apply mul_left_cancel₀ hab
    rw [← dd _ hi _ hj,← dd _ hk _ hl,u]) (by
    intro i hi j hj h
    have z := van (distSq (Y i) (Y j)) (by rw [eq _ hi _ hj]; exact anchor _ hi _ hj h)
    apply mul_left_cancel₀ hab
    rw [← dd _ hi _ hj,z,map_zero,mul_zero])
  have zero : c = 0 := by
    have u := van (Y o).1 (by rw [h₁ _ ho,h₀]; exact K.one_mem)
    have eq₀ := (r o ho).1
    simp only [V,u,map_zero,zero_div] at eq₀
    exact (mul_eq_zero.mp eq₀.symm).resolve_right (by
      intro e
      rw [e,mul_zero] at h₀
      exact zero_ne_one h₀)
  intro i hi
  obtain ⟨t,s⟩ := r i hi
  simp only [V,zero,neg_zero,zero_mul] at t s
  exact ⟨σ.injective ((div_eq_zero_iff.mp t).resolve_right ha |>.trans (map_zero σ).symm),
    σ.injective ((div_eq_zero_iff.mp s).resolve_right hb |>.trans (map_zero σ).symm)⟩

#print axioms coordinates_vanish
end Erdos657.Velocity.Flux
