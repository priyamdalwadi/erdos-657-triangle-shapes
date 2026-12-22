import DriveStable

/-!
# Bounded tests for exact variations modulo a single infinitesimal rotation
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


def ExactProbes (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec) (S : Finset Λ) : Prop :=
  ∀ V : ι → Vec, Centered U V →
    (∀ i ∈ U, ∀ j ∈ U, ∀ a ∈ U, ∀ b ∈ U, d i j = d a b →
      variation X V i j = variation X V a b) →
    (∀ i ∈ U, ∀ j ∈ U, d i j ∈ S → variation X V i j = 0) →
    ∃ c : ℂ, ∀ i ∈ U, (V i).1 = c * (X i).1 ∧ (V i).2 = -c * (X i).2

private theorem vanish_of_mean (hn : U.Nonempty) (h : meanEnergy U V ≤ 0) :
    ∀ i ∈ U, V i = 0 := by
  have hs : (∑ i ∈ U, energy (V i)) ≤ 0 :=
    by simpa using (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn) : (0:ℝ) < U.card)).mp h
  intro i hi
  have he := (single_le_sum (f := fun i => energy (V i))
    (fun i _ => energy_nonneg _) hi).trans hs
  unfold energy at he
  apply Prod.ext
  · exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(V i).2‖])
  · exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(V i).1‖])

theorem exact_probes {C : ℝ} (hn : U.Nonempty) (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (hc : 0 ≤ C) (size : (D.card : ℝ) ≤ C * U.card) (hk : 0 < κ)
    (labels : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D) (cov : Coercive U U X κ)
    (pos : 0 < k) (enough : 4*C^2*(32*R^2)^2 ≤ k * (κ/2)^2) :
    ∃ S ⊆ D, S.card ≤ k ∧ ExactProbes U d X S := by
  obtain ⟨S,hS,b,probe⟩ := probe_set hn hx pin symm hc size hk pos enough
  refine ⟨S,hS,b,?_⟩
  intro V cent same van
  let c := (projection U X V).2
  let W := remainder X V (-c,c)
  have ortho : corr U (fun i => (X i).2) (fun i => (W i).2) = 0 :=
    (remainder_orthogonal hn hx V).2
  have zero : ∀ i ∈ U, W i = 0 := by
    apply vanish_of_mean hn
    by_contra! big
    let r := Real.sqrt (meanEnergy U W)
    let Z := rescale W r
    have one : meanEnergy U Z = 1 := rescale_unit big
    have centZ : Centered U Z := rescale_centered (remainder_centered hx cent _) _
    have orthoZ : corr U (fun i => (X i).2) (fun i => (Z i).2) = 0 := by
      unfold corr at ortho ⊢
      simp only [Z,rescale,← mul_div_assoc,← sum_div,ortho,zero_div]
    have act (i j : ι) : variation X Z i j = -variation X V i j / r := by
      have e : variation X W i j = -variation X V i j := by
        simp only [W,remainder,rotate,Prod.fst_sub,Prod.snd_sub,variation]
        ring
      rw [← e]
      simp only [Z,rescale,variation,← sub_div,← mul_div_assoc,add_div]
    have sv : Defect U d X Z 0 := by
      intro i hi j hj a ha b hb e
      rw [act,act,same _ hi _ hj _ ha _ hb e,sub_self,norm_zero]
    have hi := probe Z one 0 (by
      intro t ht
      have z : classSum U d t X Z = 0 := by
        apply sum_eq_zero
        intro p hp
        obtain ⟨hp,ep⟩ := mem_filter.mp hp
        obtain ⟨h₁,h₂⟩ := mem_product.mp hp
        rw [act,van _ h₁ _ h₂ (ep.symm ▸ ht),neg_zero,zero_div]
      simp [z])
    have n : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
    have lo := variation_coercive (X := X) ⟨hx.1,hx.2.1⟩ centZ cov orthoZ
    rw [(div_eq_one_iff_eq n.ne').mp one] at lo
    have mid := energy_le_projected labels sv
    have gap : 0 < κ * (U.card : ℝ)^2 := by positivity
    linarith only [lo,mid,hi,gap]
  refine ⟨-c,fun i hi => ?_⟩
  have eq := sub_eq_zero.mp (zero i hi : rotate (-c,c) X i - V i = 0)
  rw [← eq,neg_neg]
  exact ⟨rfl,rfl⟩

#print axioms exact_probes
end Erdos657.Velocity.Flux
