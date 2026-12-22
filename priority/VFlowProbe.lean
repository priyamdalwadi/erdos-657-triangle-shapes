import VFlowError

/-!
# The same sample works throughout a uniform neighborhood
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {Y Z W : ι → Vec} {S : Finset Λ} {A C α : ℝ}

def LocalTest (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec) (η : ℝ) (S : Finset Λ) : Prop :=
  ∀ Y : ι → Vec, (∀ i ∈ U, energy (Y i - X i) ≤ η) →
  ∀ V : ι → Vec, Centered U V → corr U (fun i => (X i).2) (fun i => (V i).2) = 0 →
    (∀ i ∈ U, ∀ j ∈ U, ∀ a ∈ U, ∀ b ∈ U, d i j = d a b →
      variation Y V i j = variation Y V a b) →
    (∀ i ∈ U, ∀ j ∈ U, d i j ∈ S → variation Y V i j = 0) →
    ∀ i ∈ U, V i = 0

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


private theorem avg_le (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 / s.card ≤ ∑ i ∈ s, ‖f i‖^2 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  apply (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h) : (0:ℝ) < s.card)).mpr
  rw [mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans cs

theorem local_probe (hn : U.Nonempty) (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (hc : 0 ≤ C) (size : (D.card : ℝ) ≤ C * U.card) (hk : 0 < κ)
    (labels : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D) (cov : Coercive U U X κ)
    (pos : 0 < k) (enough : 4*C^2*(32*R^2)^2 ≤ k * (κ/2)^2)
    (he : 0 ≤ η) (small : 64*C*η ≤ κ) :
    ∃ S ⊆ D, S.card ≤ k ∧ LocalTest U d X η S := by
  obtain ⟨S,hS,b,probe⟩ := probe_set hn hx pin symm hc size hk pos enough
  refine ⟨S,hS,b,?_⟩
  intro Y near W cent ortho same van
  apply vanish_of_mean hn
  by_contra! big
  let r := Real.sqrt (meanEnergy U W)
  let Z := rescale W r
  have one : meanEnergy U Z = 1 := rescale_unit big
  have n : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have tot : ∑ i ∈ U, energy (Z i) = U.card := (div_eq_one_iff_eq n.ne').mp one
  have orthoZ : corr U (fun i => (X i).2) (fun i => (Z i).2) = 0 := by
    unfold corr at ortho ⊢
    simp only [Z,rescale,← mul_div_assoc,← sum_div,ortho,zero_div]
  have act (i j : ι) : variation Y Z i j = variation Y W i j / r := by
    simp only [Z,rescale,variation,← sub_div,← mul_div_assoc,add_div]
  let t := 32 * η * U.card
  have err := class_error pin symm he near tot
  have upper := probe Z one t (by
    intro u hu
    refine (avg_le _ (fun p : ι × ι => variation X Z p.1 p.2)).trans ?_
    refine le_trans (le_of_eq ?_) (err u)
    apply sum_congr rfl
    intro p hp
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    rw [act,van _ h₁ _ h₂ (ep.symm ▸ hu),zero_div,sub_zero])
  have mid : edgeEnergy U (variation X Z) ≤ projectedEnergy U D d X Z + D.card * t := by
    have maps : Set.MapsTo (fun p : ι × ι => d p.1 p.2) (U ×ˢ U : Finset (ι × ι)) D := by
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp hp
      exact labels _ h₁ _ h₂
    have edges : edgeEnergy U (variation X Z) =
        ∑ u ∈ D, ∑ p ∈ fiber U d u, ‖variation X Z p.1 p.2‖^2 := by
      unfold fiber
      rw [sum_fiberwise_of_maps_to maps,sum_product]
      rfl
    rw [edges,projectedEnergy,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rcases (fiber U d u).eq_empty_or_nonempty with e|⟨q,hq⟩
    · simp [e,t]; positivity
    refine (constant_fit _ (fun p : ι × ι => variation X Z p.1 p.2)
      (variation Y Z q.1 q.2)).trans (add_le_add le_rfl ?_)
    refine le_trans (le_of_eq ?_) (err u)
    apply sum_congr rfl
    intro p hp
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨h₃,h₄⟩ := mem_product.mp hq
    rw [act,act,same _ h₁ _ h₂ _ h₃ _ h₄ (ep.trans eq.symm)]
  have lo := variation_coercive (X := X) ⟨hx.1,hx.2.1⟩ (rescale_centered cent r) cov orthoZ
  change 2*κ*U.card*(∑ i ∈ U, energy (Z i)) ≤ edgeEnergy U (variation X Z) at lo
  rw [tot] at lo
  have gap : 0 < κ * (U.card : ℝ)^2 := by positivity
  unfold t at mid upper
  linarith only [lo,mid,upper,gap,mul_le_mul_of_nonneg_right small (sq_nonneg (U.card : ℝ)),
    mul_le_mul_of_nonneg_right size (show 0 ≤ η * U.card by positivity)]

#print axioms local_probe
end Erdos657.Velocity.Flux
