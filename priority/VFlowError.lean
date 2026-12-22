import DriveNextVelocity

/-!
# Perturbing a class test in its position variable

The estimates are uniform over unit velocities, including those with
no a priori pointwise bound.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {Y Z W : ι → Vec} {S : Finset Λ} {A C α : ℝ}


theorem constant_fit (s : Finset ι) (f : ι → ℂ) (c : ℂ) :
    (∑ x ∈ s, ‖f x‖^2) ≤ ‖∑ x ∈ s, f x‖^2 / s.card + ∑ x ∈ s, ‖f x - c‖^2 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  have n : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
  have e : ∑ x ∈ s, ‖f x - c‖^2 =
      (∑ x ∈ s, ‖f x‖^2) + s.card * ‖c‖^2 - 2 * ((∑ x ∈ s, f x)*conj c).re := by
    simp only [Complex.sq_norm,Complex.normSq_sub,sum_sub_distrib,sum_add_distrib,
      sum_const,nsmul_eq_mul,← mul_sum,← Complex.re_sum,← sum_mul]
  have t := sq_nonneg ‖(∑ x ∈ s, f x) - s.card * c‖
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,norm_mul,
    Complex.norm_natCast,map_mul,map_natCast,mul_left_comm,← Complex.ofReal_natCast,
    Complex.re_ofReal_mul] at t
  rw [e,← sub_le_iff_le_add,le_div_iff₀ n]
  linarith only [t]

private theorem endpoints {s : Finset (ι × ι)} {p : ι × ι → ι}
    (sub : ∀ e ∈ s, p e ∈ U) (inj : Set.InjOn p s) (V : ι → Vec) :
    (∑ e ∈ s, energy (V (p e))) ≤ ∑ x ∈ U, energy (V x) := by
  have small : s.image p ⊆ U := image_subset_iff.mpr sub
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x => energy (V x)) small
    (fun _ _ _ => energy_nonneg _)
  rwa [sum_image inj] at h

theorem class_error (pin : ∀ x ∈ U, Set.InjOn (d x) U)
    (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (he : 0 ≤ η) (near : ∀ x ∈ U, energy (Y x - X x) ≤ η)
    (one : ∑ i ∈ U, energy (V i) = U.card) (r : Λ) :
    ∑ p ∈ fiber U d r, ‖variation X V p.1 p.2 - variation Y V p.1 p.2‖^2 ≤
      32 * η * U.card := by
  let s := fiber U d r
  have first (p : ι × ι) (hp : p ∈ s) : p.1 ∈ U := (mem_product.mp (mem_filter.mp hp).1).1
  have second (p : ι × ι) (hp : p ∈ s) : p.2 ∈ U := (mem_product.mp (mem_filter.mp hp).1).2
  have inj : Set.InjOn (fun p : ι × ι => p.1) s := by
    intro p hp q hq eq
    refine Prod.ext eq (pin _ (first _ hp) (second _ hp) (second _ hq) ?_)
    change p.1 = q.1 at eq
    rw [(mem_filter.mp hp).2,eq,(mem_filter.mp hq).2]
  have inj' : Set.InjOn (fun p : ι × ι => p.2) s := by
    intro p hp q hq eq
    refine Prod.ext (pin _ (second _ hp) (first _ hp) (first _ hq) ?_) eq
    change p.2 = q.2 at eq
    rw [symm _ (second _ hp) _ (first _ hp),symm _ (second _ hp) _ (first _ hq),
      (mem_filter.mp hp).2,eq,(mem_filter.mp hq).2]
  have ep := add_le_add (endpoints first inj V) (endpoints second inj' V)
  rw [one] at ep
  calc
    _ ≤ ∑ p ∈ s, 16 * η * (energy (V p.1) + energy (V p.2)) := by
      apply sum_le_sum
      intro p hp
      let u := (Y p.2 - X p.2) - (Y p.1 - X p.1)
      have eq : variation X V p.1 p.2 - variation Y V p.1 p.2 = polar u (V p.1 - V p.2) := by
        simp only [variation,u,polar,Prod.fst_sub,Prod.snd_sub]
        ring
      have hu : energy u ≤ 4 * η :=
        (energy_sub _ _).trans (by linarith only [near _ (first p hp),near _ (second p hp)])
      rw [eq]
      refine (polar_bound _ _).trans ?_
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
        (energy_sub _ _) (energy_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      linarith only [mul_le_mul_of_nonneg_left ep he]

#print axioms class_error
#print axioms constant_fit
end Erdos657.Velocity.Flux
