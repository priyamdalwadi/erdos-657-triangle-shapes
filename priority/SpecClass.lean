import SpecFrame

/-!
# Bessel bound for the sum of variations in one class

A class is a matching in the ordered square. Summing the energies
at either endpoint therefore costs at most the energy on the chart.
-/

noncomputable section
namespace Erdos657.Velocity
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ J : Type*} {U : Finset ι} {I : Finset J} {d : ι → ι → Λ}
  {X W : ι → Vec} {V : J → ι → Vec} {R κ τ : ℝ}


def classSum (U : Finset ι) (d : ι → ι → Λ) (r : Λ) (X W : ι → Vec) : ℂ :=
  ∑ p ∈ fiber U d r, variation X W p.1 p.2

theorem classSum_superpose (U : Finset ι) (d : ι → ι → Λ) (r : Λ) (X : ι → Vec)
    (I : Finset J) (V : J → ι → Vec) (a : J → ℂ) :
    classSum U d r X (superpose I V a) = ∑ i ∈ I, a i * classSum U d r X (V i) := by
  simp only [classSum,superpose,variation,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
  ring

private theorem variation_local (hx : Core.Normalized U R X)
    (W : ι → Vec) {x y : ι} (h : x ∈ U) (k : y ∈ U) :
    ‖variation X W x y‖^2 ≤ 16 * R^2 * (energy (W x) + energy (W y)) := by
  obtain ⟨a,b⟩ := hx.2.2.2.2 x h
  obtain ⟨c,e⟩ := hx.2.2.2.2 y k
  have le : ‖variation X W x y‖ ≤ (R+R)*‖(W x).2-(W y).2‖ + (R+R)*‖(W x).1-(W y).1‖ := by
    unfold variation
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add a c)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add b e)) (norm_nonneg _))
  calc
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) le 2
    _ ≤ 8 * R^2 * energy (W x-W y) := by
      simp only [energy,Prod.fst_sub,Prod.snd_sub]
      linarith only [sq_nonneg ((R+R)*‖(W x).2-(W y).2‖ - (R+R)*‖(W x).1-(W y).1‖)]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (energy_sub (W x) (W y)) (sq_nonneg R)]

private theorem endpoint_energy {S : Finset (ι × ι)} {p : ι × ι → ι}
    (sub : ∀ e ∈ S, p e ∈ U) (inj : Set.InjOn p S) (W : ι → Vec) :
    (∑ e ∈ S, energy (W (p e))) ≤ ∑ x ∈ U, energy (W x) := by
  have small : S.image p ⊆ U := image_subset_iff.mpr sub
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x => energy (W x)) small
    (fun _ _ _ => energy_nonneg _)
  rwa [sum_image inj] at h

theorem classSum_bound (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (r : Λ) (W : ι → Vec) :
    ‖classSum U d r X W‖^2 ≤
      (32 * R^2 * (fiber U d r).card) * (∑ x ∈ U, energy (W x)) := by
  let S := fiber U d r
  have first (p : ι × ι) (hp : p ∈ S) : p.1 ∈ U := (mem_product.mp (mem_filter.mp hp).1).1
  have second (p : ι × ι) (hp : p ∈ S) : p.2 ∈ U := (mem_product.mp (mem_filter.mp hp).1).2
  have inj : Set.InjOn (fun p : ι × ι => p.1) S := by
    intro p hp q hq he
    refine Prod.ext he (pin _ (first _ hp) (second _ hp) (second _ hq) ?_)
    change p.1 = q.1 at he
    rw [(mem_filter.mp hp).2,he,(mem_filter.mp hq).2]
  have inj' : Set.InjOn (fun p : ι × ι => p.2) S := by
    intro p hp q hq he
    refine Prod.ext (pin _ (second _ hp) (first _ hp) (first _ hq) ?_) he
    change p.2 = q.2 at he
    rw [symm _ (second _ hp) _ (first _ hp),symm _ (second _ hp) _ (first _ hq),
      (mem_filter.mp hp).2,he,(mem_filter.mp hq).2]
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun p => ‖variation X W p.1 p.2‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have ep := add_le_add (endpoint_energy first inj W) (endpoint_energy second inj' W)
  calc
    _ ≤ (∑ p ∈ S, ‖variation X W p.1 p.2‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := cs
    _ ≤ S.card * ∑ p ∈ S, 16 * R^2 * (energy (W p.1) + energy (W p.2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun p hp =>
        variation_local hx W (first _ hp) (second _ hp)) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      change _ ≤ 32 * R^2 * S.card * _
      linarith only [mul_le_mul_of_nonneg_left ep (show 0 ≤ (S.card : ℝ)*R^2 by positivity)]

theorem VelocityFrame.class_bessel (h : VelocityFrame U I V) (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (r : Λ) :
    (∑ i ∈ I, ‖classSum U d r X (V i)‖^2) ≤
      32 * R^2 * (fiber U d r).card * U.card :=
  h.bessel (classSum U d r X) (classSum_superpose U d r X I V)
    (by positivity) (classSum_bound hx pin symm r)

#print axioms VelocityFrame.class_bessel

end Erdos657.Velocity
