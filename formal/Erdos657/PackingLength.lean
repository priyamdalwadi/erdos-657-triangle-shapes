import Erdos657.PackingExtraction

/-!
# Cancellation against functions of the length label

If the labels in each row are distinct, summing a bounded test over a
single label preserves its bound. This gives a particularly direct finite
form of the one-slot averaging estimate.
-/
namespace Erdos657.Packing
open Finset Derivative
open scoped Classical ComplexConjugate
noncomputable section

variable {ι J Λ : Type*}

def bil (U : Finset ι) (f g : ι → ℂ) (F : ι → ι → ℂ) : ℂ :=
  ∑ x ∈ U, ∑ y ∈ U, f x * g y * conj (F x y)

def pickLabel (U : Finset ι) (d : ι → ι → Λ) (g : ι → ℂ) (r : Λ) (x : ι) :=
  ∑ y ∈ U, if d x y = r then g y else 0

theorem pick_bound {U : Finset ι} {d : ι → ι → Λ} {g : ι → ℂ} {R : ℝ}
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (hR : 0 ≤ R) (hg : ∀ y ∈ U, ‖g y‖ ≤ R)
    (r : Λ) (x : ι) (hx : x ∈ U) : ‖pickLabel U d g r x‖ ≤ R := by
  unfold pickLabel
  by_cases h : ∃ y ∈ U, d x y = r
  · obtain ⟨y,hy,hr⟩ := h
    rw [sum_eq_single_of_mem y hy, if_pos hr]
    · exact hg y hy
    intro z hz hne
    exact if_neg fun e => hne (pin x hx hz hy (e.trans hr.symm))
  push Not at h
  rw [sum_eq_zero fun y hy => if_neg (h y hy), norm_zero]
  exact hR

theorem bil_labels {U : Finset ι} {D : Finset Λ} {d : ι → ι → Λ}
    (hd : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D) (f g : ι → ℂ) (w : Λ → ℂ) :
    bil U f g (fun x y => w (d x y)) =
      ∑ r ∈ D, test U (pickLabel U d g r) f * conj (w r) := by
  simp only [bil, test, pickLabel, sum_mul]
  rw [sum_comm (s := D)]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm (s := D)]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_eq_single_of_mem (d x y) (hd x hx y hy), if_pos rfl]
  · ring
  intro r _ hr
  simp [Ne.symm hr]

theorem label_sq {U : Finset ι} {D : Finset Λ} {d : ι → ι → Λ}
    (hd : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D) (pin : ∀ x ∈ U, Set.InjOn (d x) U)
    {g : ι → ℂ} {R L : ℝ} (hR : 0 ≤ R) (hg : ∀ y ∈ U, ‖g y‖ ≤ R)
    (I : Finset J) (u : J → ι → ℂ) (w : J → Λ → ℂ) (hw : ∀ i ∈ I, ∀ r ∈ D, ‖w i r‖ ≤ L) :
    (∑ i ∈ I, ‖bil U (u i) g (fun x y => w i (d x y))‖) ^ 2 ≤
      (D.card * (R ^ 2 * mass U I u)) * (I.card * (D.card * L ^ 2)) := by
  let H := pickLabel U d g
  have hh : (∑ i ∈ I, ∑ r ∈ D, ‖test U (H r) (u i)‖ ^ 2) ≤
      D.card * (R ^ 2 * mass U I u) := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun r _ => test_bound I u U (H r) (pick_bound pin hR hg r)
  have hl : (∑ i ∈ I, ∑ r ∈ D, ‖w i r‖ ^ 2) ≤ I.card * (D.card * L ^ 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun r hr => pow_le_pow_left₀ (norm_nonneg _) (hw i hi r hr) _
  have cs := sum_mul_sq_le_sq_mul_sq (I ×ˢ D)
    (fun p => ‖test U (H p.2) (u p.1)‖) (fun p => ‖w p.1 p.2‖)
  simp only [sum_product] at cs
  refine le_trans ?_ (cs.trans (mul_le_mul hh hl (by positivity) (by unfold mass; positivity)))
  refine pow_le_pow_left₀ (by positivity) (sum_le_sum fun i _ => ?_) _
  rw [bil_labels hd]
  simpa only [norm_mul, RCLike.norm_conj, H] using
    norm_sum_le D (fun r => test U (H r) (u i) * conj (w i r))

end
end Erdos657.Packing
