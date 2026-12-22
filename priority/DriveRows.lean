import DriveSparse

/-!
# Uniform row control on every regular chart
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {P A : Finset Core.Point} {o e : A} {S : Finset A} {α : ℝ}

def rowCap (R α κ : ℝ) :=
  max (512*R^2+1) (((32+4*α)*(8*R^2)+4)/(α*κ))

theorem rowCap_large (R α κ : ℝ) : 1 ≤ rowCap R α κ :=
  le_max_of_le_left (le_add_of_nonneg_left (by positivity))

theorem chart_control (hp : Reduction.Proper P) (sub : A ⊆ P) (he : e ≠ o)
    (hn : S.Nonempty) (ha : 0 < α) (hk : 0 < κ) {Y : A → Vec}
    (hx : Core.Normalized S R Y) (reg : Regular S (Core.array o e) Y α κ) :
    RowControl S (fun x y => Core.d x y) Y (rowCap R α κ) := by
  refine ⟨hn,rowCap_large _ _ _,fun _ h => (row_energy hx h).trans (le_max_left _ _),?_⟩
  intro W t hd i hi
  obtain ⟨J,hJ,hs,rich,hvar⟩ := reg i hi
  have row : RichRow S J (label (Core.array o e)) i α := by
    refine ⟨hi,hJ,?_,rich⟩
    intro x _ y _ eq
    exact Subtype.ext (Core.pin_inj hp (sub i.2) (sub x.2) (sub y.2)
      ((Core.split_eq he i x i y).mp eq))
  have cov : Coercive S J Y κ := by
    have h := coercive_of_variance (by positivity : 0 ≤ 2*κ) hs hvar
    rwa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  have hmid : midpoint Y Y = Y := by
    funext x
    apply Prod.ext <;> simp only [Rigidity.midpoint] <;> ring
  have hR := midpoint_diameter hx hx
  rw [hmid] at hR
  have small : Defect S (label (Core.array o e)) Y W t :=
    fun x x' y y' z z' w w' eq =>
      hd x x' y y' z z' w w' ((Core.split_eq he x y z w).mp eq)
  have a := derivative_bound row ha hR cov small
  have b : 0 ≤ meanEnergy S W :=
    div_nonneg (sum_nonneg fun _ _ => energy_nonneg _) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg b (sq_nonneg t)))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < α*κ)).mpr
  linarith only [a,b,mul_nonneg (by positivity : 0 ≤ (32+4*α)*(8*R^2)) (sq_nonneg t)]

#print axioms chart_control

end Erdos657.Velocity.Flux
