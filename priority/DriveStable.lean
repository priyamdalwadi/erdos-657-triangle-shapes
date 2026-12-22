import DriveAvoid

/-!
# Quantitative recovery from finitely many pinned increments
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


theorem stable_chart_tests (C : ℕ) (R α κ : ℝ) (ha : 0 < α) (hk : 0 < κ) :
    ∃ (k : ℕ) (θ μ ε : ℝ), 0 < θ ∧ 0 < μ ∧ 0 < ε ∧
    ∀ P : Finset Core.Point, Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → ∀ X : G → Vec,
    Core.Normalized U R X → Regular U (Core.array o e) X α κ →
    ∀ W : Finset G, 2 * (W.card : ℝ) ≤ θ * U.card →
    ∃ E ⊆ (U \ W) ×ˢ (U \ W), E.card ≤ k ∧
      ∀ (V : G → Vec) (t : ℝ), 0 ≤ t → Centered U V → Orthogonal U X V →
        Defect U (label (Core.array o e)) X V (ε*t) →
        (∀ p ∈ E, ‖variation X V p.1 p.2‖ ≤ μ*t) →
        meanEnergy U V ≤ t^2 := by
  obtain ⟨k,θ,μ,ε,hθ,hμ,hε,get⟩ := chart_tests C R α κ ha hk
  refine ⟨k,θ,μ,ε,hθ,hμ,hε,?_⟩
  intro P hp hd G sub big o e he U size X hx reg W hw
  obtain ⟨E,hE,c,sense⟩ := get P hp hd G sub big o e he U size X hx reg W hw
  refine ⟨E,hE,c,?_⟩
  intro V t ht cent orth sv readout
  by_contra! bad
  let r := Real.sqrt (meanEnergy U V)
  have pos : 0 < meanEnergy U V := (sq_nonneg t).trans_lt bad
  have hr : 0 < r := Real.sqrt_pos.mpr pos
  have le : t ≤ r := (Real.le_sqrt ht pos.le).mpr bad.le
  have eq (x y : G) : variation X (rescale V r) x y = variation X V x y / r := by
    simp only [variation,rescale,← sub_div,← mul_div_assoc,add_div]
  have small : Defect U (label (Core.array o e)) X (rescale V r) ε := by
    intro i hi j hj a ha b hb h
    rw [eq,eq,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (div_le_iff₀ hr).mpr ((sv i hi j hj a ha b hb h).trans
      (mul_le_mul_of_nonneg_left le hε.le))
  obtain ⟨p,hp,det⟩ := sense _ (rescale_centered cent r) (rescale_orthogonal orth r)
    (rescale_unit pos) small
  rw [eq,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le] at det
  exact (not_le_of_gt det) ((div_le_iff₀ hr).mpr
    ((readout p hp).trans (mul_le_mul_of_nonneg_left le hμ.le)))

#print axioms stable_chart_tests

end Erdos657.Velocity.Flux
