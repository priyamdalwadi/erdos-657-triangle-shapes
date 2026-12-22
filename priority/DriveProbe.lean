import DriveMatrix

/-!
# A bounded set of class measurements for all approximate modes
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {C θ : ℝ}

theorem probe_set (hn : U.Nonempty) (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (hc : 0 ≤ C) (size : (D.card : ℝ) ≤ C * U.card) (hk : 0 < κ)
    (pos : 0 < k) (enough : 4*C^2*(32*R^2)^2 ≤ k * (κ/2)^2) :
    ∃ S ⊆ D, S.card ≤ k ∧ ∀ V : ι → Vec, meanEnergy U V = 1 → ∀ t : ℝ,
      (∀ r ∈ S, ‖classSum U d r X V‖^2 / (fiber U d r).card ≤ t) →
      projectedEnergy U D d X V ≤ D.card * t + (κ/2)*(U.card : ℝ)^2 := by
  obtain ⟨S,h,c,a⟩ := sample_uniform hc (Nat.cast_nonneg U.card)
    (sq_nonneg (32*R^2)) (half_pos hk) size (fun r _ => matrix_bound hx pin symm r)
    k pos enough
  refine ⟨S,h,c,?_⟩
  intro V hv t h
  have sz : sizeSq (both U ×ˢ both U) (outer (flat V)) ≤ (U.card : ℝ)^2 := by
    rw [outer_size,flat_power,power,(div_eq_one_iff_eq
      (Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne' : (U.card : ℝ) ≠ 0)).mp hv]
  have z := a _ t sz
  simp only [matrix_eval] at z
  exact z h

theorem probe_detect (hn : U.Nonempty) (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (hc : 0 ≤ C) (size : (D.card : ℝ) ≤ C * U.card) (hk : 0 < κ)
    (labels : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D) (cov : Coercive U U X κ)
    (pos : 0 < k) (enough : 4*C^2*(32*R^2)^2 ≤ k * (κ/2)^2)
    (he : 0 < η) (budget : C*η ≤ κ/2) :
    ∃ S ⊆ D, S.card ≤ k ∧ ∀ (V : ι → Vec) (τ : ℝ), Centered U V →
      Orthogonal U X V → meanEnergy U V = 1 → τ^2 ≤ κ → Defect U d X V τ →
      ∃ r ∈ S, η * U.card < ‖classSum U d r X V‖^2 / (fiber U d r).card := by
  obtain ⟨S,h,c,a⟩ := probe_set hn hx pin symm hc size hk pos enough
  refine ⟨S,h,c,?_⟩
  intro V τ cent ortho one ht sv
  by_contra! fail
  have n : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have lo := variation_coercive (X := X) ⟨hx.1,hx.2.1⟩ cent cov ortho.2
  rw [(div_eq_one_iff_eq n.ne').mp one] at lo
  have mid := energy_le_projected labels sv
  have hi := a V one _ fail
  have gap : 0 < κ * (U.card : ℝ)^2 := by positivity
  linarith only [lo,mid,hi,gap,mul_le_mul_of_nonneg_right ht (sq_nonneg (U.card : ℝ)),
    mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ η * U.card),
    mul_le_mul_of_nonneg_right budget (sq_nonneg (U.card : ℝ))]

theorem signal_rich (hn : U.Nonempty) (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (rare : ∀ r, ((fiber U d r).card : ℝ) ≤ θ * U.card →
      ∃ G, Steps U d X (load U d X r) U.card G ∧
        power U G ≤ (η/4) * (fiber U d r).card)
    (cent : Centered U V) (ortho : Orthogonal U X V) (one : meanEnergy U V = 1)
    (ht : 128 * R^2 * τ^2 ≤ η) (sv : Defect U d X V τ)
    (he : 0 < η) {r : Λ}
    (signal : η * U.card < ‖classSum U d r X V‖^2 / (fiber U d r).card) :
    θ * U.card < (fiber U d r).card := by
  by_contra! small
  obtain ⟨G,s,a⟩ := rare _ small
  have h := s.bound hn cent ortho one sv
  rw [eval_load] at h
  have n : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have p : 0 < ((fiber U d r).card : ℝ) := by
    rcases (fiber U d r).eq_empty_or_nonempty with eq|pos
    · rw [eq,card_empty,Nat.cast_zero,div_zero] at signal
      exact (not_lt_of_ge (by positivity) signal).elim
    exact Nat.cast_pos.mpr (card_pos.mpr pos)
  have b := load_bound hx pin symm r
  linarith only [(lt_div_iff₀ p).mp signal,h,
    mul_le_mul_of_nonneg_left a n.le,
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*τ^2*U.card),
    mul_le_mul_of_nonneg_right ht (mul_nonneg n.le p.le)]

#print axioms probe_detect
#print axioms signal_rich

end Erdos657.Velocity.Flux
