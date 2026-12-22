import Erdos657.VelocityEnergy

/-!
# A scalar four-point criterion for rigidity

Write D for the squared distance on the split plane. A scalar function F
of D assigns one complex number to each distance class. A four-point test
uses an affine dependence among four sites. The test is the quadratic
form with matrix F(D) evaluated at the dependence coefficients, with
no complex conjugation.

The open estimate `StressGap` asks if uniformly small tests imply small
mean squared distance to cD for some scalar c. The reduction to this
estimate uses no limiting measures or velocity bounds.
-/

namespace Erdos657.Velocity
open Finset Derivative Rigidity Perturb
open scoped Classical
noncomputable section

variable {ι : Type*} {U : Finset ι} {X V : ι → Vec} {τ κ : ℝ}

def Dependency (X : ι → Vec) (p : Fin 4 → ι) (a : Fin 4 → ℂ) : Prop :=
  ∑ i, a i = 0 ∧ (∑ i, a i * (X (p i)).1) = 0 ∧ (∑ i, a i * (X (p i)).2) = 0

def stress (A : ι → ι → ℂ) (p : Fin 4 → ι) (a : Fin 4 → ℂ) : ℂ :=
  ∑ i, ∑ j, a i * a j * A (p i) (p j)

def SmallStress (U : Finset ι) (X : ι → Vec) (A : ι → ι → ℂ) (τ : ℝ) : Prop :=
  ∀ (p : Fin 4 → ι), (∀ i, p i ∈ U) → ∀ a, Dependency X p a →
    ‖stress A p a‖ ≤ τ * (∑ i, ‖a i‖) ^ 2

private theorem scalar_zero {a x : Fin 4 → ℂ} (ha : ∑ i, a i = 0)
    (hx : ∑ i, a i * x i = 0) (v : Fin 4 → ℂ) :
    ∑ i, ∑ j, a i * a j * ((x i - x j) * (v i - v j)) = 0 := by
  have he (i j : Fin 4) :
      a i * a j * ((x i - x j) * (v i - v j)) =
        (a i * x i * v i) * a j - (a i * x i) * (a j * v j) -
          (a i * v i) * (a j * x j) + a i * (a j * x j * v j) := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ha, hx,
    mul_zero, zero_mul, sub_zero, add_zero, sum_const_zero]

theorem stress_zero {p : Fin 4 → ι} {a : Fin 4 → ℂ} (h : Dependency X p a)
    (V : ι → Vec) : stress (variation X V) p a = 0 := by
  simp only [stress, variation, mul_add, sum_add_distrib]
  exact (congrArg₂ (· + ·) (scalar_zero h.1 h.2.1 (fun i => (V (p i)).2))
    (scalar_zero h.1 h.2.2 (fun i => (V (p i)).1))).trans (add_zero _)

/-- Uniform perturbation of any edge variation, tested on a quadruple.
The same error works after normalizing the coefficients in ℓ¹. -/
theorem small_stress {A : ι → ι → ℂ}
    (h : ∀ i ∈ U, ∀ j ∈ U, ‖variation X V i j - A i j‖ ≤ τ) :
    SmallStress U X A τ := by
  intro p hp a ha
  have he : stress A p a = ∑ i, ∑ j, a i * a j *
      (A (p i) (p j) - variation X V (p i) (p j)) := by
    simp only [mul_sub, sum_sub_distrib]
    change _ = stress A p a - stress (variation X V) p a
    rw [stress_zero ha V, sub_zero]
  rw [he]
  calc
    _ ≤ ∑ i, ∑ j, ‖a i‖ * ‖a j‖ * τ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
      rw [norm_mul, norm_mul, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (h _ (hp i) _ (hp j)) (by positivity)
    _ = _ := by rw [sq, mul_comm τ]; simp only [← sum_mul, ← mul_sum]

section Classes

private theorem not_constant {x : ι → ℂ} (hn : U.Nonempty)
    (hm : (∑ i ∈ U, x i) = 0) (hu : (∑ i ∈ U, ‖x i‖ ^ 2) = U.card)
    (b : ℂ) (h : ∀ i, x i = b) : False := by
  have hc := (Nat.cast_ne_zero (R := ℂ)).mpr (card_pos.mpr hn).ne'
  simp only [h, sum_const, nsmul_eq_mul] at hm
  have hb := (mul_eq_zero.mp hm).resolve_left hc
  have hr : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  simp only [h, hb, norm_zero, zero_pow (two_ne_zero), sum_const_zero] at hu
  exact hr.ne hu

/-- Normalizing the two coordinates preserves the full distance partition. -/
theorem row_partition {Q : ι → Core.Point} {f : Core.Image Q} {s t : Vec} {R : ℝ}
    (hn : U.Nonempty) (hx : Core.Normalized U R (Core.row Q f s t))
    (i j k l : ι) :
    lengthSq (Core.row Q f s t) i j = lengthSq (Core.row Q f s t) k l ↔
      label Q i j = label Q k l := by
  have hs : s.1 * s.2 ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with h | h
    · refine not_constant hn hx.1 hx.2.2.1 t.1 (fun i => ?_)
      simp [Core.row, Rigidity.normalize, h]
    · refine not_constant hn hx.2.1 hx.2.2.2.1 t.2 (fun i => ?_)
      simp [Core.row, Rigidity.normalize, h]
  simp only [lengthSq, Core.row, Function.comp_apply, distSq_normalize,
    mul_right_inj' hs, label]
  exact f.injective.eq_iff

/-- Pick one representative per squared length. The choice does not
affect the uniform bound, and the value at zero can be fixed to zero. -/
theorem class_weights (hd : Defect U (lengthSq X) X V τ) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧
      ∀ i ∈ U, ∀ j ∈ U, ‖variation X V i j - F (lengthSq X i j)‖ ≤ τ := by
  let E (r : ℂ) (p : ι × ι) : Prop := p.1 ∈ U ∧ p.2 ∈ U ∧ lengthSq X p.1 p.2 = r
  let F (r : ℂ) : ℂ :=
    if h : ∃ p, E r p then variation X V h.choose.1 h.choose.2 else 0
  refine ⟨fun r => if r = 0 then 0 else F r, if_pos rfl, ?_⟩
  intro i hi j hj
  dsimp only
  by_cases h : lengthSq X i j = 0
  · rw [if_pos h]
    have he : lengthSq X i j = lengthSq X i i := by rw [h]; simp [lengthSq, distSq]
    simpa only [variation, sub_self, zero_mul, add_zero] using hd i hi j hj i hi i hi he
  · rw [if_neg h]
    have hex : ∃ p, E (lengthSq X i j) p := ⟨(i, j), hi, hj, rfl⟩
    unfold F
    rw [dif_pos hex]
    exact hd i hi j hj _ hex.choose_spec.1 _ hex.choose_spec.2.1 hex.choose_spec.2.2.symm

end Classes

/-- Only scalar functions of squared lengths are tested. The weights may
be arbitrary on distinct classes. No approximate embeddings or velocities
occur in this condition. -/
def ScalarEstimate (U : Finset ι) (X : ι → Vec) (κ τ : ℝ) : Prop :=
  ∀ F : ℂ → ℂ, F 0 = 0 → SmallStress U X (fun i j => F (lengthSq X i j)) τ →
    ∃ c : ℂ, edgeEnergy U (fun i j => F (lengthSq X i j) - c * lengthSq X i j) ≤
      κ / 4 * (U.card : ℝ) ^ 2

private theorem error_bound {A B D : ι → ι → ℂ}
    (h : ∀ i ∈ U, ∀ j ∈ U, ‖A i j - B i j‖ ≤ τ) :
    edgeEnergy U (A - D) ≤
      2 * τ ^ 2 * (U.card : ℝ) ^ 2 + 2 * edgeEnergy U (B - D) := by
  calc
    _ ≤ ∑ i ∈ U, ∑ j ∈ U, (2 * τ ^ 2 + 2 * ‖B i j - D i j‖ ^ 2) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      simp only [Pi.sub_apply]
      have ht := (norm_sub_le (A i j - B i j) (D i j - B i j))
      rw [sub_sub_sub_cancel_right, norm_sub_rev (D i j)] at ht
      have hh := pow_le_pow_left₀ (norm_nonneg _) (ht.trans (add_le_add (h i hi j hj) le_rfl)) 2
      linarith only [hh, sq_nonneg (τ - ‖B i j - D i j‖)]
    _ = _ := by
      simp only [edgeEnergy, Pi.sub_apply, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      ring

/-- The finite implication applies to any nonempty array with a covariance
lower bound, whether or not it comes from a plane realization. -/
theorem rigidity_of_scalar_estimate (hκ : 0 < κ) (ht : τ ^ 2 ≤ κ / 4)
    (hc : Coercive U U X κ) (hx : Centered U X) (hv : Centered U V)
    (ho : Orthogonal U X V) (hu : meanEnergy U V = 1)
    (hs : ScalarEstimate U X κ τ) : ¬ Defect U (lengthSq X) X V τ := by
  intro hd
  have hn : (U.card : ℝ) ≠ 0 := by
    intro h
    rw [meanEnergy, h, div_zero] at hu
    exact zero_ne_one hu
  obtain ⟨F, hF, hclose⟩ := class_weights hd
  obtain ⟨c, hcl⟩ := hs F hF (small_stress hclose)
  have hlo := distance_from_scaling hκ hx hv hc ho c
  rw [(div_eq_one_iff_eq hn).mp hu] at hlo
  have hup := error_bound (A := variation X V) (B := fun i j => F (lengthSq X i j))
    (D := fun i j => c * lengthSq X i j) hclose
  simp only [Pi.sub_def] at hup
  have hn' : 0 < κ * (U.card : ℝ) ^ 2 := by positivity
  linarith only [hlo, hup, hcl, hn', mul_le_mul_of_nonneg_right ht (sq_nonneg (U.card : ℝ))]

/-- The uniform scalar four-point estimate sought on the regular charts. -/
def StressGap : Prop :=
  ∀ C : ℕ, ∀ R α κ : ℝ, 0 < α → 0 < κ → ∃ n₀ : ℕ, ∃ τ : ℝ, 0 < τ ∧
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → 2 * Uᶜ.card < Selection.cutoff C P.card →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec),
    let X := Core.row Q f s t
    Core.Normalized U R X → Regular U Q X α κ → ScalarEstimate U X κ τ

theorem velocity_of_stress (h : StressGap) : VelocityRigidity := by
  intro C R α κ hα hκ
  obtain ⟨n₀, τ, hτ, hs⟩ := h C R α κ hα hκ
  let δ := min τ (Real.sqrt (κ / 4))
  have hδ : 0 < δ := by unfold δ; positivity
  have hle : δ ≤ τ := min_le_left _ _
  have ht : δ ^ 2 ≤ κ / 4 := by
    refine (pow_le_pow_left₀ hδ.le (min_le_right τ (Real.sqrt (κ / 4))) 2).trans_eq ?_
    exact Real.sq_sqrt (by positivity)
  refine ⟨n₀, δ, hδ, ?_⟩
  intro P hn hp hd G hG hl hr o e he U hsize hcut Q f s t V X hx hreg hv ho hu hdef
  have hne : U.Nonempty := by
    by_contra hzero
    simp [meanEnergy, not_nonempty_iff_eq_empty.mp hzero] at hu
  have hsc : ScalarEstimate U X κ δ := by
    intro F hF hh
    apply hs P hn hp hd G hG hl hr o e he U hsize hcut f s t hx hreg F hF
    intro p hmem a ha
    exact (hh p hmem a ha).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  apply rigidity_of_scalar_estimate hκ ht (regular_coercive hne hκ hreg)
    ⟨hx.1, hx.2.1⟩ hv ho hu hsc
  intro i hi j hj k hk l hl heq
  exact hdef i hi j hj k hk l hl ((row_partition hne hx i j k l).mp heq)

theorem separation_of_stress (charts : RegularCharts) (h : StressGap) : Core.Separation :=
  separation_of_velocity charts (velocity_of_stress h)

end
end Erdos657.Velocity
