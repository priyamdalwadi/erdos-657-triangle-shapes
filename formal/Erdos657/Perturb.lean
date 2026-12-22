import Erdos657.Derivative

/-!
# From rigidity at one array to separation

At a regular chart the row estimate upgrades small mean squared gaps to
pointwise control. Thus an exact midpoint velocity of bounded size has
small comparison defects already at the first array. Subtract its diagonal
projection and rescale. Failure of approximate rigidity would give a centered,
orthogonal unit velocity with arbitrarily small defects at one normalized
array.
-/

namespace Erdos657.Perturb
open Finset Derivative Rigidity
open scoped Classical ComplexConjugate
noncomputable section

variable {ι Λ : Type*}

section Perturb

variable {U : Finset ι} {d : ι → ι → Λ} {X Y V : ι → Vec} {η M τ : ℝ}

private theorem edge_error {i j : ι} (hη : 0 ≤ η)
    (hi : energy (Y i - X i) ≤ η) (hj : energy (Y j - X j) ≤ η)
    (hi' : energy (V i) ≤ M) (hj' : energy (V j) ≤ M) :
    ‖variation X V i j - variation (midpoint X Y) V i j‖ ^ 2 ≤ 8 * η * M := by
  let w := (Y j - X j) - (Y i - X i)
  have h : variation X V i j - variation (midpoint X Y) V i j =
      polar w (V i - V j) / 2 := by
    simp only [variation, Rigidity.midpoint, w, polar, Prod.fst_sub, Prod.snd_sub]
    ring
  have hw : energy w ≤ 4 * η :=
    (energy_sub _ _).trans (by linarith only [hi, hj])
  have hv : energy (V i - V j) ≤ 4 * M :=
    (energy_sub _ _).trans (by linarith only [hi', hj'])
  rw [h, norm_div, Complex.norm_two, div_pow]
  have hp := (polar_bound w (V i - V j)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 2))
      hv (energy_nonneg _) (by positivity))
  linarith only [hp]

/-- Pointwise perturbation of the comparison equations at the midpoint.
Here `η` and `M` are bounds on squared norms, while `τ` bounds the norm. -/
theorem defect_of_midpoint (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hsmall : 32 * η * M ≤ τ ^ 2)
    (hxy : ∀ i ∈ U, energy (Y i - X i) ≤ η) (hv : ∀ i ∈ U, energy (V i) ≤ M)
    (hdef : Defect U d (midpoint X Y) V 0) : Defect U d X V τ := by
  intro i hi j hj a ha b hb heq
  have he : variation (midpoint X Y) V i j = variation (midpoint X Y) V a b :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (hdef _ hi _ hj _ ha _ hb heq))
  have hhalf (p : ι) (hp : p ∈ U) (q : ι) (hq : q ∈ U) :
      ‖variation X V p q - variation (midpoint X Y) V p q‖ ≤ τ / 2 := by
    have hu := edge_error hη (hxy p hp) (hxy q hq) (hv p hp) (hv q hq)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ τ / 2)).mp
      (by linarith only [hu, hsmall])
  have hp := hhalf i hi j hj
  rw [he] at hp
  rw [← sub_sub_sub_cancel_right (variation X V i j) (variation X V a b)
    (variation (midpoint X Y) V a b)]
  exact (norm_sub_le _ _).trans ((add_le_add hp (hhalf a ha b hb)).trans_eq (add_halves _))

end Perturb

section Projection

variable {U : Finset ι} {X V : ι → Vec} {τ R : ℝ}

def Centered (U : Finset ι) (V : ι → Vec) : Prop :=
  (∑ i ∈ U, (V i).1) = 0 ∧ (∑ i ∈ U, (V i).2) = 0

/-- Orthogonality separately to each of the two infinitesimal coordinate
scalings. Together with centering this removes every affine similarity. -/
def Orthogonal (U : Finset ι) (X V : ι → Vec) : Prop :=
  corr U (fun i => (X i).1) (fun i => (V i).1) = 0 ∧
  corr U (fun i => (X i).2) (fun i => (V i).2) = 0

private theorem scalar_project {x v : ι → ℂ} (hn : U.Nonempty)
    (hx : (∑ i ∈ U, ‖x i‖ ^ 2) = U.card) :
    corr U x (fun i => (corr U x v / U.card) * x i - v i) = 0 := by
  have hN : (U.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne'
  have hs : corr U x x = (U.card : ℂ) := by
    have h := congrArg Complex.ofReal hx
    rw [Complex.ofReal_sum, Complex.ofReal_natCast] at h
    simpa only [corr, Complex.sq_norm, Complex.normSq_eq_conj_mul_self] using h
  have hc (b : ℂ) : corr U x (fun i => b * x i - v i) = b * corr U x x - corr U x v := by
    simp only [corr, mul_sub, sum_sub_distrib, mul_sum]
    exact congrArg (fun z => z - ∑ i ∈ U, conj (x i) * v i)
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  rw [hc, hs, div_mul_cancel₀ _ hN, sub_self]

def projection (U : Finset ι) (X V : ι → Vec) : Vec :=
  (corr U (fun i => (X i).1) (fun i => (V i).1) / U.card,
   corr U (fun i => (X i).2) (fun i => (V i).2) / U.card)

def remainder (X V : ι → Vec) (c : Vec) (i : ι) := rotate c X i - V i

theorem remainder_orthogonal (hn : U.Nonempty) (hx : Core.Normalized U R X) (V : ι → Vec) :
    Orthogonal U X (remainder X V (projection U X V)) :=
  ⟨scalar_project (x := fun i => (X i).1) (v := fun i => (V i).1) hn hx.2.2.1,
    scalar_project (x := fun i => (X i).2) (v := fun i => (V i).2) hn hx.2.2.2.1⟩

theorem remainder_centered (hx : Core.Normalized U R X) (hv : Centered U V) (c : Vec) :
    Centered U (remainder X V c) := by
  simp only [Centered, remainder, rotate, Prod.fst_sub, Prod.snd_sub, sum_sub_distrib,
    ← mul_sum, hx.1, hx.2.1, hv.1, hv.2, mul_zero, sub_zero, and_self]

private theorem variation_remainder (X V : ι → Vec) (c : Vec) (i j : ι) :
    variation X (remainder X V c) i j =
      (c.1 + c.2) * distSq (X i) (X j) - variation X V i j := by
  simp only [variation, remainder, rotate, Prod.fst_sub, Prod.snd_sub, distSq]
  ring

/-- Removing a diagonal velocity preserves all comparison error norms. -/
theorem remainder_defect {Q : ι → Core.Point} {f : Core.Image Q} {s t : Vec}
    (hd : Defect U (label Q) (Core.row Q f s t) V τ) (c : Vec) :
    Defect U (label Q) (Core.row Q f s t) (remainder (Core.row Q f s t) V c) τ := by
  intro i hi j hj a ha b hb heq
  have h := hd _ hi _ hj _ ha _ hb heq
  let X := Core.row Q f s t
  have he : distSq (X i) (X j) = distSq (X a) (X b) := by
    unfold label at heq
    simp only [X, Core.row, Function.comp_apply, distSq_normalize, heq]
  rw [variation_remainder, variation_remainder, he, sub_sub_sub_cancel_left, norm_sub_rev]
  exact h

end Projection

section Scaling

variable {U : Finset ι} {d : ι → ι → Λ} {X W : ι → Vec} {τ : ℝ}

def rescale (W : ι → Vec) (r : ℝ) (i : ι) : Vec := ((W i).1 / r, (W i).2 / r)

theorem rescale_centered (hw : Centered U W) (r : ℝ) : Centered U (rescale W r) := by
  simp only [Centered, rescale, ← sum_div, hw.1, hw.2, zero_div, and_self]

theorem rescale_orthogonal (hw : Orthogonal U X W) (r : ℝ) :
    Orthogonal U X (rescale W r) := by
  unfold Orthogonal corr at hw ⊢
  simp only [rescale, ← mul_div_assoc, ← sum_div, hw.1, hw.2, zero_div, and_self]

theorem rescale_unit (hw : 0 < meanEnergy U W) :
    meanEnergy U (rescale W (Real.sqrt (meanEnergy U W))) = 1 := by
  let r := Real.sqrt (meanEnergy U W)
  have he (i : ι) : energy (rescale W r i) = energy (W i) / r ^ 2 := by
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    simp only [rescale, energy, norm_div, Complex.norm_real, Real.norm_of_nonneg hr,
      div_pow, add_div]
  change meanEnergy U (rescale W r) = _
  calc
    _ = meanEnergy U W / r ^ 2 := by
      simp only [meanEnergy, he, ← sum_div]
      exact div_right_comm _ _ _
    _ = _ := by rw [show r ^ 2 = _ from Real.sq_sqrt hw.le, div_self hw.ne']

theorem rescale_defect (hd : Defect U d X W (τ / 2)) (hτ : 0 < τ)
    {r : ℝ} (hr : 1 / 2 ≤ r) : Defect U d X (rescale W r) τ := by
  intro i hi j hj a ha b hb e
  have h := hd _ hi _ hj _ ha _ hb e
  have he (k l : ι) : variation X (rescale W r) k l = variation X W k l / r := by
    simp only [variation, rescale, ← sub_div, ← mul_div_assoc, add_div]
  have hr' : 0 < r := by linarith
  rw [he, he, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr'.le]
  exact (div_le_iff₀ hr').mpr (h.trans (by linarith only [mul_le_mul_of_nonneg_left hr hτ.le]))

/-- Project off the two coordinate scalings and divide by the remaining
root mean square norm. If no diagonal approximation is good, the resulting
orthogonal unit velocity still has small defect. -/
theorem orthogonal_witness {Q : ι → Core.Point} {f : Core.Image Q} {s t : Vec} {R : ℝ}
    (hx : Core.Normalized U R (Core.row Q f s t)) (hw : Centered U W)
    (hd : Defect U (label Q) (Core.row Q f s t) W (τ / 2)) (hτ : 0 < τ)
    (hbad : ∀ c, (U.card : ℝ) / 2 < residual U (Core.row Q f s t) W c) :
    ∃ V, Centered U V ∧ Orthogonal U (Core.row Q f s t) V ∧ meanEnergy U V = 1 ∧
      Defect U (label Q) (Core.row Q f s t) V τ := by
  let X := Core.row Q f s t
  let c := projection U X W
  let Z := remainder X W c
  have hn : U.Nonempty := by
    by_contra h
    have hu := not_nonempty_iff_eq_empty.mp h
    simpa [hu, Derivative.residual] using hbad c
  have hN : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hz : 1 / 2 < meanEnergy U Z := by
    apply (lt_div_iff₀ hN).mpr
    rw [div_mul_eq_mul_div, one_mul]
    exact hbad c
  let r := Real.sqrt (meanEnergy U Z)
  have hr : 1 / 2 ≤ r := by
    refine (Real.le_sqrt (by norm_num) (by linarith)).mpr ?_
    linarith
  refine ⟨rescale Z r, rescale_centered (remainder_centered hx hw c) r,
    rescale_orthogonal (remainder_orthogonal hn hx W) r, rescale_unit ?_,
    rescale_defect (remainder_defect hd c) hτ hr⟩
  exact lt_trans (by norm_num) hz

end Scaling

section Regularity

variable {P G : Finset Core.Point} {o e : G} {U : Finset G} {R α κ τ : ℝ}

private theorem regular_row (hp : Reduction.Proper P) (hG : G ⊆ P) (he : e ≠ o)
    (hκ : 0 < κ) {X : G → Vec} (hreg : Regular U (Core.array o e) X α κ)
    {i : G} (hi : i ∈ U) :
    ∃ J, RichRow U J (label (Core.array o e)) i α ∧ Coercive U J X κ := by
  obtain ⟨J, hJ, hsize, hrich, hvar⟩ := hreg i hi
  refine ⟨J, ⟨hi, hJ, ?_, hrich⟩, ?_⟩
  · intro x _ y _ heq
    exact Subtype.ext (Core.pin_inj hp (hG i.2) (hG x.2) (hG y.2)
      ((Core.split_eq he i x i y).mp heq))
  · have h := coercive_of_variance (by positivity : 0 ≤ 2 * κ) hsize hvar
    rwa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h

/-- A unit velocity with bounded defects in a regular chart has a uniform
pointwise bound. This allows compactness arguments at one array without
any further hypothesis on the velocity. -/
theorem bounded_velocity (hp : Reduction.Proper P) (hG : G ⊆ P) (he : e ≠ o)
    (hα : 0 < α) (hκ : 0 < κ) {X V : G → Vec} (hx : Core.Normalized U R X)
    (hreg : Regular U (Core.array o e) X α κ) (hunit : meanEnergy U V = 1)
    (hd : Defect U (label (Core.array o e)) X V τ) (ht : τ ^ 2 ≤ 1) :
    ∀ i ∈ U, energy (V i) ≤ ((32 + 4 * α) * (8 * R ^ 2) + 4) / (α * κ) := by
  intro i hi
  obtain ⟨J, hr, hc⟩ := regular_row hp hG he hκ hreg hi
  have hmid : midpoint X X = X := by
    funext k
    apply Prod.ext <;> simp only [Rigidity.midpoint] <;> ring
  have hR := midpoint_diameter hx hx
  rw [hmid] at hR
  have h := derivative_bound hr hα hR hc hd
  rw [hunit, mul_one] at h
  apply (le_div_iff₀ (by positivity : 0 < α * κ)).mpr
  rw [mul_comm]
  linarith only [h, ht]

private theorem gap_nonneg (U : Finset ι) (X Y : ι → Vec) : 0 ≤ Core.gap U X Y := by
  rw [gap_eq]
  exact div_nonneg (sum_nonneg fun _ _ => energy_nonneg _) (Nat.cast_nonneg _)

def gapFactor (R α κ : ℝ) := 1 + 32 * (32 + 4 * α) * R ^ 2 / (α * κ)

/-- In a regular chart a small mean squared gap controls each squared
displacement. The factor is independent of the size of the chart. -/
theorem pointwise_gap (hp : Reduction.Proper P) (hG : G ⊆ P) (he : e ≠ o)
    (hα : 0 < α) (hκ : 0 < κ) {f g : Core.Image (Core.array o e)} {s t a b : Vec}
    (hx : Core.Normalized U R (Core.row (Core.array o e) f s t))
    (hy : Core.Normalized U R (Core.row (Core.array o e) g a b))
    (hreg : Regular U (Core.array o e) (Core.row (Core.array o e) f s t) α κ) :
    let X := Core.row (Core.array o e) f s t
    let Y := Core.row (Core.array o e) g a b
    Core.gap U X Y ≤ κ / 2 →
    ∀ i ∈ U, energy (Y i - X i) ≤ gapFactor R α κ * Core.gap U X Y := by
  intro X Y hg i hi
  obtain ⟨J, hr, hc⟩ := regular_row hp hG he hκ hreg hi
  calc
    _ ≤ (32 * (32 + 4 * α) * R ^ 2 / (α * κ)) * Core.gap U X Y := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by positivity : 0 < α * κ)).mpr
      rw [mul_comm]
      simpa only [velocity, div_one, norm_one, one_pow, Prod.fst_sub, Prod.snd_sub,
        energy, X, Y] using velocity_bound hr hα hx hy hc hg 1
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (gap_nonneg _ _ _)

end Regularity

/-- The one-array rigidity input. The two centering constraints and the
two complex orthogonality constraints remove exactly the affine diagonal
velocities. Every unit velocity satisfying these four constraints must
violate a comparison by a uniformly positive amount. -/
def VelocityRigidity : Prop :=
  ∀ C : ℕ, ∀ R α κ : ℝ, 0 < α → 0 < κ → ∃ n₀ : ℕ, ∃ τ : ℝ, 0 < τ ∧
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → 2 * Uᶜ.card < Selection.cutoff C P.card →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec) (V : G → Vec),
    let X := Core.row Q f s t
    Core.Normalized U R X → Regular U Q X α κ → Centered U V → Orthogonal U X V →
    meanEnergy U V = 1 → ¬ Defect U (label Q) X V τ

/-- A uniform lower bound on comparison defects at one normalized array
gives the finite midpoint estimate of Chapter 18. -/
theorem approximate_of_velocity (rigid : VelocityRigidity) : ApproximateRigidity := by
  intro C R α κ M hα hκ
  obtain ⟨n₀, τ, hτ, hr⟩ := rigid C R α κ hα hκ
  let K := gapFactor R α κ
  let B := |M| + 1
  have hK : 0 < K := by unfold K gapFactor; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨n₀, min (κ / 2) ((τ / 2) ^ 2 / (32 * K * B)), by positivity, ?_⟩
  intro P hn hp hd G hG hl hrows o e he U hsize hcut Q f g s t a b V X Y
    hx hy hreg hg hdef _hunit hv₁ hv₂ hbound
  obtain ⟨hgκ, hgτ⟩ := le_min_iff.mp hg
  have hxy := pointwise_gap hp hG he hα hκ hx hy hreg hgκ
  have hv : ∀ i ∈ U, energy (V i) ≤ B := fun i hi =>
    (hbound i hi).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  have hsmall : 32 * (K * Core.gap U X Y) * B ≤ (τ / 2) ^ 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32 * K * B)).mp hgτ
    linarith only [h]
  have hδ := defect_of_midpoint (mul_nonneg hK.le (gap_nonneg U X Y)) (half_pos hτ).le
    hsmall hxy hv hdef
  by_contra! hbad
  obtain ⟨W, hw, hwo, hwu, hwd⟩ := orthogonal_witness hx ⟨hv₁, hv₂⟩ hδ hτ hbad
  exact hr P hn hp hd G hG hl hrows o e he U hsize hcut f s t W hx hreg hw hwo hwu hwd

theorem separation_of_velocity (charts : RegularCharts) (rigid : VelocityRigidity) :
    Core.Separation :=
  separation_of_rigidity charts (approximate_of_velocity rigid)

end
end Erdos657.Perturb
