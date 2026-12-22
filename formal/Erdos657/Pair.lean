import Erdos657.Additive

/-!
# From a weighted geometric support bound to contraction

For a feasible root set `U`, the one-leaf displacement law is the difference
law of `P` and `U`. Weight a possible pair of displacements by the product
of the two marginal probabilities to the power `3/4`. The weighted sum is
the normalizing mass needed to predict the two outputs jointly.
-/

namespace Erdos657.Lower

noncomputable section

open Finset Real Erdos657.Displacements Erdos657.Reduction

variable {K : Subfield ℝ} {P U : Finset (Plane K)} {j : ℕ}

/-- Every pair of outputs of two leaves sharing one feasible pin. -/
def pairSupport (P U : Finset (Plane K)) := (U ×ˢ (P ×ˢ P)).image output

def pairWeight (P U : Finset (Plane K)) (p : Plane K × Plane K) : ℝ :=
  (gapProb P U p.1 * gapProb P U p.2) ^ (3 / 4 : ℝ)

def WeightedBound (P U : Finset (Plane K)) (E : ℝ) : Prop :=
  (∑ p ∈ pairSupport P U, pairWeight P U p) ≤ exp (log P.card / 2 + E)

private def score (P U : Finset (Plane K)) (E : ℝ) (u x y : Plane K) : ℝ :=
  log (U ×ˢ (P ×ˢ P)).card - log (multiplicity (U ×ˢ (P ×ˢ P)) output (u,x,y)) +
    log (pairWeight P U (x-u,y-u) / exp (log P.card / 2 + E))

private theorem score_sum (hp : P.Nonempty) (hu : U.Nonempty) {E : ℝ}
    (bound : WeightedBound P U E) : (∑ u ∈ U, ∑ x ∈ P, ∑ y ∈ P, score P U E u x y) ≤ 0 := by
  let T := U ×ˢ (P ×ˢ P)
  let q := fun p => pairWeight P U p / exp (log P.card / 2 + E)
  have total : (∑ p ∈ T.image output, q p) ≤ 1 := by
    unfold q
    rw [← sum_div, div_le_iff₀ (exp_pos _), one_mul]
    exact bound
  have pos : ∀ p ∈ T, 0 < q (output p) := by
    rintro ⟨u,x,y⟩ h
    simp only [T, mem_product] at h
    have hg := (gap_law hp hu).1
    apply div_pos _ (exp_pos _)
    exact rpow_pos_of_pos (mul_pos
      (hg _ (mem_image.mpr ⟨(x,u), mem_product.mpr ⟨h.2.1,h.1⟩,rfl⟩))
      (hg _ (mem_image.mpr ⟨(y,u), mem_product.mpr ⟨h.2.2,h.1⟩,rfl⟩))) _
  have h := sample_prediction output pos total
  rw [sum_neg_distrib] at h
  have h' : (∑ x ∈ T, (log T.card - log (multiplicity T output x))) +
      (∑ x ∈ T, log (q (output x))) ≤ 0 := by linarith only [h]
  rw [← sum_add_distrib] at h'
  unfold T at h'
  simp only [sum_product] at h'
  exact h'

/-- After recentering, the same coding estimate holds at each record length. -/
private theorem score_average (j : ℕ) (hp : P.Nonempty) {E : ℝ}
    (bound : ∀ U ⊆ P, U.Nonempty → WeightedBound P U E) :
    (∑ s : Sample P j, ∑ x : ↥P, ∑ y : ↥P, score P (roots P s) E s.1.val x.val y.val) ≤ 0 := by
  let cost := fun U u => ∑ x ∈ P, ∑ y ∈ P, score P U E u x y
  calc
    _ = ∑ s : Sample P j, cost (roots P s) s.1.val := by
      apply sum_congr rfl
      intro s _
      unfold cost
      rw [sum_subtype P (fun _ => Iff.rfl)]
      exact sum_congr rfl fun x _ => (sum_subtype P (fun _ => Iff.rfl) _).symm
    _ ≤ 0 := by
      rw [← exchange_pin P j cost]
      apply sum_nonpos
      intro s _
      have hu := roots_nonempty P s
      rw [← sum_div]
      exact div_nonpos_of_nonpos_of_nonneg
        (score_sum hp hu (bound _ (filter_subset _ _) hu)) (by positivity)

private theorem output_count (s : Sample P j) (x y : ↥P) :
    multiplicity (roots P s ×ˢ (P ×ˢ P)) output (s.1.val,x.val,y.val) =
      ((roots P (extend (extend s x) y)).card : ℝ) := by
  unfold multiplicity
  apply congrArg Nat.cast
  apply card_bij (fun t _ => t.1)
  · rintro ⟨u,a,b⟩ h
    simp only [mem_filter, mem_product, output, Prod.mk.injEq] at h
    rw [extend_mem, extend_mem]
    change (_ ∧ _ + (_ - s.1.val) ∈ P) ∧ _ + (_ - s.1.val) ∈ P
    rw [← h.2.1, ← h.2.2, add_sub_cancel, add_sub_cancel]
    exact ⟨⟨h.1.1,h.1.2.1⟩,h.1.2.2⟩
  · rintro ⟨u,a,b⟩ h ⟨u',a',b'⟩ h' he
    change u = u' at he
    subst u'
    have ho := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
    simp only [output, Prod.mk.injEq, sub_left_inj] at ho
    exact Prod.ext rfl (Prod.ext ho.1 ho.2)
  · intro u hu
    rw [extend_mem, extend_mem] at hu
    refine ⟨(u,u+(x.val-s.1.val),u+(y.val-s.1.val)), mem_filter.mpr
      ⟨mem_product.mpr ⟨hu.1.1,mem_product.mpr ⟨hu.1.2,hu.2⟩⟩, ?_⟩, rfl⟩
    simp [output]

private theorem score_eq (s : Sample P j) (x y : ↥P) (E : ℝ) :
    score P (roots P s) E s.1.val x.val y.val =
      3 / 4 * rootLog P (j+1) (extend s x) + 3 / 4 * rootLog P (j+1) (extend s y) -
      1 / 2 * rootLog P j s - rootLog P (j+2) (extend (extend s x) y) - E := by
  have hp : P.Nonempty := ⟨_,x.property⟩
  have hs : s.1.val ∈ roots P s := by simp [roots]
  have hq : ∀ z : ↥P, 0 < gapProb P (roots P s) (z.val - s.1.val) :=
    fun z => (gap_law hp (roots_nonempty P s)).1 _ (mem_image.mpr
      ⟨(z.val,s.1.val), mem_product.mpr ⟨z.property,hs⟩,rfl⟩)
  have hn : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  have hr : (0 : ℝ) < (roots P s).card := by exact_mod_cast card_pos.mpr (roots_nonempty P s)
  have hprod := mul_pos (hq x) (hq y)
  unfold score pairWeight
  rw [output_count, card_product, card_product, Nat.cast_mul, Nat.cast_mul,
    log_mul hr.ne' (by positivity), log_mul hn.ne' hn.ne',
    log_div (rpow_pos_of_pos hprod _).ne' (exp_pos _).ne', log_exp,
    log_rpow hprod, log_mul (hq x).ne' (hq y).ne']
  have hx := extend_surprise s x
  have hy := extend_surprise s y
  unfold rootLog at hx hy ⊢
  linarith only [hx,hy]

private theorem sum_scores (hp : P.Nonempty) (j : ℕ) (E : ℝ) :
    (∑ s : Sample P j, ∑ x : ↥P, ∑ y : ↥P, score P (roots P s) E s.1.val x.val y.val) =
      ((P.card : ℝ) ^ (j + 1) * (P.card : ℝ) ^ 2) *
        (3 / 2 * meanLog P (j+1) - 1 / 2 * meanLog P j - meanLog P (j+2) - E) := by
  have h₂ : (∑ s : Sample P j, ∑ x : ↥P, ∑ y : ↥P,
      rootLog P (j+2) (extend (extend s x) y)) = ∑ t : Sample P (j+2), rootLog P (j+2) t := by
    rw [sum_extend P j (fun t => ∑ y : ↥P, rootLog P (j+2) (extend t y))]
    exact sum_extend P (j+1) (rootLog P (j+2))
  simp only [score_eq, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_coe, ← mul_sum]
  rw [h₂, sum_extend P j (rootLog P (j+1)), unscale hp j (rootLog P j),
    unscale hp (j+1) (rootLog P (j+1)), unscale hp (j+2) (rootLog P (j+2))]
  simp only [sample_card, pow_succ, meanLog]
  ring

/-- Pointwise weighted support bounds imply the contraction at all record lengths. -/
theorem pair_of_weighted (hp : P.Nonempty) {E : ℝ}
    (bound : ∀ U ⊆ P, U.Nonempty → WeightedBound P U E) (j : ℕ) :
    2 * log P.card + excess P j + excess P (j+1) ≤
      2 * log P.card + 3 / 2 * excess P j + E := by
  have h := score_average j hp bound
  rw [sum_scores hp] at h
  have hn : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  have h' := nonpos_of_mul_nonpos_right h (by positivity)
  unfold excess
  linarith only [h']

/-- Geometric input using only cardinalities. This has no entropy or
feasible-root quantifiers and asks for a bound at each pin subset. -/
def WeightedInput : Prop :=
  ∀ C b : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∃ n₀ : ℕ,
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ U ⊆ P, U.Nonempty → WeightedBound P U (A * log (log P.card))

theorem pair_input_of_weighted (h : WeightedInput) : PairInput := by
  intro C b
  obtain ⟨A,hA,n₀,geom⟩ := h C b
  refine ⟨A,hA,n₀+1,?_⟩
  intro K hK P hP hp hd
  exact fun j _ => pair_of_weighted (card_pos.mp (by omega : 0 < P.card))
    (geom K hK P (by omega) hp hd) j

theorem many_shapes_of_weighted (pair : WeightedInput) (energy : ProgressionEnergy)
    (recovery : RecoveryInput) : ManyShapes :=
  many_shapes_of_progression (pair_input_of_weighted pair) energy recovery

end
end Erdos657.Lower
