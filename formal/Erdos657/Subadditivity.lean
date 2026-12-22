import Erdos657.Energy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Information bounds for finite samples

The output alphabet is an arbitrary finite support. All costs below are
summed over raw samples, before dividing by the sample count.
-/

namespace Erdos657.Lower

noncomputable section

open Finset Real Erdos657.Displacements

section General

variable {α β ι : Type*} [DecidableEq β]

def multiplicity (S : Finset α) (f : α → β) (x : α) : ℝ :=
  ((S.filter fun y => f y = f x).card : ℝ)

theorem multiplicity_pos {S : Finset α} (f : α → β) {x : α} (hx : x ∈ S) :
    0 < multiplicity S f x :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩)

/-- Average over a uniform finite sample using a subprobability predictor. -/
theorem sample_prediction {S : Finset α} (f : α → β) {q : β → ℝ}
    (hq : ∀ x ∈ S, 0 < q (f x)) (mass : ∑ y ∈ S.image f, q y ≤ 1) :
    (∑ x ∈ S, (log S.card - log (multiplicity S f x))) ≤
      ∑ x ∈ S, -log (q (f x)) := by
  have norm : ∑ x ∈ S, q (f x) / multiplicity S f x ≤ 1 := by
    refine le_trans (le_of_eq ?_) mass
    rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image f) (g := f)
      (fun i hi => mem_image_of_mem f hi)]
    apply sum_congr rfl
    intro y hy
    have hc : 0 < ((S.filter fun x => f x = y).card : ℝ) := by
      obtain ⟨x, hx, he⟩ := mem_image.mp hy
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, he⟩⟩)
    calc
      _ = ∑ _x ∈ S.filter (fun x => f x = y), q y / (S.filter fun x => f x = y).card := by
        apply sum_congr rfl
        intro x hx
        unfold multiplicity
        rw [(mem_filter.mp hx).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
  have bound : ∀ x ∈ S, log S.card - log (multiplicity S f x) ≤
      -log (q (f x)) + ((S.card : ℝ) * (q (f x) / multiplicity S f x) - 1) := by
    intro x hx
    have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x, hx⟩)
    have hm := multiplicity_pos f hx
    have hp := hq x hx
    have h := log_le_sub_one_of_pos (mul_pos hs (div_pos hp hm))
    rw [log_mul hs.ne' (div_pos hp hm).ne', log_div hp.ne' hm.ne'] at h
    linarith only [h]
  have h := sum_le_sum bound
  rw [sum_add_distrib, sum_sub_distrib (f := fun x =>
    (S.card : ℝ) * (q (f x) / multiplicity S f x)), ← mul_sum, sum_const,
    nsmul_eq_mul, mul_one] at h
  linarith only [h, mul_le_mul_of_nonneg_left norm (Nat.cast_nonneg S.card : (0 : ℝ) ≤ _)]

/-- Subadditivity in coding form. The vector may have any distribution
induced by a uniform finite sample, including dependent coordinates. -/
theorem vector_prediction [Fintype ι] [DecidableEq ι] {S : Finset α}
    (f : α → ι → β) (T : Finset β) (q : ι → β → ℝ)
    (mem : ∀ x ∈ S, ∀ i, f x i ∈ T)
    (hp : ∀ i, ∀ y ∈ T, 0 < q i y) (mass : ∀ i, ∑ y ∈ T, q i y = 1) :
    (∑ x ∈ S, (log S.card - log (multiplicity S f x))) ≤
      ∑ x ∈ S, ∑ i, -log (q i (f x i)) := by
  let Q := fun y : ι → β => ∏ i, q i (y i)
  have sub : S.image f ⊆ Fintype.piFinset (fun _ : ι => T) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr (mem x hx)
  have total : ∑ y ∈ S.image f, Q y ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans_eq ?_
    · exact fun y hy _ => prod_nonneg fun i _ => (hp i _ (Fintype.mem_piFinset.mp hy i)).le
    · unfold Q
      rw [sum_prod_piFinset T q]
      simp [mass]
  refine (sample_prediction f (q := Q) ?_ total).trans_eq ?_
  · exact fun x hx => prod_pos fun i _ => hp i _ (mem x hx i)
  · apply sum_congr rfl
    intro x hx
    unfold Q
    rw [log_prod (fun i _ => (hp i _ (mem x hx i)).ne'), sum_neg_distrib]

end General

section Exchange

variable {K : Subfield ℝ} {P : Finset (Plane K)} {k : ℕ}

private def shift (s : Sample P k) (x : Plane K) (hx : x ∈ roots P s) : Sample P k :=
  (⟨x, (mem_filter.mp hx).1⟩,
    fun i => ⟨x + ((s.2 i).val - s.1.val), (mem_filter.mp hx).2 i⟩)

private theorem shift_roots (s : Sample P k) (x : Plane K) (hx : x ∈ roots P s) :
    roots P (shift s x hx) = roots P s := by
  simp [roots, shift]

/-- Recenter the entire star at any feasible root. The swap is an involution
on pairs consisting of a raw sample and a second feasible root. -/
theorem exchange_pin (P : Finset (Plane K)) (k : ℕ) (f : Finset (Plane K) → Plane K → ℝ) :
    (∑ s : Sample P k, ∑ x ∈ roots P s, f (roots P s) x / (roots P s).card) =
      ∑ s : Sample P k, f (roots P s) s.1.val := by
  let T := (univ : Finset (Sample P k)).sigma (fun s => roots P s)
  let g (p : Σ _ : Sample P k, Plane K) (hp : p ∈ T) : Σ _ : Sample P k, Plane K :=
    ⟨shift p.1 p.2 (mem_sigma.mp hp).2, p.1.1.val⟩
  have hm : ∀ p hp, g p hp ∈ T := by
    intro p hp
    refine mem_sigma.mpr ⟨mem_univ _, ?_⟩
    dsimp [g]
    rw [shift_roots]
    simp [roots]
  have hi : ∀ p hp, g (g p hp) (hm p hp) = p := by
    rintro ⟨s,x⟩ hp
    dsimp [g]
    congr 1
    apply Prod.ext
    · exact Subtype.ext rfl
    · funext i
      apply Subtype.ext
      simp [shift]
  calc
    _ = ∑ s : Sample P k, ∑ _x ∈ roots P s, f (roots P s) s.1.val / (roots P s).card := by
      rw [sum_sigma', sum_sigma']
      refine sum_bij' g g hm hm hi hi ?_
      intro p hp
      dsimp [g]
      rw [shift_roots]
      rfl
    _ = _ := by
      apply sum_congr rfl
      intro s _
      have h : (0 : ℝ) < (roots P s).card := by exact_mod_cast card_pos.mpr (roots_nonempty P s)
      rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ h.ne']

def coordinate (s : Sample P k) : Option (Fin k) → Plane K
  | none => s.1.val
  | some i => (s.2 i).val

private def swapLeaf (j : Fin k) (s : Sample P k) : Sample P k :=
  (s.2 j, Function.update s.2 j s.1)

theorem sum_coordinate (P : Finset (Plane K)) (k : ℕ) (j : Option (Fin k)) (f : Plane K → ℝ) :
    (∑ s : Sample P k, f (coordinate s j)) = (P.card : ℝ)^k * ∑ x ∈ P, f x := by
  calc
    _ = ∑ s : Sample P k, f s.1.val := by
      cases j with
      | none => rfl
      | some i =>
        have h : Function.Involutive (swapLeaf (P := P) i) := by intro s; simp [swapLeaf]
        exact Fintype.sum_equiv h.toPerm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, Nat.cast_pow, ← mul_sum]
      rw [sum_subtype P (fun _ => Iff.rfl) f]

end Exchange

section Fixed

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {k : ℕ}

theorem cost_gap (hu : U.Nonempty) (hv : V.Nonempty) :
    (∑ x ∈ U, ∑ y ∈ V, -log (gapProb U V (x - y))) =
      ((U.card : ℝ) * V.card) * differenceEntropy U V := by
  have ht : (0 : ℝ) < (U ×ˢ V).card := by exact_mod_cast card_pos.mpr (hu.product hv)
  have maps : ∀ p ∈ U ×ˢ V, p.1 - p.2 ∈ gaps U V := fun p h => mem_image_of_mem _ h
  rw [← Nat.cast_mul, ← card_product]
  change _ = _ * Erasure.entropy (gaps U V) (gapProb U V)
  unfold Erasure.entropy
  rw [mul_sum]
  calc
    _ = ∑ p ∈ U ×ˢ V, -log (gapProb U V (p.1 - p.2)) := (sum_product ..).symm
    _ = ∑ z ∈ gaps U V, ∑ _p ∈ (U ×ˢ V).filter (fun p => p.1 - p.2 = z),
        -log (gapProb U V z) := (sum_fiberwise_of_maps_to' maps (fun z => -log (gapProb U V z))).symm
    _ = _ := by
      apply sum_congr rfl
      intro z _
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      unfold gapProb
      rw [mul_div_cancel₀ _ ht.ne']

def crossed (p : Sample P k × Plane K) (i : Option (Fin k)) := coordinate p.1 i - p.2

private theorem crossed_le (s : Sample P k) (y : Plane K) (hy : y ∈ V) :
    log (Fintype.card (Sample P k)) - rootLog P k s - log (gapProb (roots P s) V (s.1.val - y))
      ≤ log ((univ : Finset (Sample P k)) ×ˢ V).card -
        log (multiplicity (univ ×ˢ V) crossed (s, y)) := by
  let W := (univ : Finset (Sample P k)) ×ˢ V
  let T := ((roots P s) ×ˢ V).filter fun p => p.1 - p.2 = s.1.val - y
  have hle : (W.filter fun p => crossed p = crossed (s,y)).card ≤ T.card := by
    apply card_le_card_of_injOn (fun p : Sample P k × Plane K => (p.1.1.val, p.2))
    · rintro ⟨a,b⟩ h
      obtain ⟨hm, he⟩ := mem_filter.mp h
      have h₀ : a.1.val - b = s.1.val - y := congrFun he none
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨a.1.property, ?_⟩,
        (mem_product.mp hm).2⟩, h₀⟩
      intro i
      have h₁ : (a.2 i).val - b = (s.2 i).val - y := congrFun he (some i)
      have h₂ : (s.2 i).val - s.1.val = (a.2 i).val - a.1.val := by
        rw [← sub_sub_sub_cancel_right (s.2 i).val s.1.val y, ← h₀, ← h₁,
          sub_sub_sub_cancel_right]
      rw [h₂, add_sub_cancel]
      exact (a.2 i).property
    · rintro ⟨a,b⟩ h ⟨a',b'⟩ h' he
      have hc := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
      obtain ⟨hx, rfl⟩ := Prod.mk.inj he
      refine Prod.ext (Prod.ext (Subtype.ext hx) ?_) rfl
      funext i
      exact Subtype.ext (sub_left_inj.mp (congrFun hc (some i)))
  have hm := multiplicity_pos (S := W) (x := (s,y)) crossed (mem_product.mpr ⟨mem_univ s,hy⟩)
  have hle' : multiplicity W crossed (s,y) ≤ (T.card : ℝ) := Nat.cast_le.mpr hle
  have ht := lt_of_lt_of_le hm hle'
  have hr : (0 : ℝ) < (roots P s).card := by exact_mod_cast card_pos.mpr (roots_nonempty P s)
  have hv : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr (show V.Nonempty from ⟨y,hy⟩)
  have hw : (0 : ℝ) < Fintype.card (Sample P k) := by
    have : Nonempty (Sample P k) := ⟨s⟩
    exact_mod_cast Fintype.card_pos
  change log _ - log (roots P s).card - log ((T.card : ℝ) / (roots P s ×ˢ V).card) ≤ _
  rw [card_product, card_product, card_univ, Nat.cast_mul, Nat.cast_mul,
    log_div ht.ne' (by positivity), log_mul hr.ne' hv.ne', log_mul hw.ne' hv.ne']
  linarith only [log_le_log hm hle']

private theorem sum_gap_exchange (P : Finset (Plane K)) (k : ℕ) (hv : V.Nonempty) :
    (∑ s : Sample P k, ∑ y ∈ V, -log (gapProb (roots P s) V (s.1.val - y))) =
      V.card * ∑ s : Sample P k, differenceEntropy (roots P s) V := by
  rw [← exchange_pin P k (fun U x => ∑ y ∈ V, -log (gapProb U V (x-y))), mul_sum]
  apply sum_congr rfl
  intro s _
  have hr : (0 : ℝ) < (roots P s).card := by exact_mod_cast card_pos.mpr (roots_nonempty P s)
  rw [← sum_div, cost_gap (roots_nonempty P s) hv, div_eq_iff hr.ne']
  ring

theorem sample_card (P : Finset (Plane K)) (k : ℕ) :
    (Fintype.card (Sample P k) : ℝ) = (P.card : ℝ) ^ (k + 1) := by
  simp [Sample, pow_succ']

private theorem sum_crossed (k : ℕ) (hp : P.Nonempty) (hv : V.Nonempty) :
    (∑ p ∈ (univ : Finset (Sample P k)) ×ˢ V, ∑ j, -log (gapProb P V (crossed p j))) =
      V.card * ((Fintype.card (Sample P k) : ℝ) * ((k : ℝ) + 1) * differenceEntropy P V) := by
  rw [sum_comm]
  have per (j : Option (Fin k)) :
      (∑ p ∈ (univ : Finset (Sample P k)) ×ˢ V, -log (gapProb P V (crossed p j))) =
        (P.card : ℝ)^k * (P.card * V.card * differenceEntropy P V) := by
    rw [sum_product]
    exact (sum_coordinate P k j (fun x => ∑ y ∈ V, -log (gapProb P V (x-y)))).trans
      (congrArg ((P.card : ℝ)^k * ·) (cost_gap hp hv))
  simp_rw [per]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_option, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one, sample_card, pow_succ]
  ring

/-- Cross two stars, keeping the feasible root set of the second star fixed. -/
theorem fixed_subadditivity (k : ℕ) (hp : P.Nonempty) (hv : V.Nonempty) :
    ((k : ℝ) + 1) * log P.card - meanLog P k +
      avg univ (weight P k) (fun s => differenceEntropy (roots P s) V) ≤
      ((k : ℝ) + 1) * differenceEntropy P V := by
  let W := (univ : Finset (Sample P k)) ×ˢ V
  have mem : ∀ p ∈ W, ∀ j, crossed p j ∈ gaps P V := by
    intro p h j
    refine mem_image.mpr ⟨(coordinate p.1 j, p.2), mem_product.mpr ⟨?_,(mem_product.mp h).2⟩, rfl⟩
    cases j with
    | none => exact p.1.1.property
    | some i => exact (p.1.2 i).property
  obtain ⟨h₁,h₂⟩ := gap_law hp hv
  have h := vector_prediction crossed (gaps P V) (fun _ => gapProb P V) mem
    (fun _ => h₁) (fun _ => h₂)
  have h' : (∑ p ∈ W, (log (Fintype.card (Sample P k)) - rootLog P k p.1 -
      log (gapProb (roots P p.1) V (p.1.1.val - p.2)))) ≤
      V.card * ((Fintype.card (Sample P k) : ℝ) * ((k : ℝ) + 1) * differenceEntropy P V) := by
    exact le_trans (sum_le_sum fun p hp' => crossed_le p.1 p.2 (mem_product.mp hp').2)
      (h.trans_eq (sum_crossed k hp hv))
  have hm : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hp
  have hv' : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have hs : 0 < (Fintype.card (Sample P k) : ℝ) := by rw [sample_card]; positivity
  have hl : log (Fintype.card (Sample P k)) = ((k : ℝ) + 1) * log P.card := by
    rw [sample_card, log_pow, Nat.cast_succ]
  unfold W at h'
  rw [sum_product] at h'
  simp only [sub_eq_add_neg, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    ← mul_sum, hl] at h'
  simp only [← sub_eq_add_neg] at h'
  rw [sum_gap_exchange P k hv, sum_neg_distrib] at h'
  unfold meanLog avg weight
  rw [← mul_sum, ← mul_sum]
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add, mul_sub, mul_inv_cancel_left₀ hs.ne', mul_inv_cancel_left₀ hs.ne']
  apply le_of_mul_le_mul_left _ hv'
  linarith only [h']

end Fixed

section Marginal

variable {K : Subfield ℝ} {P : Finset (Plane K)} {k : ℕ}

def extend (s : Sample P k) (x : ↥P) : Sample P (k + 1) := (s.1, Fin.cons x s.2)

theorem sum_extend (P : Finset (Plane K)) (k : ℕ) (f : Sample P (k+1) → ℝ) :
    (∑ s : Sample P k, ∑ x : ↥P, f (extend s x)) = ∑ s : Sample P (k+1), f s := by
  let e : (Sample P k × ↥P) ≃ Sample P (k+1) :=
    { toFun := fun p => extend p.1 p.2
      invFun := fun s => ((s.1, Fin.tail s.2), s.2 0)
      left_inv := by intro p; simp [extend]
      right_inv := by intro s; simp [extend] }
  rw [← Fintype.sum_prod_type' (fun s x => f (extend s x))]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem extend_mem (s : Sample P k) (x : ↥P) (y : Plane K) :
    y ∈ roots P (extend s x) ↔ y ∈ roots P s ∧ y + (x.val - s.1.val) ∈ P := by
  simp only [roots, extend, mem_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  tauto

theorem extend_count (s : Sample P k) (x : ↥P) :
    ((P ×ˢ roots P s).filter fun p => p.1 - p.2 = x.val - s.1.val).card =
      (roots P (extend s x)).card := by
  apply card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨h, he⟩ := mem_filter.mp hp
    apply (extend_mem s x _).mpr
    rw [← he, add_sub_cancel]
    exact ⟨(mem_product.mp h).2, (mem_product.mp h).1⟩
  · rintro ⟨a,b⟩ h ⟨a',b'⟩ h' he
    change b = b' at he
    subst b'
    exact Prod.ext (sub_left_inj.mp ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)) rfl
  · intro y hy
    obtain ⟨hy₁, hy₂⟩ := (extend_mem s x y).mp hy
    exact ⟨(y + (x.val - s.1.val),y), mem_filter.mpr ⟨mem_product.mpr ⟨hy₂,hy₁⟩,
      add_sub_cancel_left _ _⟩, rfl⟩

theorem extend_surprise (s : Sample P k) (x : ↥P) :
    -log (gapProb P (roots P s) (x.val - s.1.val)) =
      log P.card + rootLog P k s - rootLog P (k+1) (extend s x) := by
  have hh : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨_,x.property⟩)
  have hr : (0 : ℝ) < (roots P s).card := by exact_mod_cast card_pos.mpr (roots_nonempty P s)
  have he : (0 : ℝ) < (roots P (extend s x)).card := by
    exact_mod_cast card_pos.mpr (roots_nonempty P (extend s x))
  unfold gapProb rootLog
  rw [extend_count, card_product, Nat.cast_mul, log_div he.ne' (by positivity),
    log_mul hh.ne' hr.ne', neg_sub]

private theorem sum_marginal (k : ℕ) (hp : P.Nonempty) :
    (P.card : ℝ) * (∑ s : Sample P k, differenceEntropy P (roots P s)) =
      (P.card : ℝ) * ∑ s : Sample P k, (log P.card + rootLog P k s) -
        ∑ t : Sample P (k+1), rootLog P (k+1) t := by
  calc
    _ = ∑ s : Sample P k, ∑ y ∈ roots P s,
        (∑ x ∈ P, -log (gapProb P (roots P s) (x-y))) / (roots P s).card := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      have hr : (0 : ℝ) < (roots P s).card := by exact_mod_cast card_pos.mpr (roots_nonempty P s)
      rw [← sum_div, sum_comm, cost_gap hp (roots_nonempty P s), eq_div_iff hr.ne']
      ring
    _ = ∑ s : Sample P k, ∑ x ∈ P, -log (gapProb P (roots P s) (x-s.1.val)) :=
      exchange_pin P k (fun U y => ∑ x ∈ P, -log (gapProb P U (x-y)))
    _ = ∑ s : Sample P k, ∑ x : ↥P, (log P.card + rootLog P k s -
        rootLog P (k+1) (extend s x)) := by
      apply sum_congr rfl
      intro s _
      rw [sum_subtype P (fun _ => Iff.rfl)]
      exact sum_congr rfl fun x _ => extend_surprise s x
    _ = _ := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe,
        ← mul_sum, sum_extend]

end Marginal

section Averaging

variable {K : Subfield ℝ} {P : Finset (Plane K)}

theorem unscale (hp : P.Nonempty) (k : ℕ) (f : Sample P k → ℝ) :
    (∑ s, f s) = (Fintype.card (Sample P k) : ℝ) * avg univ (weight P k) f := by
  have hn : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hp
  have hc : 0 < (Fintype.card (Sample P k) : ℝ) := by rw [sample_card]; positivity
  unfold avg weight
  rw [← mul_sum, mul_inv_cancel_left₀ hc.ne']

/-- One independent leaf costs the increment in the mean log count of roots. -/
theorem marginal (k : ℕ) (hp : P.Nonempty) :
    avg univ (weight P k) (fun s => differenceEntropy P (roots P s)) =
      log P.card + excess P k := by
  have hn : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hp
  have hc : 0 < (Fintype.card (Sample P k) : ℝ) := by rw [sample_card]; positivity
  have hs : (Fintype.card (Sample P (k+1)) : ℝ) =
      (P.card : ℝ) * Fintype.card (Sample P k) := by
    rw [sample_card, sample_card, pow_succ']
  have h := sum_marginal k hp
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, unscale hp k,
    unscale hp k (rootLog P k), unscale hp (k+1), hs] at h
  apply mul_left_cancel₀ (mul_pos hn hc).ne'
  unfold excess meanLog
  linarith only [h]

private theorem swap_average {α : Type*} [Fintype α] {w : α → ℝ}
    (mass : ∑ s, w s = 1) (c : ℝ) (f : α → α → ℝ) :
    c + avg univ w (fun i => avg univ w (f i)) =
      ∑ j, w j * (c + avg univ w (fun i => f i j)) := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, mass, one_mul]
  apply congrArg (c + ·)
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Conditional subadditivity for any record length and every nonempty finite
configuration. In particular, there is no small-distance-set assumption. -/
theorem two_star_subadditivity (k : ℕ) (hp : P.Nonempty) :
    ((k : ℝ) + 1) * log P.card - meanLog P k +
      avg univ (weight P k) (fun i => avg univ (weight P k) (difference P k i))
    ≤ ((k : ℝ) + 1) * (log P.card + excess P k) := by
  let w := weight P k
  let c := ((k : ℝ) + 1) * log P.card - meanLog P k
  have mass : ∑ s, w s = 1 := weights_sum P k hp
  calc
    _ = ∑ j, w j * (c + avg univ w (fun i => difference P k i j)) :=
      swap_average mass c (difference P k)
    _ ≤ ∑ j, w j * (((k : ℝ) + 1) * differenceEntropy P (roots P j)) := by
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (fixed_subadditivity k hp (roots_nonempty P j))
        (by unfold w weight; positivity)
    _ = _ := by
      rw [← marginal k hp]
      unfold avg
      rw [mul_sum]
      exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem subadditivity : SubadditivityInput := by
  intro K P hP
  exact two_star_subadditivity _ (card_pos.mp (by omega : 0 < P.card))

/-- Remaining inputs are the mixed two-output estimate, the collision estimate
on large subsets, and a low-cost predictor for displacements given the shape. -/
theorem many_shapes_from_three (pair : PairInput) (energy : EnergyInput)
    (recovery : RecoveryInput) : Reduction.ManyShapes :=
  many_shapes_of_energy pair energy subadditivity recovery

end Averaging

end
end Erdos657.Lower
