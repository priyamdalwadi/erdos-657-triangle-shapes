import Erdos657.Pair

/-!
# From mixed distance energy to the weighted support estimate

We bin by the integer part of the full surprisal. This shifts the origin of
the bin labels by approximately `log n` compared with the manuscript.
The positive-distance estimate below is unaffected by constant factors in
the bin scales. The diagonal is counted separately.
-/

namespace Erdos657.Lower

noncomputable section

open Finset Real Filter Erdos657.Reduction Erdos657.Shapes

variable {K : Subfield ℝ} {P U : Finset (Plane K)}

def bin (P U : Finset (Plane K)) (v : Plane K) : ℕ := ⌊-log (gapProb P U v)⌋₊

def band (P U : Finset (Plane K)) (i : ℕ) :=
  (gaps P U).filter fun v => bin P U v = i

def bounds (P : Finset (Plane K)) := range (⌊2 * log P.card⌋₊ + 1)

theorem bin_range (hu : U ⊆ P) (hne : U.Nonempty) {v : Plane K} (hv : v ∈ gaps P U) :
    bin P U v ∈ bounds P := by
  obtain ⟨z,hz,he⟩ := mem_image.mp hv
  have hp := hne.mono hu
  have hm : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hne
  have hn : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  let T := (P ×ˢ U).filter (fun p => p.1 - p.2 = v)
  have ht : 1 ≤ (T.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show T.Nonempty from ⟨z,mem_filter.mpr ⟨hz,he⟩⟩)
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.floor_mono
  change -log ((T.card : ℝ) / (P ×ˢ U).card) ≤ _
  rw [card_product, Nat.cast_mul, log_div (by linarith) (by positivity),
    log_mul hn.ne' hm.ne']
  linarith only [log_nonneg ht, log_le_log hm (Nat.cast_le.mpr (card_le_card hu))]

theorem band_size (hu : U ⊆ P) (hne : U.Nonempty) (i : ℕ) :
    ((band P U i).card : ℝ) ≤ exp (i + 1 : ℝ) := by
  obtain ⟨hp,hm⟩ := gap_law (hne.mono hu) hne
  have h : (band P U i).card * exp (-(i + 1 : ℝ)) ≤ 1 := by
    calc
      _ = ∑ _v ∈ band P U i, exp (-(i + 1 : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ band P U i, gapProb P U v := by
        apply sum_le_sum
        intro v hv
        obtain ⟨hv', rfl⟩ := mem_filter.mp hv
        apply (log_le_log_iff (exp_pos _) (hp v hv')).mp
        rw [log_exp]
        unfold bin
        linarith only [Nat.lt_floor_add_one (-log (gapProb P U v))]
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun v hv _ => (hp v hv).le)).trans_eq hm
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at h
  exact h

private theorem bin_weight (hu : U ⊆ P) (hne : U.Nonempty) {x y : Plane K}
    (hx : x ∈ gaps P U) (hy : y ∈ gaps P U) :
    pairWeight P U (x,y) ≤ exp (-(3 / 4 * ((bin P U x : ℝ) + bin P U y))) := by
  obtain ⟨hp,hm⟩ := gap_law (hne.mono hu) hne
  have h (z) (hz : z ∈ gaps P U) : (bin P U z : ℝ) ≤ -log (gapProb P U z) := by
    apply Nat.floor_le
    apply neg_nonneg.mpr
    apply log_nonpos (hp z hz).le
    rw [← hm]
    exact single_le_sum (f := gapProb P U) (fun w hw => (hp w hw).le) hz
  unfold pairWeight
  rw [rpow_def_of_pos (mul_pos (hp x hx) (hp y hy)), log_mul (hp x hx).ne' (hp y hy).ne',
    exp_le_exp]
  linarith only [h x hx, h y hy]

def squaredGap (p : Plane K × Plane K) := Heron.sq (p.1 - p.2)

def edges (A B : Finset (Plane K)) (r : K) :=
  (A ×ˢ B).filter fun p => squaredGap p = r

/-- The mixed estimate sees only positive distances in the original set. -/
def mixed (P A B : Finset (Plane K)) : ℝ :=
  ∑ r ∈ distances P, ((edges A B r).card : ℝ) ^ 2

private theorem diagonal (A B : Finset (Plane K)) :
    ((edges A B 0).card : ℝ) ^ 2 ≤ (A.card : ℝ) * B.card := by
  have he : ∀ p ∈ edges A B 0, p.1 = p.2 := by
    intro p hp
    have h := (mem_filter.mp hp).2
    unfold squaredGap Heron.sq at h
    have h₁ := sq_nonneg (p.1 - p.2).1
    have h₂ := sq_nonneg (p.1 - p.2).2
    have hx : (p.1 - p.2).1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hy : (p.1 - p.2).2 = 0 := sq_eq_zero_iff.mp (by linarith)
    exact sub_eq_zero.mp (Prod.ext hx hy)
  have h₁ : (edges A B 0).card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
    exact fun a ha b hb hab => Prod.ext hab ((he a ha).symm.trans (hab.trans (he b hb)))
  have h₂ : (edges A B 0).card ≤ B.card := by
    apply card_le_card_of_injOn Prod.snd (fun _ h => (mem_product.mp (mem_filter.mp h).1).2)
    exact fun a ha b hb hab => Prod.ext ((he a ha).trans (hab.trans (he b hb).symm)) hab
  rw [sq]
  exact_mod_cast Nat.mul_le_mul h₁ h₂

private theorem distance_cauchy (P A B : Finset (Plane K)) :
    ((pairSupport P U ∩ (A ×ˢ B)).card : ℝ)^2 ≤
      ((distances P).card + 1 : ℝ) * ((A.card : ℝ) * B.card + mixed P A B) := by
  let D := insert 0 (distances P)
  let T := pairSupport P U ∩ (A ×ˢ B)
  have hz : (0 : K) ∉ distances P := notMem_erase _ _
  have maps : Set.MapsTo (squaredGap (K := K)) (T : Set (Plane K × Plane K)) (D : Set K) := by
    intro p hp
    obtain ⟨⟨u,x,y⟩, h, rfl⟩ := mem_image.mp (mem_inter.mp hp).1
    obtain ⟨_, hx, hy⟩ := by simpa only [mem_product] using h
    have he : squaredGap (output (u,x,y)) = Heron.sq (x-y) := by
      simp only [squaredGap, output, sub_sub_sub_cancel_right]
    rw [he]
    by_cases h₀ : Heron.sq (x-y) = 0
    · exact mem_insert.mpr (Or.inl h₀)
    · exact mem_insert.mpr (Or.inr (mem_erase.mpr
        ⟨h₀, mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩))
  have hT : (T.card : ℝ) ≤ ∑ r ∈ D, ((edges A B r).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
    apply sum_le_sum
    intro r _
    apply Nat.cast_le.mpr
    exact card_le_card fun p hp => mem_filter.mpr
      ⟨(mem_inter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have h := sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) (fun r => ((edges A B r).card : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  refine (pow_le_pow_left₀ (by positivity) hT 2).trans (h.trans ?_)
  unfold D
  rw [card_insert_of_notMem hz, Nat.cast_add, Nat.cast_one, sum_insert hz]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (diagonal A B) _) (by positivity)

def BandEnergy (P U : Finset (Plane K)) (A : ℝ) : Prop :=
  ∀ i ∈ bounds P, ∀ j ∈ bounds P,
    mixed P (band P U i) (band P U j) ≤ exp (3 / 2 * ((i : ℝ) + j) + A * log (log P.card))

private theorem bin_product_bound {N A x y a b e : ℝ} (hN : 3 ≤ N) (hl : 1 ≤ log N)
    (hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (ha' : a ≤ exp (x + 1)) (hb' : b ≤ exp (y + 1))
    (he : e ≤ exp (3 / 2 * (x + y) + A * log N)) :
    a * b + e ≤ exp (3 / 2 * (x + y) + (A + 3) * log N) := by
  let d := 3 / 2 * (x + y) + (A + 2) * log N
  have h₀ : 0 ≤ A * log N := mul_nonneg hA (by linarith)
  have h₁ : a * b ≤ exp d := by
    rw [mul_comm]
    refine (mul_le_mul hb' ha' ha (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    unfold d
    linarith
  have h₂ : e ≤ exp d := he.trans (exp_le_exp.mpr (by unfold d; linarith))
  rw [show 3 / 2 * (x + y) + (A + 3) * log N = d + log N by unfold d; ring,
    exp_add, exp_log (by linarith)]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hN (exp_pos d).le, exp_pos d]

private theorem band_sum {A : ℝ} (hA : 0 ≤ A) (hN : 3 ≤ log P.card)
    (hl : 1 ≤ log (log P.card)) (hD : ((distances P).card + 1 : ℝ) ≤ P.card * log P.card)
    (hu : U ⊆ P) (hne : U.Nonempty) (h : BandEnergy P U A)
    {i j : ℕ} (hi : i ∈ bounds P) (hj : j ∈ bounds P) :
    (∑ p ∈ pairSupport P U ∩ (band P U i ×ˢ band P U j), pairWeight P U p) ≤
      exp (log P.card / 2 + (A / 2 + 2) * log (log P.card)) := by
  let N := log P.card
  let B := band P U i
  let C := band P U j
  let T := pairSupport P U ∩ (B ×ˢ C)
  let r := 3 / 4 * ((i : ℝ) + j)
  let d := N / 2 + (A / 2 + 2) * log N
  have hN' : 0 < N := by unfold N; linarith
  have hp : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr (hne.mono hu)
  have hcard : (T.card : ℝ) ≤ exp (d + r) := by
    have h₁ := bin_product_bound hN hl hA (Nat.cast_nonneg i) (Nat.cast_nonneg j)
      (Nat.cast_nonneg _) (band_size hu hne i) (band_size hu hne j) (h i hi j hj)
    have h₂ : ((distances P).card + 1 : ℝ) ≤ exp (N + log N) := by
      rw [exp_add, exp_log hN']
      unfold N
      rw [exp_log hp]
      exact hD
    apply le_of_sq_le_sq _ (exp_pos _).le
    refine (distance_cauchy (U := U) P B C).trans ?_
    rw [mul_comm]
    refine (mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le).trans_eq ?_
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    unfold d N r
    ring
  calc
    _ ≤ ∑ _p ∈ T, exp (-r) := by
      apply sum_le_sum
      rintro ⟨x,y⟩ hp'
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_inter.mp hp').2
      obtain ⟨hx',hx''⟩ := mem_filter.mp hx
      obtain ⟨hy',hy''⟩ := mem_filter.mp hy
      have hw := bin_weight hu hne hx' hy'
      change bin P U x = i at hx''
      change bin P U y = j at hy''
      rw [hx'',hy''] at hw
      exact hw
    _ ≤ exp d := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (exp_pos _).le).trans_eq ?_
      rw [← exp_add, add_neg_cancel_right]

theorem weighted_of_bands {A : ℝ} (hA : 0 ≤ A) (hN : 3 ≤ log P.card)
    (hl : 1 ≤ log (log P.card)) (hD : ((distances P).card + 1 : ℝ) ≤ P.card * log P.card)
    (hu : U ⊆ P) (hne : U.Nonempty) (h : BandEnergy P U A) :
    WeightedBound P U ((A / 2 + 6) * log (log P.card)) := by
  let N := log P.card
  let I := bounds P ×ˢ bounds P
  let f := fun p : Plane K × Plane K => (bin P U p.1, bin P U p.2)
  have hN' : 0 < N := by unfold N; linarith
  have hsize : ((bounds P).card : ℝ) ≤ N ^ 2 := by
    rw [bounds, card_range, Nat.cast_add, Nat.cast_one]
    have hh := Nat.floor_le (show 0 ≤ 2 * log P.card by linarith)
    unfold N
    nlinarith only [hh, hN, sq_nonneg (log P.card - 2)]
  have card : (I.card : ℝ) ≤ exp (4 * log N) := by
    unfold I
    rw [card_product, Nat.cast_mul]
    refine (mul_le_mul hsize hsize (by positivity) (by positivity)).trans_eq ?_
    rw [← pow_add, ← exp_log (pow_pos hN' (2+2)), log_pow]
    norm_num
  have mem : ∀ p ∈ pairSupport P U, p.1 ∈ gaps P U ∧ p.2 ∈ gaps P U := by
    intro p hp
    obtain ⟨⟨u,x,y⟩,hm,rfl⟩ := mem_image.mp hp
    simp only [mem_product] at hm
    exact ⟨mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hm.2.1,hm.1⟩,rfl⟩,
      mem_image.mpr ⟨(y,u),mem_product.mpr ⟨hm.2.2,hm.1⟩,rfl⟩⟩
  have maps : ∀ p ∈ pairSupport P U, f p ∈ I := fun p hp =>
    mem_product.mpr ⟨bin_range hu hne (mem p hp).1, bin_range hu hne (mem p hp).2⟩
  unfold WeightedBound
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _l ∈ I, exp (N / 2 + (A / 2 + 2) * log N) := by
      apply sum_le_sum
      rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      have eq : (pairSupport P U).filter (fun p => f p = (i,j)) =
          pairSupport P U ∩ (band P U i ×ˢ band P U j) := by
        ext p
        simp only [mem_filter, f, Prod.mk.injEq, mem_inter, mem_product, band]
        exact ⟨fun hp => ⟨hp.1,⟨(mem p hp.1).1,hp.2.1⟩,(mem p hp.1).2,hp.2.2⟩,
          fun hp => ⟨hp.1,hp.2.1.2,hp.2.2.2⟩⟩
      rw [eq]
      exact band_sum hA hN hl hD hu hne h hi hj
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right card (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      unfold N
      congr 1
      ring

/-- Mixed energy at the two scales, on nonzero squared distances. -/
def MixedInput : Prop :=
  ∀ C b : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∃ n₀ : ℕ,
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∀ U ⊆ P, U.Nonempty → BandEnergy P U A

theorem weighted_of_mixed (mixedBound : MixedInput) : WeightedInput := by
  intro C b
  obtain ⟨A,hA,n₀,geom⟩ := mixedBound C b
  have growth : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₁,h₁⟩ := eventually_atTop.mp (growth.eventually_ge_atTop (C + 3 : ℝ))
  obtain ⟨n₂,h₂⟩ := eventually_atTop.mp ((tendsto_log_atTop.comp growth).eventually_ge_atTop 1)
  refine ⟨A / 2 + 6, by positivity, n₀ + n₁ + n₂, ?_⟩
  intro K hK P hn hp hd U hu hne
  have hN := h₁ P.card (by omega)
  have hD : ((distances P).card + 1 : ℝ) ≤ P.card * log P.card := by
    have hR : (1 : ℝ) ≤ P.card := by exact_mod_cast card_pos.mpr (hne.mono hu)
    have hd' : ((distances P).card : ℝ) ≤ C * (P.card : ℝ) := by exact_mod_cast hd
    linarith only [hR,hd',mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg P.card : (0 : ℝ) ≤ _)]
  exact weighted_of_bands hA (by linarith) (h₂ P.card (by omega)) hD hu hne
    (geom K hK P (by omega) hp hd U hu hne)

theorem many_shapes_of_mixed (mixedBound : MixedInput) (energy : ProgressionEnergy)
    (recovery : RecoveryInput) : ManyShapes :=
  many_shapes_of_weighted (weighted_of_mixed mixedBound) energy recovery

end
end Erdos657.Lower
