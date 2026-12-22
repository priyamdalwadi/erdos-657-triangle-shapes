import Erdos657.Costs
import Mathlib.Data.Fintype.BigOperators

/-!
# Paying for finitely many concentrated measurements

Each scalar measurement must have a heavy atom on every sufficiently large
subsample. We keep a bounded alphabet of frequent values for each measurement.
The union of the tails is small. A second uniform code on all observed records
handles these tails, regardless of the size of the integers being transmitted.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Real

variable {α β γ ι : Type*}

/-- A quantitative form of non-dispersion at one scale. -/
def Clumped (T : Finset α) (f : α → ℤ) (H J : ℕ) : Prop :=
  ∀ S ⊆ T, T.card < S.card * H →
    ∃ z : ℤ, T.card ≤ (S.filter fun t => f t = z).card * J

theorem Clumped.frequent {T : Finset α} {f : α → ℤ} {H J : ℕ}
    (h : Clumped T f H J) :
    ∃ R : Finset ℤ, R.card ≤ J ∧ (T.filter fun t => f t ∉ R).card * H ≤ T.card := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨∅, by simp⟩
  let r (z : ℤ) := (T.filter fun t => f t = z).card
  let R := (T.image f).filter fun z => T.card ≤ r z * J
  refine ⟨R, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hT.card_pos
    calc
      _ = ∑ _z ∈ R, T.card := by simp
      _ ≤ ∑ z ∈ R, r z * J := sum_le_sum fun _ hz => (mem_filter.mp hz).2
      _ ≤ _ := by
        rw [← sum_mul, mul_comm J]
        apply Nat.mul_le_mul_right
        unfold r
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_filter_le _ _
  · by_contra! big
    let S := T.filter fun t => f t ∉ R
    obtain ⟨z, hz⟩ := h S (filter_subset _ _) big
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (S.filter fun t => f t = z).card from
      Nat.pos_of_mul_pos_right (hT.card_pos.trans_le hz))
    obtain ⟨hS, rfl⟩ := mem_filter.mp ht
    obtain ⟨ht', hn⟩ := mem_filter.mp hS
    apply hn
    exact mem_filter.mpr ⟨mem_image_of_mem f ht', hz.trans
      (Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ (filter_subset _ _))))⟩

open scoped Classical in
/-- A product alphabet and a single exceptional tail for all coordinates. -/
theorem joint [Fintype ι] {T : Finset α} (f : α → ι → ℤ) {m J : ℕ}
    (hm : Fintype.card ι ≤ m)
    (h : ∀ i, Clumped T (fun x => f x i) (12000 * (m + 1)) J) :
    ∃ R : Finset (ι → ℤ), R.card ≤ (J + 1)^m ∧
      (T.filter fun x => f x ∉ R).card * 12000 ≤ T.card := by
  classical
  choose S hS htail using fun i => (h i).frequent
  let bad (i : ι) := T.filter fun x => f x i ∉ S i
  refine ⟨Fintype.piFinset S, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _i : ι, (J+1) := prod_le_prod' fun i _ => (hS i).trans (Nat.le_succ J)
      _ = (J+1)^Fintype.card ι := by simp
      _ ≤ (J+1)^m := Nat.pow_le_pow_right (Nat.succ_pos J) hm
  · have sub : (T.filter fun x => f x ∉ Fintype.piFinset S) ⊆ univ.biUnion bad := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      rw [Fintype.mem_piFinset, not_forall] at hx'
      obtain ⟨i, hi⟩ := hx'
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hx,hi⟩⟩
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
    rw [mul_assoc]
    calc
      _ ≤ (∑ i : ι, (bad i).card) * (12000 * (m+1)) :=
        Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
      _ ≤ ∑ _i : ι, T.card := by rw [sum_mul]; exact sum_le_sum fun i _ => htail i
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul, card_univ, mul_comm T.card]
        exact Nat.mul_le_mul_right _ (hm.trans (Nat.le_succ m))

private theorem half (S : Finset ℕ) {r : ℝ} (hr : 0 < r) (h : (S.card : ℝ) ≤ r) :
    (∑ _j ∈ S, (2*r)⁻¹) ≤ (1:ℝ)/2 := by
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith only [h]

private theorem number (S : Finset β) : ∃ e : β → ℕ, Set.InjOn e S := by
  classical
  let e := Fintype.equivFin ↥S
  refine ⟨fun x => if hx : x ∈ S then (e ⟨x,hx⟩).val else 0, ?_⟩
  intro x hx y hy he
  change x ∈ S at hx
  change y ∈ S at hy
  simp only [dif_pos hx, dif_pos hy] at he
  exact congrArg Subtype.val (e.injective (Fin.ext he))

/-- Exact coding from a bounded list and a tail occupying at most 1/12000
of the samples. The support of all records can be as large as n². -/
theorem cheap_aux [DecidableEq β] (S : Finset α) (T : Finset γ) (draw : γ → α)
    (record : α → β) (R : Finset β) {B n : ℕ}
    (hb : 0 < B) (hn : 2 ≤ n) (hbig : (2*B)^4000 ≤ n)
    (hs : S.card ≤ n^2) (hr : R.card ≤ B)
    (ht : (T.filter fun t => record (draw t) ∉ R).card * 12000 ≤ T.card) :
    ∃ (a : α → ℕ) (w : ℕ → ℝ),
      (∀ j ∈ S.image a, 0 < w j) ∧ (∑ j ∈ S.image a, w j) ≤ 1 ∧
      (∑ t ∈ T, -log (w (a (draw t)))) ≤ T.card * (log n / 2000) ∧
      ∀ x ∈ S, ∀ y ∈ S, a x = a y → record x = record y := by
  classical
  obtain ⟨e, he⟩ := number (S.image record)
  let a := e ∘ record
  let L := R.image e
  let w (j : ℕ) : ℝ := (if j ∈ L then (2 * (B : ℝ))⁻¹ else 0) + (2 * (n : ℝ)^2)⁻¹
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hn']
  have hb₁ : (1 : ℝ) ≤ B := by exact_mod_cast hb
  have hb₀ : (0 : ℝ) < B := by linarith only [hb₁]
  refine ⟨a,w,?_,?_,?_,fun x hx y hy hxy =>
    he (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hxy⟩
  · intro j _
    unfold w
    split <;> positivity
  · unfold w
    rw [sum_add_distrib, ← sum_filter]
    have h₁ : ((S.image a).filter fun j => j ∈ L).card ≤ B :=
      (card_le_card (show ((S.image a).filter fun j => j ∈ L) ⊆ L from
        fun _ hj => (mem_filter.mp hj).2)).trans (card_image_le.trans hr)
    have h₂ : (S.image a).card ≤ n^2 := card_image_le.trans hs
    exact (add_le_add (half _ hb₀ (by exact_mod_cast h₁))
      (half _ (pow_pos hn₀ 2) (by exact_mod_cast h₂))).trans (by norm_num)
  · have hbase : 0 ≤ log (2 * (B : ℝ)) := log_nonneg (by linarith only [hb₁])
    have hcost (t : γ) : -log (w (a (draw t))) ≤
        log (2 * (B : ℝ)) + if record (draw t) ∉ R then 3 * log n else 0 := by
      by_cases good : record (draw t) ∈ R
      · rw [if_neg (not_not.mpr good), add_zero]
        have hw : (2 * (B : ℝ))⁻¹ ≤ w (a (draw t)) := by
          unfold w
          rw [if_pos (show a (draw t) ∈ L from mem_image_of_mem e good)]
          exact le_add_of_nonneg_right (by positivity)
        simpa only [log_inv, neg_neg] using
          neg_le_neg (log_le_log (by positivity) hw)
      · rw [if_pos good]
        have hw : (2 * (n : ℝ)^2)⁻¹ ≤ w (a (draw t)) := by
          apply le_add_of_nonneg_left
          split <;> positivity
        have hlog := log_le_log (by positivity) hw
        rw [log_inv, log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at hlog
        linarith only [hlog, hbase, log_le_log (by norm_num) hn']
    refine (sum_le_sum (s := T) (fun t _ => hcost t)).trans ?_
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hpow : (2 * (B : ℝ))^4000 ≤ n := by exact_mod_cast hbig
    have hlog := log_le_log (by positivity) hpow
    rw [log_pow, Nat.cast_ofNat] at hlog
    have htail : ((T.filter fun t => record (draw t) ∉ R).card : ℝ) * 12000 ≤ T.card :=
      by exact_mod_cast ht
    have hpos : 0 ≤ log n := log_nonneg (by linarith only [hn'])
    linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg T.card),
      mul_le_mul_of_nonneg_right htail hpos]

end Erdos657.Lower.LocalSites
