import Erdos657.Lower
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Entropy cost of repeated vertices

The two-leaf displacement law on distinct triples is compared directly
with the feasible-root average on independent samples, including repetitions.
-/

namespace Erdos657.Lower

noncomputable section

open Finset Real Erdos657.Shapes Erdos657.Displacements Erdos657.Erasure

variable {K : Subfield ℝ} {P : Finset (Plane K)}

theorem triples_card :
    (triples P).card = P.card * ((P.card - 1) * (P.card - 2)) := by
  have count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ t ∈ s, if p t then 1 else 0 := by simp
  unfold triples
  rw [count, sum_product]
  calc
    _ = ∑ x ∈ P, ∑ y ∈ P.erase x, (P.card - 2) := by
      apply sum_congr rfl
      intro x hx
      rw [sum_product]
      have he : P.erase x = P.filter (fun y => x ≠ y) := by
        ext z
        simp [ne_comm, and_comm]
      rw [he, sum_filter]
      apply sum_congr rfl
      intro y hy
      by_cases h : x ≠ y
      · have he' : P.filter (fun z => x ≠ y ∧ x ≠ z ∧ y ≠ z) = (P.erase x).erase y := by
          ext z
          simp only [mem_filter, mem_erase]
          exact ⟨fun hz => ⟨hz.2.2.2.symm, hz.2.2.1.symm, hz.1⟩,
            fun hz => ⟨hz.2.2, h, hz.2.1.symm, hz.1.symm⟩⟩
        rw [if_pos h]
        refine (count P (fun z => x ≠ y ∧ x ≠ z ∧ y ≠ z)).symm.trans ?_
        rw [he', card_erase_of_mem (mem_erase.mpr ⟨h.symm, hy⟩), card_erase_of_mem hx]
        omega
      · simp [h]
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
      apply Eq.trans (b := ∑ _x ∈ P, (P.card - 1) * (P.card - 2))
      · exact sum_congr rfl fun x hx => by rw [card_erase_of_mem hx]
      · simp

def fibre (P : Finset (Plane K)) (v : Plane K × Plane K) :=
  (triples P).filter fun t => output t = v

private def raw (s : Sample P 2) : Plane K × Plane K × Plane K :=
  (s.1.val, (s.2 0).val, (s.2 1).val)

private theorem raw_injective : Function.Injective (raw (P := P)) := by
  intro s t he
  simp only [raw, Prod.mk.injEq] at he
  apply Prod.ext (Subtype.ext he.1)
  funext i
  fin_cases i
  · exact Subtype.ext he.2.1
  · exact Subtype.ext he.2.2

private theorem fibre_le_roots (s : Sample P 2) :
    (fibre P (output (raw s))).card ≤ (roots P s).card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y,z⟩ ht
    simp only [mem_coe, fibre, triples, mem_filter, mem_product, output, raw, Prod.mk.injEq] at ht
    obtain ⟨⟨⟨hx, hy, hz⟩, _⟩, h₁, h₂⟩ := ht
    refine mem_filter.mpr ⟨hx, ?_⟩
    intro i
    fin_cases i
    · change x + ((s.2 0).val - s.1.val) ∈ P
      rw [← h₁, add_sub_cancel]
      exact hy
    · change x + ((s.2 1).val - s.1.val) ∈ P
      rw [← h₂, add_sub_cancel]
      exact hz
  · rintro ⟨x,y,z⟩ ht ⟨x',y',z'⟩ ht' he
    change x = x' at he
    subst x'
    have h := (mem_filter.mp ht).2.trans (mem_filter.mp ht').2.symm
    simp only [output, Prod.mk.injEq, sub_left_inj] at h
    exact Prod.ext rfl (Prod.ext h.1 h.2)

private theorem log_card_nonneg {α : Type*} (S : Finset α) : 0 ≤ log S.card := by
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h]
  · apply log_nonneg
    exact_mod_cast h

/-- Displacements together with the choice of the pin determine the whole triple. -/
theorem fibre_cost :
    (∑ t ∈ triples P, log (fibre P (output t)).card) ≤
      ∑ s : Sample P 2, rootLog P 2 s := by
  have sub : triples P ⊆ (univ : Finset (Sample P 2)).image raw := by
    rintro ⟨x, y, z⟩ ht
    simp only [triples, mem_filter, mem_product] at ht
    obtain ⟨⟨hx, hy, hz⟩, _⟩ := ht
    exact mem_image.mpr ⟨(⟨x,hx⟩, ![⟨y,hy⟩,⟨z,hz⟩]), mem_univ _, rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => log_card_nonneg _)).trans ?_
  rw [sum_image raw_injective.injOn]
  apply sum_le_sum
  intro s _
  rcases Nat.eq_zero_or_pos (fibre P (output (raw s))).card with h | h
  · rw [h, Nat.cast_zero, log_zero]
    exact log_card_nonneg _
  · apply log_le_log
    · exact_mod_cast h
    · exact_mod_cast fibre_le_roots s

/-- Entropy of the distinct-pair output equals the logarithm of the sample
count minus the expected logarithm of the fibre size. -/
theorem entropy_fibre (hp : 3 ≤ P.card) :
    (triples P).card * pairEntropy P =
      (triples P).card * log (triples P).card - ∑ t ∈ triples P, log (fibre P (output t)).card := by
  have ht : 0 < ((triples P).card : ℝ) := by exact_mod_cast card_pos.mpr (triples_nonempty hp)
  have maps : ∀ t ∈ triples P, output t ∈ support P := fun t ht => mem_image_of_mem output ht
  calc
    _ = ∑ v ∈ support P, ∑ _t ∈ fibre P v, -log (prob P v) := by
      unfold pairEntropy entropy
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      change ((triples P).card : ℝ) * ((fibre P v).card / ((triples P).card : ℝ)) * _ = _
      rw [mul_div_cancel₀ _ ht.ne']
    _ = ∑ t ∈ triples P, -log (prob P (output t)) :=
      sum_fiberwise_of_maps_to' maps (fun v => -log (prob P v))
    _ = ∑ t ∈ triples P, (log (triples P).card - log (fibre P (output t)).card) := by
      apply sum_congr rfl
      intro t h
      have hf : 0 < ((fibre P (output t)).card : ℝ) := by
        exact_mod_cast card_pos.mpr (show (fibre P (output t)).Nonempty from
          ⟨t, mem_filter.mpr ⟨h, rfl⟩⟩)
      change -log ((fibre P (output t)).card / ((triples P).card : ℝ)) = _
      rw [log_div hf.ne' ht.ne', neg_sub]
    _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]

theorem root_cost_two (hp : 3 ≤ P.card) :
    (∑ t ∈ triples P, log (fibre P (output t)).card) ≤
      (P.card : ℝ) ^ 3 * meanLog P 2 := by
  have hn : 0 < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  have hc : Fintype.card (Sample P 2) = P.card ^ 3 := by
    simp [Sample]
    ring
  refine fibre_cost.trans_eq ?_
  unfold meanLog avg weight
  rw [hc, Nat.cast_pow, ← mul_sum, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private theorem flag_cost {n t : ℝ} (hn : 6 ≤ n) (ht : 0 < t)
    (count : t = n * (n - 1) * (n - 2)) :
    t * (3 * log n - log t) ≤ n ^ 3 * log 2 := by
  have hn' : 0 < n := by linarith
  have h := log_le_sub_one_of_pos (div_pos (pow_pos hn' 3) ht)
  rw [log_div (by positivity) ht.ne', log_pow] at h
  rw [Nat.cast_ofNat] at h
  have h' := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_sub t (n ^ 3 / t), mul_div_cancel₀ _ ht.ne', mul_one] at h'
  have h₂ : 1 / 2 ≤ log 2 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at hh
    linarith
  refine h'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ n ^ 3)))
  linarith only [count, mul_le_mul_of_nonneg_left hn (sq_nonneg n), hn']

/-- Repetition correction for every finite point set of cardinality at least six.
This uses no incidence or arithmetic hypotheses. -/
theorem repetition_correction (hP : 6 ≤ P.card) :
    let n := (P.card : ℝ)
    let u := (n ^ 3 - n * (n - 1) * (n - 2)) / n ^ 3
    2 * log n + excess P 0 + excess P 1 ≤ log 2 + (1 - u) * pairEntropy P + u * (3 * log n) := by
  let n := (P.card : ℝ)
  let t := ((triples P).card : ℝ)
  let u := (n ^ 3 - n * (n - 1) * (n - 2)) / n ^ 3
  have hn : 6 ≤ n := by unfold n; exact_mod_cast hP
  have hn' : 0 < n := by linarith
  have hp : 3 ≤ P.card := by omega
  have ht : 0 < t := by unfold t; exact_mod_cast card_pos.mpr (triples_nonempty hp)
  have hc : t = n * (n - 1) * (n - 2) := by
    unfold t n
    rw [triples_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    norm_num
    ring
  have hu : n ^ 3 * u = n ^ 3 - t := by
    unfold u
    rw [mul_div_cancel₀ _ (by positivity), hc]
  change 2 * log n + excess P 0 + excess P 1 ≤ log 2 + (1 - u) * pairEntropy P + u * (3 * log n)
  unfold excess
  rw [meanLog_zero P (card_pos.mp (by omega))]
  apply le_of_mul_le_mul_left _ (pow_pos hn' 3)
  have hf := flag_cost hn ht hc
  have he := entropy_fibre hp
  have hr := root_cost_two hp
  have hu₁ := congrArg (fun x => x * pairEntropy P) hu
  have hu₂ := congrArg (fun x => x * log n) hu
  dsimp [t, n] at hf hu₁ hu₂ ⊢
  linarith only [hf, he, hr, hu₁, hu₂]

end
end Erdos657.Lower
