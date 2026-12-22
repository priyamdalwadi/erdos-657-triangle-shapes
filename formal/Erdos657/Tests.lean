import Erdos657.Decoder

/-!
A list of tests on a finite set. A known answer permits skipping the
corresponding code symbol. The skipped tests may vary with the receiver.
The estimate on the total charge does not depend on the length of the list.
-/

noncomputable section
namespace Erdos657.Tests
open Real Finset
variable {α γ : Type} (S : Finset α)

def part (f : α → ℕ) (j : ℕ) := S.filter fun y => f y = j
theorem mem_part (f : α → ℕ) {x : α} (hx : x ∈ S) : x ∈ part S f (f x) :=
  mem_filter.mpr ⟨hx, rfl⟩

def loss (S : Finset α) (bad : (α → ℕ) → Bool) (x : α) : List (α → ℕ) → ℝ
  | [] => log S.card
  | f :: fs =>
    let T := part S f (f x)
    (if bad f then log S.card - log T.card else 0) + loss T bad x fs

theorem loss_mass (bad : (α → ℕ) → Bool) (fs : List (α → ℕ)) (U : Finset α)
    (hU : U ⊆ S) (h : ∀ f ∈ fs, bad f = false → ∀ x ∈ U, ∀ y ∈ U, f x = f y) :
    ∑ x ∈ U, exp (-loss S bad x fs) ≤ 1 := by
  classical
  induction fs generalizing U S with
  | nil =>
    rcases S.eq_empty_or_nonempty with he|hne
    · simp [show U = ∅ by simpa [he] using hU]
    have hpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
    simp only [loss, exp_neg, exp_log hpos, sum_const, nsmul_eq_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hpos, one_mul]
    exact_mod_cast card_le_card hU
  | cons f fs ih =>
    have rest := fun g hg => h g (List.mem_cons_of_mem f hg)
    cases hb : bad f with
    | false =>
      rcases U.eq_empty_or_nonempty with he|⟨a, ha⟩
      · simp [he]
      have same := fun x hx => h f List.mem_cons_self hb x hx a ha
      have hu : U ⊆ part S f (f a) :=
        fun x hx => mem_filter.mpr ⟨hU hx, same x hx⟩
      refine le_trans (le_of_eq ?_) (ih _ _ hu rest)
      refine sum_congr rfl fun x hx => ?_
      simp [loss, hb, same x hx]
    | true =>
      rcases S.eq_empty_or_nonempty with he|hne
      · simp [show U = ∅ by simpa [he] using hU]
      have hpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
      rw [← sum_fiberwise_of_maps_to (t := S.image f) (g := f)
        (fun x hx => mem_image_of_mem f (hU hx))]
      calc
        _ ≤ ∑ j ∈ S.image f, ((part S f j).card : ℝ) / S.card := by
          refine sum_le_sum fun j hj => ?_
          have ne : (part S f j).Nonempty := by
            obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
            exact ⟨x, mem_part _ _ hx⟩
          have ht : (0 : ℝ) < (part S f j).card := by exact_mod_cast card_pos.mpr ne
          have sub : part U f j ⊆ part S f j := filter_subset_filter _ hU
          have hr := ih _ _ sub (fun g hg hg' x hx y hy =>
            rest g hg hg' x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
          refine le_trans (le_of_eq ?_)
            ((mul_le_mul_of_nonneg_left hr (div_nonneg ht.le hpos.le)).trans_eq (mul_one _))
          rw [mul_sum]
          refine sum_congr rfl fun x hx => ?_
          have he := (mem_filter.mp hx).2
          rw [loss, if_pos hb, he, neg_add, exp_add, neg_sub, exp_sub, exp_log ht, exp_log hpos]
        _ = 1 := by
          have he := sum_fiberwise_of_maps_to (s := S) (t := S.image f) (g := f)
            (fun x hx => mem_image_of_mem f hx) (fun _ => (1 : ℝ))
          simp only [sum_const, nsmul_eq_mul, mul_one] at he
          unfold part
          rw [← sum_div, he, div_self hpos.ne']

def lastCell (S : Finset α) (x : α) : List (α → ℕ) → Finset α
  | [] => S
  | f :: fs => lastCell (part S f (f x)) x fs

theorem mem_lastCell (fs : List (α → ℕ)) {x y : α} :
    y ∈ lastCell S x fs ↔ y ∈ S ∧ ∀ f ∈ fs, f y = f x := by
  induction fs generalizing S with
  | nil => simp [lastCell]
  | cons f fs ih =>
    simp only [lastCell, ih, part, mem_filter, List.forall_mem_cons]
    tauto

/-- Across all choices of an extra site, each test is charged at most M times.
The sum telescopes down the single path taken by the fixed first displacement. -/
theorem total_loss {x : α} (hx : x ∈ S) (fs : List (α → ℕ)) (Z : Finset γ)
    (bad : γ → (α → ℕ) → Bool) {M : ℝ}
    (bound : ∀ f ∈ fs, ((Z.filter fun z => bad z f).card : ℝ) ≤ M) :
    ∑ z ∈ Z, loss S (bad z) x fs ≤ M * log S.card +
      (Z.card - M) * log (lastCell S x fs).card := by
  induction fs generalizing S with
  | nil => simp only [loss, lastCell, sum_const, nsmul_eq_mul]; exact le_of_eq (by ring)
  | cons f fs ih =>
    let T := part S f (f x)
    have ht : x ∈ T := mem_part _ _ hx
    have hpos : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr ⟨x, ht⟩
    have hcost : 0 ≤ log S.card - log T.card := sub_nonneg.mpr (log_le_log hpos
      (by exact_mod_cast card_le_card (show T ⊆ S from filter_subset _ _)))
    have hh := mul_le_mul_of_nonneg_right (bound _ List.mem_cons_self) hcost
    have tail := ih T ht (fun g hg => bound _ (List.mem_cons_of_mem f hg))
    simp only [loss, lastCell, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    unfold T at *
    linarith only [hh, tail]

end Erdos657.Tests
