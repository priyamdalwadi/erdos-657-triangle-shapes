import RichJoined

/-!
# A stable interval of size thresholds for a bounded cover

Relaxing the threshold can add each block only once. At any chosen
threshold the uncovered sites must lie in the discarded blocks.
-/
namespace Erdos657.Lower.LocalSites
open Finset

def largeBlocks {α : Type} (P : Finset α) (F : Finset (Finset α)) (m : ℕ) :=
  F.filter fun T => P.card ≤ T.card * m

theorem gap_blocks {α : Type} (P : Finset α) (F : Finset (Finset α))
    {B : ℕ} (b : F.card ≤ B) (m : ℕ → ℕ) (hm : Monotone m) :
    ∃ i ≤ B, largeBlocks P F (m i) = largeBlocks P F (m (i+1)) := by
  by_contra! h
  have growth (i : ℕ) (hi : i ≤ B) :
      (largeBlocks P F (m i)).card < (largeBlocks P F (m (i+1))).card := by
    have sub : largeBlocks P F (m i) ⊆ largeBlocks P F (m (i+1)) := by
      intro T hT
      obtain ⟨hT,hsize⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨hT,hsize.trans (Nat.mul_le_mul_left _ (hm (Nat.le_succ i)))⟩
    exact card_lt_card ⟨sub, fun rev => h i hi (Subset.antisymm sub rev)⟩
  have count (j : ℕ) (hj : j ≤ B+1) : j ≤ (largeBlocks P F (m j)).card := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt ((ih ((Nat.le_succ i).trans hj)).trans_lt
        (growth i (Nat.le_of_succ_le_succ hj)))
  have top : (largeBlocks P F (m (B+1))).card ≤ B := (card_filter_le _ _).trans b
  exact (Nat.not_succ_le_self B) ((count (B+1) le_rfl).trans top)

theorem uncovered_blocks {α : Type} [DecidableEq α] (P : Finset α) (F : Finset (Finset α))
    {B k : ℕ} (b : F.card ≤ B) (cover : ∀ x ∈ P, ∃ T ∈ F, x ∈ T) :
    (P \ (largeBlocks P F k).biUnion id).card * k ≤ B * P.card := by
  let D := F.filter fun T => T.card * k < P.card
  have sub : P \ (largeBlocks P F k).biUnion id ⊆ D.biUnion id := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨T,hT,ht⟩ := cover x hx
    refine mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨hT,?_⟩,ht⟩
    exact lt_of_not_ge fun ge => hn (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨hT,ge⟩,ht⟩)
  refine (Nat.mul_le_mul_right k ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _T ∈ D, P.card := sum_le_sum fun _ hT => (mem_filter.mp hT).2.le
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans b)

end Erdos657.Lower.LocalSites
