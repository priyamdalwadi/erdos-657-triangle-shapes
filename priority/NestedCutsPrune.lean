import GridEnergy

/-!
# Pruning light prefix cells, starting at the leaves

Each level has its own bound on the number of cells. Pruning proceeds
from deep to shallow so that every surviving deeper cell remains
unchanged when pruning a shallower one.
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Geometry.Grid
open scoped Classical

variable {ι α : Type} {S T : Finset ι} {q : ℕ → ι → α}
  {M : ℕ → ℕ} {L C n i : ℕ}

def prune (S : Finset ι) (a : ι → α) (C m n : ℕ) :=
  S.filter fun x => n ≤ C*m*(cell S a (a x)).card

theorem prune_cost (a : ι → α) {m : ℕ} (cnt : (S.image a).card ≤ m)
    (C n : ℕ) (hm : 0 < m) :
    C*(S \ prune S a C m n).card ≤ n := by
  let R := S \ prune S a C m n
  have sub : R ⊆ S := sdiff_subset
  have hit : Set.MapsTo a (R : Set ι) (S.image a) := fun x hx =>
    mem_image_of_mem _ (sub hx)
  have cost (b : α) (_ : b ∈ S.image a) :
      C*m*(R.filter (fun x => a x = b)).card ≤ n := by
    rcases (R.filter (fun x => a x = b)).eq_empty_or_nonempty with e|⟨x,hx⟩
    · simp [e]
    obtain ⟨hr,rfl⟩ := mem_filter.mp hx
    have no : x ∉ prune S a C m n := (mem_sdiff.mp (show x ∈ S \ prune S a C m n from hr)).2
    have small : C*m*(cell S a (a x)).card < n := lt_of_not_ge fun e =>
      no (mem_filter.mpr ⟨sub hr,e⟩)
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))).trans small.le
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [← mul_assoc,mul_comm m C]
  have b := sum_le_sum cost
  rw [← mul_sum,← card_eq_sum_card_fiberwise hit,sum_const,smul_eq_mul] at b
  exact b.trans (Nat.mul_le_mul_right n cnt)

theorem prune_preserves {a b : ι → α} {m : ℕ} (f : Refines S a b)
    {x : ι} (hx : x ∈ prune S a C m n) :
    cell (prune S a C m n) b (b x) = cell S b (b x) := by
  refine Subset.antisymm (filter_subset_filter _ (filter_subset _ _)) ?_
  intro y hy
  obtain ⟨hy,e⟩ := mem_cell.mp hy
  obtain ⟨hx,p⟩ := mem_filter.mp hx
  exact mem_cell.mpr ⟨mem_filter.mpr ⟨hy,by rw [f y hy x hx e]; exact p⟩,e⟩

theorem prune_levels (refines : ∀ i j, i ≤ j → Refines S (q i) (q j))
    (cnt : ∀ i < L, (S.image (q i)).card ≤ M i)
    (pos : ∀ i < L, 0 < M i) (C n : ℕ) :
    ∃ W ⊆ S, C*(S \ W).card ≤ L*n ∧
      ∀ i < L, ∀ x ∈ W, n ≤ C*M i*(cell W (q i) (q i x)).card := by
  suffices go : ∀ j i, i+j = L →
      ∃ W ⊆ S, C*(S \ W).card ≤ j*n ∧
        ∀ r, i ≤ r → r < L → ∀ x ∈ W, n ≤ C*M r*(cell W (q r) (q r x)).card by
    obtain ⟨W,sub,l,h⟩ := go L 0 (zero_add _)
    exact ⟨W,sub,l,fun i hi => h i (Nat.zero_le _) hi⟩
  intro j
  induction j with
  | zero =>
    intro i e
    exact ⟨S,Subset.refl _,by simp,fun r ri rl => by omega⟩
  | succ j ih =>
    intro i e
    have il : i < L := by omega
    obtain ⟨T,ts,loss,kept⟩ := ih (i+1) (by omega)
    let W := prune T (q i) C (M i) n
    have wt : W ⊆ T := filter_subset _ _
    refine ⟨W,wt.trans ts,?_,?_⟩
    · have small := prune_cost (q i) ((card_le_card (image_mono _ ts)).trans
        (cnt i il)) C n (pos i il)
      have cover : S \ W ⊆ (S \ T) ∪ (T \ W) := by
        intro x hx
        obtain ⟨xs,no⟩ := mem_sdiff.mp hx
        by_cases h : x ∈ T
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h,no⟩)
        exact mem_union_left _ (mem_sdiff.mpr ⟨xs,h⟩)
      refine (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans ?_
      rw [mul_add,Nat.succ_mul]
      exact Nat.add_le_add loss small
    intro r ri rl x hx
    have f : Refines T (q i) (q r) := fun y hy z hz => refines i r ri _ (ts hy) _ (ts hz)
    rw [show cell W (q r) (q r x) = cell T (q r) (q r x) from prune_preserves f hx]
    rcases ri.eq_or_lt with h|h
    · subst r
      exact (mem_filter.mp hx).2
    exact kept r h rl x (wt hx)

#print axioms prune_levels
end Erdos657.Geometry.Shells
