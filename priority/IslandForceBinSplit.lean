import IslandForceBinBill

/-!
# Source and target counts for a visible cut

A single match can witness a saving for the entire parent. Hidden
children are omitted from the ordered packing and charged separately.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V U : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I L : ℕ}

variable {M : Finset ι} {A : ι → ι} {q : ι → α}
  {D : α → Finset ι} {F : α → ℝ} {W : ι → ℝ} {bad : α → Prop}

def high (U : Finset ι) (W : ι → ℝ) (x : ι) : Prop :=
  7 * U.card ≤ 8 * (U.filter fun z => W z ≤ W x).card

def lowRank (V : Finset ι) (F : ι → ℝ) (y : ι) : Prop :=
  4 * (V.filter fun w => F w ≤ F y).card ≤ 3 * V.card

def cutValue (U V : Finset ι) (W F : ι → ℝ) (x y : ι) : ℝ :=
  if high U W x ∧ lowRank V F y then 1 else 0

def fee (t s : ℝ) (bad : Prop) : ℝ := toll t s bad + if bad then 1 else 0

theorem disjoint_sum (R : Finset α) (D : α → Finset ι) (P : Finset ι)
    (sub : ∀ j ∈ R, D j ⊆ P)
    (d : ∀ j ∈ R, ∀ k ∈ R, j ≠ k → Disjoint (D j) (D k)) :
    ∑ j ∈ R, ((D j).card : ℝ) ≤ P.card := by
  have pair : Set.PairwiseDisjoint (R : Set α) D := by
    exact fun _ hj _ hk ne => d _ hj _ hk ne
  rw [← Nat.cast_sum,← card_biUnion pair]
  exact Nat.cast_le.mpr (card_le_card (biUnion_subset.mpr sub))

def Matched (M : Finset ι) (A : ι → ι) (q : ι → α) := M.image (q ∘ A)

structure Split (U V M : Finset ι) (A : ι → ι) (q : ι → α)
    (D : α → Finset ι) (F : α → ℝ) (W : ι → ℝ) (bad : α → Prop) : Prop where
  hits : ∀ x ∈ M, A x ∈ V ∧ x ∈ D (q (A x))
  sub : ∀ j ∈ Matched M A q, D j ⊆ U
  drop : ∀ j ∈ Matched M A q, 2 * (cell V q j).card ≤ V.card
  strict : ∀ j ∈ Matched M A q, ∀ k ∈ Matched M A q, j ≠ k → ¬bad j → ¬bad k →
    F j ≤ F k → ∀ x ∈ D j, ∀ z ∈ D k, W x < W z

theorem target_count {R : Finset α} (P : Finset ι) (q : ι → α)
    (T : Finset ι) (sub : ∀ j ∈ R, cell P q j ⊆ T) :
    ∑ j ∈ R, ((cell P q j).card : ℝ) ≤ T.card := by
  refine disjoint_sum _ _ _ sub fun j _ k _ ne => disjoint_left.mpr ?_
  intro x h h'
  exact ne ((mem_cell.mp h).2.symm.trans (mem_cell.mp h').2)

theorem Split.disj (h : Split U V M A q D F W bad)
    (j) (hj : j ∈ Matched M A q) (k) (hk : k ∈ Matched M A q)
    (bj : ¬ bad j) (bk : ¬ bad k) (ne : j ≠ k) : Disjoint (D j) (D k) := by
  refine disjoint_left.mpr fun x hx hz => ?_
  rcases le_total (F j) (F k) with e|e
  · exact (lt_irrefl _ (h.strict j hj k hk ne bj bk e x hx x hz))
  exact lt_irrefl _ (h.strict k hk j hj ne.symm bk bj e x hz x hx)

theorem Split.source_count (h : Split U V M A q D F W bad) :
    ∑ j ∈ (Matched M A q).filter (fun j => ¬bad j), ((D j).card : ℝ) ≤ U.card := by
  refine disjoint_sum _ _ _ (fun j hj => h.sub j (mem_filter.mp hj).1) ?_
  intro j hj k hk ne
  exact h.disj j (mem_filter.mp hj).1 k (mem_filter.mp hk).1
    (mem_filter.mp hj).2 (mem_filter.mp hk).2 ne

theorem Split.find_cut (h : Split U V M A q D F W bad) :
    ∃ (early : α → Prop) (z : ℝ), 0 ≤ z ∧
      (∑ j ∈ (Matched M A q).filter early, ((cell V q j).card : ℝ)) ≤
        V.card - z*V.card/4 ∧
      (∑ j ∈ (Matched M A q).filter (fun j => ¬bad j ∧ ¬early j), ((D j).card : ℝ)) ≤
        z*U.card/8 ∧
      ∀ x ∈ M, cutValue U V W (F ∘ q) x (A x) ≤ z + if bad (q (A x)) then 1 else 0 := by
  by_cases b : ∃ x ∈ M, ¬bad (q (A x)) ∧ high U W x ∧ lowRank V (F ∘ q) (A x)
  · obtain ⟨x,hx,b,u,v⟩ := b
    let early (j : α) := F j ≤ F (q (A x))
    refine ⟨early,1,by norm_num,?_,?_,?_⟩
    · refine (target_count V q (V.filter fun w => (F ∘ q) w ≤ (F ∘ q) (A x)) ?_).trans ?_
      · intro j hj w hw
        obtain ⟨hw,e⟩ := mem_cell.mp hw
        exact mem_filter.mpr ⟨hw,by simpa only [Function.comp_apply,e] using
          (show F j ≤ F (q (A x)) from (mem_filter.mp hj).2)⟩
      unfold lowRank at v
      have a : 4*(((V.filter fun w => (F ∘ q) w ≤ (F ∘ q) (A x)).card:ℝ)) ≤
          3*V.card := by exact_mod_cast v
      linarith
    · let T := U.filter fun w => ¬ W w ≤ W x
      refine (disjoint_sum _ _ T ?_ ?_).trans ?_
      · intro j hj w hw
        obtain ⟨hj,bj,e⟩ := mem_filter.mp hj
        have lt : F (q (A x)) < F j := lt_of_not_ge e
        have ne : q (A x) ≠ j := fun t => lt.ne (congrArg F t)
        exact mem_filter.mpr ⟨h.sub j hj hw,not_le.mpr (h.strict _
          (mem_image_of_mem (q ∘ A) hx) j hj ne b bj lt.le _ (h.hits _ hx).2 w hw)⟩
      · intro j hj k hk ne
        exact h.disj j (mem_filter.mp hj).1 k (mem_filter.mp hk).1
          (mem_filter.mp hj).2.1 (mem_filter.mp hk).2.1 ne
      have eq := card_filter_add_card_filter_not (s := U) (fun w => W w ≤ W x)
      unfold high at u
      have n : 8*T.card ≤ U.card := by unfold T; omega
      have m : 8*(T.card:ℝ) ≤ U.card := by exact_mod_cast n
      linarith
    · intro y _
      unfold cutValue
      split_ifs <;> norm_num
  refine ⟨fun _ => True,0,le_rfl,?_,?_,?_⟩
  · simpa using
      (target_count (R := Matched M A q) V q V
        (fun _ _ => filter_subset _ _))
  · simp
  intro x hx
  unfold cutValue
  split_ifs with a v
  · norm_num
  · exact (b ⟨x,hx,v,a⟩).elim
  all_goals norm_num

#print axioms Split.find_cut
end Erdos657.Geometry.IslandForce.Bin
