import IslandForceBinLayer

/-!
# A fixed fraction of pairs pays for a split

The source rank may have ties of arbitrary size. The target rank needs
only the condition that each child occupies at most half its parent.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V U : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I L : ℕ}

variable {T : Finset ι} {A : ι → ι} {i : ℕ} {q : ℕ → ι → α}
  {F : ℕ → α → ℝ} {bad : ℕ → α → Prop} {v : ℕ → α → ι → ℝ}
  {B : ℕ → α → ι → ℤ} {D : ℕ → α → γ → ℤ} {g : γ}
  {x y w z : ι}

theorem high_count (U : Finset ι) (W : ι → ℝ) :
    U.card ≤ 8 * (U.filter (high U W)).card := by
  let T := U.filter fun x => ¬high U W x
  have e : (U.filter (high U W)).card + T.card = U.card :=
    card_filter_add_card_filter_not (s := U) (high U W)
  rcases T.eq_empty_or_nonempty with emp|ne
  · rw [emp,card_empty] at e
    omega
  obtain ⟨x,hx,a⟩ := exists_max_image T W ne
  have l : T ⊆ U.filter fun z => W z ≤ W x := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,a z hz⟩
  have b := (mem_filter.mp hx).2
  unfold high at b
  have t := card_le_card l
  omega

theorem low_count (V : Finset ι) (W : ι → ℝ)
    (ties : ∀ y ∈ V, 2 * (V.filter fun w => W w = W y).card ≤ V.card) :
    V.card ≤ 4 * (V.filter (lowRank V W)).card := by
  let T := V.filter fun x => ¬lowRank V W x
  have e : (V.filter (lowRank V W)).card + T.card = V.card :=
    card_filter_add_card_filter_not (s := V) (lowRank V W)
  rcases T.eq_empty_or_nonempty with emp|ne
  · rw [emp,card_empty] at e
    omega
  obtain ⟨x,hx,a⟩ := exists_min_image T W ne
  have l : (V.filter fun z => W z ≤ W x) ⊆
      V.filter (lowRank V W) ∪ (V.filter fun z => W z = W x) := by
    intro z hz
    obtain ⟨hz,le⟩ := mem_filter.mp hz
    by_cases f : lowRank V W z
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,f⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,le.antisymm
      (a z (mem_filter.mpr ⟨hz,f⟩))⟩)
  have b := (mem_filter.mp hx).2
  unfold lowRank at b
  have t := (card_le_card l).trans (card_union_le _ _)
  have h := ties _ (mem_filter.mp hx).1
  omega

theorem high_sum (U : Finset ι) (q : ι → β) (W : ι → ℝ) :
    (U.card:ℝ)/8 ≤ ∑ x ∈ U, if high (cell U q (q x)) W x then (1:ℝ) else 0 := by
  have eq (P : Finset ι) : ∑ _x ∈ P, (1/8:ℝ) = P.card/(8:ℝ) := by
    rw [sum_const,nsmul_eq_mul]; ring
  rw [← eq]
  apply sum_partition U q
  intro x _
  rw [eq]
  have a : (∑ z ∈ cell U q (q x), if high (cell U q (q z)) W z then (1:ℝ) else 0) =
      ∑ z ∈ cell U q (q x), if high (cell U q (q x)) W z then (1:ℝ) else 0 := by
    exact sum_congr rfl fun z hz => by rw [(mem_cell.mp hz).2]
  rw [a,← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_le_iff₀ (by norm_num),mul_comm]
  exact_mod_cast high_count (cell U q (q x)) W

theorem Cuts.low_sum (p : Cuts V q F L) (hi : i < L) :
    (V.card:ℝ)/4 ≤ ∑ y ∈ V,
      if lowRank (cell V (q i) (q i y)) (F i ∘ q (i+1)) y then (1:ℝ) else 0 := by
  let W := F i ∘ q (i+1)
  have eq (P : Finset ι) : ∑ _x ∈ P, (1/4:ℝ) = P.card/(4:ℝ) := by
    rw [sum_const,nsmul_eq_mul]; ring
  rw [← eq]
  apply sum_partition V (q i)
  intro y hy
  rw [eq]
  have a : (∑ z ∈ cell V (q i) (q i y), if lowRank (cell V (q i) (q i z)) W z then (1:ℝ) else 0) =
      ∑ z ∈ cell V (q i) (q i y), if lowRank (cell V (q i) (q i y)) W z then (1:ℝ) else 0 := by
    exact sum_congr rfl fun z hz => by rw [(mem_cell.mp hz).2]
  rw [a,← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_le_iff₀ (by norm_num),mul_comm]
  have tie (w) (hw : w ∈ cell V (q i) (q i y)) :
      2*((cell V (q i) (q i y)).filter fun z => W z = W w).card ≤
      (cell V (q i) (q i y)).card := by
    obtain ⟨hw,e⟩ := mem_cell.mp hw
    rw [← e]
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (p.drop i hi w hw)
    intro z hz
    obtain ⟨hz,f⟩ := mem_filter.mp hz
    obtain ⟨hz,g⟩ := mem_cell.mp hz
    exact mem_cell.mpr ⟨hz,p.plan.sep _ hi _ hz _ hw g f⟩
  exact_mod_cast low_count (cell V (q i) (q i y)) W tie

theorem Cuts.gain_sum (p : Cuts V q F L) (hi : i < L) :
    (U.card:ℝ)*V.card/32 ≤ ∑ y ∈ V, ∑ x ∈ U, gain U V q F B v i x y := by
  have lo := p.low_sum hi
  have e := mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (U.card:ℝ)/8)
  rw [mul_sum] at e
  refine le_trans (le_of_eq (by ring : (U.card:ℝ)*V.card/32 = U.card/8 * (V.card/4))) (e.trans ?_)
  apply sum_le_sum
  intro y _
  unfold gain cutValue
  by_cases h : lowRank (cell V (q i) (q i y)) (F i ∘ q (i+1)) y
  · simp only [h,ite_true,and_true,mul_one]
    exact high_sum _ _ _
  simp only [h,ite_false,and_false,mul_zero,sum_const_zero,le_refl]

#print axioms Cuts.gain_sum
end Erdos657.Geometry.IslandForce.Bin
