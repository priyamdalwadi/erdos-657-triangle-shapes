import VFlowGeom

/-!
# A quartic can occur on at most thirty-two edges of a matching
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical


private def tags (a b : ℝ) := (low a b, high a b, decide (a ≤ b))

private theorem tags_equal {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (e : tags a b = tags c d) : a = c := by
  simp only [tags,Prod.mk.injEq,decide_eq_decide] at e
  obtain ⟨l,h,p⟩ := e
  have same : a+b = c+d := by
    unfold low at l
    unfold high at h
    linarith
  have q := matching_roots (c := c) (d := d) ha hb (by rw [l]; exact low_root hc hd)
    (by rw [h]; exact high_root hc hd)
  rcases q with q | q
  · exact q
  by_cases t : a ≤ b
  · linarith [p.mp t]
  have u := mt p.mpr t
  linarith

theorem quartic_cap {ι : Type} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i)
    (inj : Set.InjOn a s) (H : ℝ[X]) (hn : H ≠ 0) (hd : H.natDegree ≤ 4)
    (h : ∀ i ∈ s, ∃ c d : ℝ, quart (a i) (b i) c d = H) : s.card ≤ 32 := by
  let R := H.roots.toFinset
  have size : R.card ≤ 4 := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd)
  let S := R ×ˢ (R ×ˢ (univ : Finset Bool))
  have sub (i) (hi : i ∈ s) : tags (a i) (b i) ∈ S := by
    obtain ⟨c,d,e⟩ := h i hi
    have root (r : ℝ) (hr : (quad (a i) (b i)).IsRoot r) : r ∈ R := by
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hn).mpr
      rw [← e,IsRoot.def,quart,eval_mul,hr,zero_mul]
    exact mem_product.mpr ⟨root _ (low_root (ha i hi) (hb i hi)),mem_product.mpr
      ⟨root _ (high_root (ha i hi) (hb i hi)),mem_univ _⟩⟩
  have bound : s.card ≤ S.card := by
    apply card_le_card_of_injOn (fun i => tags (a i) (b i)) (fun i hi => sub i hi)
    intro i hi j hj eq
    exact inj hi hj (tags_equal (ha _ hi) (hb _ hi) (ha _ hj) (hb _ hj) eq)
  refine bound.trans ?_
  simp only [S,card_product,card_univ,Fintype.card_bool]
  exact Nat.mul_le_mul size (Nat.mul_le_mul_right _ size)

theorem different_quartic {ι : Type} (s : Finset ι) (a b c d : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i)
    (inj : Set.InjOn a s) (big : 32 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, quart (a i) (b i) (c i) (d i) ≠ quart (a j) (b j) (c j) (d j) := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < s.card)
  by_contra! same
  apply (not_le_of_gt big)
  exact quartic_cap s a b ha hb inj (quart (a x) (b x) (c x) (d x))
    (mul_ne_zero (quad_ne_zero _ _) (quad_ne_zero _ _))
    (natDegree_mul_le.trans (by simp)) (fun i hi => ⟨_,_,same _ hi x hx⟩)

#print axioms different_quartic
end Erdos657.Velocity.Flux
