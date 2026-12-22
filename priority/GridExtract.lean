import GridPeak

/-!
# A finite weighted graph test using both orientations

A bad pair can have low unweighted frequency, or be in a band of
reversing motions depending on the current partition. The bands are
disjoint, so their cost is bounded on one common refinement.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {G F : Finset (Turn K)}
  {α β J : Type} {I : Finset J} {k : ℝ}

theorem graph_step (hp : Proper P) (q : Plane K → α)
    (unit : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1) (hk : 0 < k)
    (big : ∀ g ∈ G, k+1 ≤ ((sites P id g).card : ℝ))
    (A : Plane K → Plane K → Prop) (B : Finset (Turn K)) (E : Finset (Quad K))
    (ex : E ⊆ cycles P P)
    {ε : ℝ} (he : 0 ≤ ε) (rare : (E.card : ℝ) * (P.image q).card ≤ ε^2 * (P.card : ℝ)^3)
    (cover : ∀ p ∈ comparisons P spin G, q p.1.1 = q p.1.2 →
      A p.1.1 p.1.2 ∨ revSpin p ∈ B ∨ p ∈ E) :
    ∃ o : α → Plane K, (∀ a ∈ P.image q, o a ∈ cell P q a) ∧
      (∑ g ∈ G, ((sites P id g).card : ℝ)^2) ≤
        (P.card : ℝ)^2 * (patch P q A o).card + charge P q (comparisons P revSpin B) +
          (ε + (P.image q).card / k) * (P.card : ℝ)^3 := by
  let T := comparisons P spin G
  let V := comparisons P revSpin B
  let S := T \ (V ∪ E)
  have incl : S ⊆ cycles P P := sdiff_subset.trans (filter_subset _ _)
  have witness (p : Quad K) (h : p ∈ S) (e : q p.1.1 = q p.1.2) : A p.1.1 p.1.2 := by
    obtain ⟨ht,hn⟩ := mem_sdiff.mp h
    rcases cover _ ht e with a|b|c
    · exact a
    · obtain ⟨u,v,_⟩ := mem_filter.mp ht
      exact (hn (mem_union_left _ (mem_filter.mpr ⟨u,v,b⟩))).elim
    · exact (hn (mem_union_right _ c)).elim
  obtain ⟨o,ho,c⟩ := charge_peak hp incl q A witness
  refine ⟨o,ho,?_⟩
  have lower := comparison_lower direct_action hp unit hk big q
  have split : charge P q T ≤ charge P q S + (charge P q V + charge P q E) := by
    let w (p : Quad K) := weight P q p.1.1 p.1.2
    have nn (p) : 0 ≤ w p := weight_nonneg _ _ _ _
    have h : T ⊆ S ∪ (V ∪ E) := by
      intro p hp
      by_cases g : p ∈ V ∪ E
      · exact mem_union_right _ g
      exact mem_union_left _ (mem_sdiff.mpr ⟨hp,g⟩)
    have u (X Y : Finset (Quad K)) :
        (∑ p ∈ X ∪ Y, w p) ≤ (∑ p ∈ X, w p) + ∑ p ∈ Y, w p := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun p _ => nn p)
    exact (sum_le_sum_of_subset_of_nonneg h (fun p _ _ => nn p)).trans
      ((u _ _).trans (add_le_add le_rfl (u _ _)))
  change _ ≤ charge P q T + _ at lower
  change _ ≤ _ + charge P q V + _
  linarith only [lower,split,c,charge_small hp ex q he rare]

theorem graph_capture (hp : Proper P) (hn : 0 < P.card)
    (unit : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1) (hk : 0 < k)
    (big : ∀ g ∈ G, k+1 ≤ ((sites P id g).card : ℝ))
    (unit' : ∀ g ∈ F, ‖(g.1 : ℂ)‖ = 1)
    (big' : ∀ g ∈ F, k+1 ≤ ((sites P mirror g).card : ℝ))
    (hi : I.Nonempty) {B : J → Finset (Turn K)}
    (sub : ∀ i ∈ I, B i ⊆ F) (sep : Set.PairwiseDisjoint (I : Set J) B)
    {q : J → Plane K → α} {r : Plane K → β}
    (refine_all : ∀ i ∈ I, Refines P (q i) r)
    (A : Plane K → Plane K → Prop) (E : J → Finset (Quad K))
    (ex : ∀ i ∈ I, E i ⊆ cycles P P)
    {ε : ℝ} (he : 0 ≤ ε)
    (rare : ∀ i ∈ I, ((E i).card : ℝ) * (P.image (q i)).card ≤ ε^2 * (P.card : ℝ)^3)
    (cover : ∀ i ∈ I, ∀ p ∈ comparisons P spin G, q i p.1.1 = q i p.1.2 →
      A p.1.1 p.1.2 ∨ revSpin p ∈ B i ∨ p ∈ E i)
    (many : 4 * ε * (P.card : ℝ)^3 ≤ ∑ g ∈ G, ((sites P id g).card : ℝ)^2)
    (fine : ∀ i ∈ I, (P.image (q i)).card / k ≤ ε)
    (bands : 1 + (P.image r).card / k ≤ (I.card : ℝ) * ε) :
    ∃ i ∈ I, ∃ o : α → Plane K, (∀ a ∈ P.image (q i), o a ∈ cell P (q i) a) ∧
      ε * P.card ≤ ((patch P (q i) A o).card : ℝ) := by
  obtain ⟨i,hi',bill⟩ := comparison_band reverse_action hp unit' hk big' hi sub sep refine_all
  obtain ⟨o,ho,cap⟩ := graph_step hp (q i) unit hk big A (B i) (E i)
    (ex i hi') he (rare i hi') (cover i hi')
  refine ⟨i,hi',o,ho,?_⟩
  have nn : 0 ≤ (P.card : ℝ)^3 := by positivity
  have bound : charge P (q i) (comparisons P revSpin (B i)) ≤ ε * (P.card : ℝ)^3 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hi) : 0 < (I.card : ℝ))
    rw [← mul_assoc]
    exact bill.trans (mul_le_mul_of_nonneg_right bands nn)
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hn : 0 < (P.card : ℝ)) 2)
  linarith only [many,cap,bound,mul_le_mul_of_nonneg_right (fine i hi') nn]

#print axioms graph_capture

end Erdos657.Geometry.Grid
