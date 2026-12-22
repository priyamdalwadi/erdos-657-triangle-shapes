import GridAnchor
import TubeSupport
import Islands

/-!
# Many well-distributed comparisons can be anchored away from the diagonal

Select long edges before applying Cauchy-Schwarz to the length classes.
Both target orders still belong to the selected edge set. Charge small
motion classes against the full aligned set in both orientations.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Grid
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P : Finset (Plane K)} {C H M : ℕ}
  {X : Plane K → ℂ} {r d : ℝ}

def far (X : Plane K → ℂ) (d : ℝ) (p : Quad K) :=
  d ≤ ‖X p.1.2-X p.1.1‖ ∧ d ≤ ‖X p.2.2-X p.2.1‖

theorem separated_lower (hn : 0 < P.card) (hd : (distances P).card ≤ C*P.card)
    (h : ApproxSquare P X r) (hr : 0 < r) (pos : 0 < d) (ap : Apart P X d M) :
    P.card^3 ≤ 2*(M^2*C)*((aligned P X r).filter (far X d)).card := by
  let E := (P ×ˢ P).filter fun e => d ≤ ‖X e.2 - X e.1‖
  let F := (aligned P X r).filter (far X d)
  have off : E ⊆ P.offDiag := by
    intro e he
    obtain ⟨hp,gap⟩ := mem_filter.mp he
    obtain ⟨a,b⟩ := mem_product.mp hp
    refine mem_offDiag.mpr ⟨a,b,?_⟩
    intro eq
    simp [eq] at gap
    exact pos.not_ge gap
  have size : P.card^2 ≤ M*E.card := by
    calc
      _ = ∑ _x ∈ P, P.card := by simp [sq]
      _ ≤ ∑ x ∈ P, M * (P.filter fun y => d ≤ ‖X y-X x‖).card := sum_le_sum ap
      _ = _ := by rw [← mul_sum]; simp only [E,card_filter,sum_product]
  have revE : ∀ e ∈ E, e.swap ∈ E := by
    intro e he
    obtain ⟨hp,gap⟩ := mem_filter.mp he
    obtain ⟨a,b⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,?_⟩
    rw [Prod.fst_swap,Prod.snd_swap,norm_sub_rev]
    exact gap
  have incl : couples E ⊆ couples P.offDiag :=
    filter_subset_filter _ (product_subset_product off off)
  have good (p : Quad K) (hp : p ∈ couples E) (hc : Close X r p) : p ∈ F := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨incl hp,hc⟩,(mem_filter.mp a).2,(mem_filter.mp b).2⟩
  have sub : couples E ⊆ F ∪ F.image rev := by
    intro p hp
    rcases choose_order h hr (incl hp) with a|a
    · exact mem_union_left _ (good _ hp a)
    exact mem_union_right _ (mem_image.mpr ⟨rev p,good _ (couples_rev revE hp) a,rfl⟩)
  have count : (couples E).card ≤ 2*F.card := by
    rw [two_mul]
    exact ((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add le_rfl card_image_le)
  have low := couples_lower (show E ⊆ P ×ˢ P from filter_subset _ _)
    (fun e he => (mem_offDiag.mp (off he)).2.2)
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = (P.card^2)^2 := by ring
    _ ≤ (M*E.card)^2 := Nat.pow_le_pow_left size _
    _ = M^2*E.card^2 := mul_pow _ _ _
    _ ≤ M^2*((C*P.card)*(2*F.card)) := Nat.mul_le_mul_left _ (low.trans (Nat.mul_le_mul hd count))
    _ = _ := by unfold F; ring

theorem separated_double (C M H : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → Sparse P X r J → ApproxSquare P X r →
    ∀ d : ℝ, 0 < d → Apart P X d M →
    P.card^3 ≤ 16*(M^2*C) * ((double H (aligned P X r)).filter (far X d)).card := by
  let L := M^2*C
  let W := 128*L*H+1
  obtain ⟨j,n,f⟩ := marked_image C W
  obtain ⟨k,m,g⟩ := rev_marked_image C W
  refine ⟨j+k,n+m+2,?_⟩
  intro K P hn hp hd X r hr sp ap d pos apart
  let S := aligned P X r
  have a : W * (low spin H S).card ≤ 4*H*P.card^3 :=
    low_cost (op := @spin) (C := C) (J := j) (N := n) f (by omega) hp hd hr
      (sparse_mono sp (by omega)) H
  have b : W * (low revSpin H S).card ≤ 4*H*P.card^3 :=
    low_cost (op := @revSpin) (C := C) (J := k) (N := m) g (by omega) hp hd hr
      (sparse_mono sp (by omega)) H
  have many : P.card^3 ≤ 8*L*(S.filter (far X d)).card :=
    (separated_lower (by omega) hd ap hr pos apart).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right L (by decide : 2 ≤ 8)))
  have split : (S.filter (far X d)).card ≤ ((double H S).filter (far X d)).card +
      ((low spin H S).card + (low revSpin H S).card) := by
    have inc : S.filter (far X d) ⊆ (double H S).filter (far X d) ∪
        (low spin H S ∪ low revSpin H S) := by
      intro p hp
      obtain ⟨e,f⟩ := mem_filter.mp hp
      by_cases b : p ∈ low spin H S ∪ low revSpin H S
      · exact mem_union_right _ b
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,b⟩,f⟩)
    exact ((card_le_card inc).trans (card_union_le _ _)).trans
      (Nat.add_le_add le_rfl (card_union_le _ _))
  change P.card^3 ≤ 16*L*((double H S).filter (far X d)).card
  apply Nat.le_of_mul_le_mul_left _ (show 0 < W by unfold W; omega)
  have le : 128*L*H ≤ W := by unfold W; omega
  linarith only [Nat.mul_le_mul_left (16*L) a,Nat.mul_le_mul_left (16*L) b,
    Nat.mul_le_mul_left (2*W) many,Nat.mul_le_mul_left (16*L*W) split,
    Nat.mul_le_mul_right (P.card^3) le]

variable {α : Type} {q : Plane K → α}

theorem far_regular_size (hp : Proper P) (hk : 0 < H) (cells : (P.image q).card ≤ H)
    (h : P.card^3 ≤ 16*C*((double (H^2) (aligned P X r)).filter (far X d)).card) :
    P.card^3 ≤ 32*C*((regular P X r q C H).filter (far X d)).card := by
  let S := (double (H^2) (aligned P X r)).filter (far X d)
  have sub : S ⊆ aligned P X r := (filter_subset _ _).trans sdiff_subset
  let A := S.filter fun p => ¬ Good P id q (128*C) H (spin p)
  let B := S.filter fun p => ¬ Good P mirror q (128*C) H (revSpin p)
  have a : 128*C*A.card ≤ 2*P.card^3 :=
    exceptional_cost direct_action hp hk cells sub (fun p hp => (double_spec (mem_filter.mp hp).1).2.1)
  have b : 128*C*B.card ≤ 2*P.card^3 :=
    exceptional_cost reverse_action hp hk cells sub (fun p hp => (double_spec (mem_filter.mp hp).1).2.2)
  let T := (regular P X r q C H).filter (far X d)
  have incl : S ⊆ T ∪ (A ∪ B) := by
    intro p hp
    by_cases x : Good P id q (128*C) H (spin p)
    · by_cases y : Good P mirror q (128*C) H (revSpin p)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,x,y⟩,(mem_filter.mp hp).2⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,y⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,x⟩))
  have e := ((card_le_card incl).trans (card_union_le _ _)).trans
    (Nat.add_le_add le_rfl (card_union_le A B))
  change P.card^3 ≤ 16*C*S.card at h
  change P.card^3 ≤ 32*C*T.card
  linarith only [Nat.mul_le_mul_left (128*C) e,a,b,h]

/-- Both edges have the prescribed separation. The same comparison has
large direct and reversing domains, each regular for the chosen partition. -/
theorem anchored_regular (C M H : ℕ) (hk : 0 < H) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → Sparse P X r J → ApproxSquare P X r →
    ∀ d : ℝ, 0 < d → Apart P X d M →
    ∀ (α : Type) (q : Plane K → α), (P.image q).card ≤ H →
    P.card^3 ≤ 32*(M^2*C)*((regular P X r q (M^2*C) H).filter (far X d)).card := by
  obtain ⟨J,n,main⟩ := separated_double C M (H^2)
  refine ⟨J,n,?_⟩
  intro K P hn hp hd X r hr sp ap d pos apart α q cells
  exact far_regular_size hp hk cells (main K P hn hp hd X r hr sp ap d pos apart)

#check anchored_regular
#print axioms anchored_regular
#print axioms separated_lower
#print axioms separated_double
#print axioms far_regular_size

end Erdos657.Geometry.Tube
