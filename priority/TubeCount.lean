import TubePairs

/-!
# Simultaneous high multiplicities for diffuse approximate squares
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C N J W : ℕ}
  {S : Finset (Quad K)} {X : Plane K → ℂ} {r : ℝ}


variable {op : ∀ {K : Subfield ℝ}, Quad K → Turn K} {H : ℕ}

def low (op : Quad K → Turn K) (H : ℕ) (S : Finset (Quad K)) :=
  S.filter fun p => (S.filter fun q => op q = op p).card ≤ H

def double (H : ℕ) (S : Finset (Quad K)) :=
  S \ (low spin H S ∪ low revSpin H S)

theorem double_spec {p : Quad K} (hp : p ∈ double H S) :
    p ∈ S ∧ H < (S.filter fun q => spin q = spin p).card ∧
    H < (S.filter fun q => revSpin q = revSpin p).card := by
  obtain ⟨hp,ne⟩ := mem_sdiff.mp hp
  exact ⟨hp, lt_of_not_ge fun he => ne (mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)),
    lt_of_not_ge fun he => ne (mem_union_right _ (mem_filter.mpr ⟨hp,he⟩))⟩

theorem low_card (op : Quad K → Turn K) (H : ℕ) (S : Finset (Quad K)) :
    (low op H S).card ≤ H * (S.image op).card := by
  have maps : Set.MapsTo op (low op H S : Set (Quad K)) (S.image op) :=
    fun p hp => mem_image_of_mem _ (mem_filter.mp hp).1
  rw [card_eq_sum_card_fiberwise maps,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun g _ => ?_
  let T := (low op H S).filter fun p => op p = g
  rcases T.eq_empty_or_nonempty with e|⟨p,hp⟩
  · exact (show T.card ≤ H by rw [e,card_empty]; exact Nat.zero_le _)
  obtain ⟨hp,e⟩ := mem_filter.mp hp
  rw [← e]
  exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (mem_filter.mp hp).2

theorem sparse_mono (h : Sparse P X r J) {i : ℕ} (hi : i ≤ J) : Sparse P X r i :=
  fun x hx => (Nat.mul_le_mul_right _ hi).trans (h _ hx)

theorem low_cost (inc : Counts (@op) C W J N) (hn : N ≤ P.card)
    (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (hr : 0 < r) (sp : Sparse P X r J) (H : ℕ) :
    W * (low op H (aligned P X r)).card ≤ 4*H*P.card^3 := by
  have sub : P.offDiag ⊆ P ×ˢ P := fun _ he =>
    mem_product.mpr ⟨(mem_offDiag.mp he).1,(mem_offDiag.mp he).2.1⟩
  have m : Matches (aligned P X r) (P ×ˢ P) := by
    intro p he
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1
    obtain ⟨x,y,n⟩ := mem_offDiag.mp a
    obtain ⟨z,w,_⟩ := mem_offDiag.mp b
    exact ⟨n,mem_product.mpr ⟨x,w⟩,mem_product.mpr ⟨y,z⟩⟩
  have count := close_image inc hn hp hd hr sp ((filter_subset _ _).trans (couples_sub sub))
    m (fun _ he => (mem_filter.mp he).2)
  exact (Nat.mul_le_mul_left W (low_card _ _ _)).trans (by
    rw [mul_left_comm W H,show 4*H*P.card^3 = H*(4*P.card^3) by ring]
    exact Nat.mul_le_mul_left _ count)

theorem double_lower (C H : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → Sparse P X r J → ApproxSquare P X r →
    P.card^3 ≤ 16*C * (double H (aligned P X r)).card := by
  let W := 128*C*H+1
  obtain ⟨j,n,f⟩ := marked_image C W
  obtain ⟨k,m,g⟩ := rev_marked_image C W
  refine ⟨j+k,n+m+2,?_⟩
  intro K P hn hp hd X r hr sp ap
  let S := aligned P X r
  have a : W * (low spin H S).card ≤ 4*H*P.card^3 :=
    low_cost (op := @spin) (C := C) (J := j) (N := n) f (by omega) hp hd hr
      (sparse_mono sp (by omega)) H
  have b : W * (low revSpin H S).card ≤ 4*H*P.card^3 :=
    low_cost (op := @revSpin) (C := C) (J := k) (N := m) g (by omega) hp hd hr
      (sparse_mono sp (by omega)) H
  have many : P.card^3 ≤ 8*C*S.card := aligned_lower (by omega) hd ap hr
  have split : S.card ≤ (double H S).card + ((low spin H S).card + (low revSpin H S).card) :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add le_rfl (card_union_le _ _))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < W by unfold W; omega)
  have le : 128*C*H ≤ W := by unfold W; omega
  linarith only [Nat.mul_le_mul_left (16*C) a,Nat.mul_le_mul_left (16*C) b,
    Nat.mul_le_mul_left (2*W) many,Nat.mul_le_mul_left (16*C*W) split,
    Nat.mul_le_mul_right (P.card^3) le]

#print axioms double_lower

end Erdos657.Geometry.Tube
