import GridSeparated

/-! # Retaining matches whose target has at least the source radius -/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Grid
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P : Finset (Plane K)} {C H M : ℕ}
  {X : Plane K → ℂ} {r d : ℝ}



theorem oriented_lower (hn : 0 < P.card) (hd : (distances P).card ≤ C*P.card)
    (h : ApproxSquare P X r) (hr : 0 < r) (pos : 0 < d) (ap : Apart P X d M)
    (R : Plane K → ℝ) :
    P.card^3 ≤ 4*(M^2*C)*((aligned P X r).filter
      (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)).card := by
  let F := (aligned P X r).filter (far X d)
  let S := (aligned P X r).filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)
  let inv (p : Quad K) := (p.2.swap,p.1.swap)
  have incl : F ⊆ S ∪ S.image inv := by
    intro p hp
    obtain ⟨e,a,b⟩ := mem_filter.mp hp
    rcases le_total (R p.1.1) (R p.2.2) with l|l
    · exact mem_union_left _ (mem_filter.mpr ⟨e,⟨a,b⟩,l⟩)
    refine mem_union_right _ (mem_image.mpr ⟨inv p,?_,rfl⟩)
    obtain ⟨c,close⟩ := mem_filter.mp e
    obtain ⟨c,eq⟩ := mem_filter.mp c
    obtain ⟨u,v⟩ := mem_product.mp c
    have sw (w : PairSite K) : len w.swap = len w := by
      simp only [len,Prod.fst_swap,Prod.snd_swap,Heron.sq,Prod.fst_sub,Prod.snd_sub]
      ring
    have rev (w : PairSite K) (hw : w ∈ P.offDiag) : w.swap ∈ P.offDiag := by
      obtain ⟨i,j,k⟩ := mem_offDiag.mp hw
      exact mem_offDiag.mpr ⟨j,i,k.symm⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨rev _ v,rev _ u⟩,(sw _).trans (eq.symm.trans (sw _).symm)⟩,?_⟩,⟨?_,?_⟩,l⟩
    · change ‖(X p.1.1-X p.2.2)-(X p.1.2-X p.2.1)‖ ≤ r
      rw [show (X p.1.1-X p.2.2)-(X p.1.2-X p.2.1) =
        -((X p.2.2-X p.1.1)-(X p.2.1-X p.1.2)) by ring,norm_neg]
      exact close
    · rw [norm_sub_rev]; exact b
    · rw [norm_sub_rev]; exact a
  have cnt : F.card ≤ S.card + S.card :=
    ((card_le_card incl).trans (card_union_le _ _)).trans (Nat.add_le_add_left card_image_le _)
  exact (separated_lower hn hd h hr pos ap).trans ((Nat.mul_le_mul_left _ cnt).trans_eq (by ring))

theorem directed_double (C M H : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → Sparse P X r J → ApproxSquare P X r →
    ∀ d : ℝ, 0 < d → Apart P X d M → ∀ R : Plane K → ℝ,
    P.card^3 ≤ 16*(M^2*C) * ((double H (aligned P X r)).filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)).card := by
  let L := M^2*C
  let W := 128*L*H+1
  obtain ⟨j,n,f⟩ := marked_image C W
  obtain ⟨k,m,g⟩ := rev_marked_image C W
  refine ⟨j+k,n+m+2,?_⟩
  intro K P hn hp hd X r hr sp ap d pos apart R
  let S := aligned P X r
  have a : W * (low spin H S).card ≤ 4*H*P.card^3 :=
    low_cost (op := @spin) (C := C) (J := j) (N := n) f (by omega) hp hd hr
      (sparse_mono sp (by omega)) H
  have b : W * (low revSpin H S).card ≤ 4*H*P.card^3 :=
    low_cost (op := @revSpin) (C := C) (J := k) (N := m) g (by omega) hp hd hr
      (sparse_mono sp (by omega)) H
  have many : P.card^3 ≤ 8*L*(S.filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)).card :=
    (oriented_lower (by omega) hd ap hr pos apart R).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right L (by decide : 4 ≤ 8)))
  have split : (S.filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)).card ≤ ((double H S).filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)).card +
      ((low spin H S).card + (low revSpin H S).card) := by
    have inc : S.filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2) ⊆ (double H S).filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2) ∪
        (low spin H S ∪ low revSpin H S) := by
      intro p hp
      obtain ⟨e,f⟩ := mem_filter.mp hp
      by_cases b : p ∈ low spin H S ∪ low revSpin H S
      · exact mem_union_right _ b
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,b⟩,f⟩)
    exact ((card_le_card inc).trans (card_union_le _ _)).trans
      (Nat.add_le_add le_rfl (card_union_le _ _))
  change P.card^3 ≤ 16*L*((double H S).filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)).card
  apply Nat.le_of_mul_le_mul_left _ (show 0 < W by unfold W; omega)
  have le : 128*L*H ≤ W := by unfold W; omega
  linarith only [Nat.mul_le_mul_left (16*L) a,Nat.mul_le_mul_left (16*L) b,
    Nat.mul_le_mul_left (2*W) many,Nat.mul_le_mul_left (16*L*W) split,
    Nat.mul_le_mul_right (P.card^3) le]

variable {α : Type} {q : Plane K → α}

theorem directed_regular_size {R : Plane K → ℝ} (hp : Proper P) (hk : 0 < H) (cells : (P.image q).card ≤ H)
    (h : P.card^3 ≤ 16*C*((double (H^2) (aligned P X r)).filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)).card) :
    P.card^3 ≤ 32*C*((regular P X r q C H).filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)).card := by
  let S := (double (H^2) (aligned P X r)).filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)
  have sub : S ⊆ aligned P X r := (filter_subset _ _).trans sdiff_subset
  let A := S.filter fun p => ¬ Good P id q (128*C) H (spin p)
  let B := S.filter fun p => ¬ Good P mirror q (128*C) H (revSpin p)
  have a : 128*C*A.card ≤ 2*P.card^3 :=
    exceptional_cost direct_action hp hk cells sub (fun p hp => (double_spec (mem_filter.mp hp).1).2.1)
  have b : 128*C*B.card ≤ 2*P.card^3 :=
    exceptional_cost reverse_action hp hk cells sub (fun p hp => (double_spec (mem_filter.mp hp).1).2.2)
  let T := (regular P X r q C H).filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)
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

theorem eligible_regular (C M H : ℕ) (hk : 0 < H) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → Sparse P X r J → ApproxSquare P X r →
    ∀ d : ℝ, 0 < d → Apart P X d M →
    ∀ (R : Plane K → ℝ) (q : Plane K → Plane K), (P.image q).card ≤ H →
    P.card^3 ≤ 32*(M^2*C)*((regular P X r q (M^2*C) H).filter (fun p => far X d p ∧ R p.1.1 ≤ R p.2.2)).card := by
  obtain ⟨J,n,main⟩ := directed_double C M (H^2)
  refine ⟨J,n,?_⟩
  intro K P hn hp hd X r hr sp ap d pos apart R q cells
  refine directed_regular_size hp hk ?_ (main K P hn hp hd X r hr sp ap d pos apart R)
  convert cells using 2
  congr 1; exact Subsingleton.elim _ _


#print axioms eligible_regular
end Erdos657.Geometry.Tube
