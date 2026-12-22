import IslandForceCode

/-!
# Combining several descriptions without losing the mass of a cut

A single short description yields many same-code comparisons. A family
with bounded overlap on distinct edges yields positive mass independent
of the description size. The terms from comparing an edge with itself
are counted separately.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {E L : Finset (Plane K × Plane K)}
  {C R H D I : ℕ} {S : Finset (Quad K)} {p : Quad K}
  {α β ι : Type}

variable [DecidableEq α] {f : Plane K × Plane K → α}

def cross (E : Finset (Plane K × Plane K)) :=
  (couples E).image rev

theorem rich_mono {S T : Finset (Quad K)} (sub : S ⊆ T) :
    richPart S H ⊆ richPart T H := by
  intro p hp
  obtain ⟨h,high⟩ := richPart_spec hp
  exact mem_sdiff.mpr ⟨sub h,fun l => high.not_ge
    ((card_le_card (filter_subset_filter _ sub)).trans (mem_filter.mp l).2)⟩

theorem cross_card (sub : E ⊆ P ×ˢ P) :
    ((cross E).filter fun p => p.1 = p.2.swap).card ≤ P.card^2 := by
  rw [sq,← card_product]
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
    exact sub (mem_product.mp (mem_filter.mp hx).1).1
  intro p hp v hv eq
  have h := (mem_filter.mp hp).2.symm.trans (eq.trans (mem_filter.mp hv).2)
  exact Prod.ext eq (by simpa using congrArg Prod.swap h)

theorem pairsOf_cross {A B : Finset (Plane K × Plane K)}
    (code : ValidCode E A B f) : pairsOf E f ⊆ cross E := by
  apply image_mono
  intro p hp
  obtain ⟨mem,same⟩ := mem_filter.mp hp
  obtain ⟨h,h'⟩ := mem_product.mp mem
  exact mem_filter.mpr ⟨mem,(code _ h _ h' same).1⟩

theorem pairsOf_equal (h : p ∈ pairsOf E f) : f p.1 = f p.2.swap := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hp).2

variable {J : Finset ι} {F : ι → Plane K × Plane K → α} {M : ℕ}

theorem overlap_count (sub : E ⊆ P ×ˢ P)
    (inc : ∀ i ∈ J, pairsOf E (F i) ⊆ cross E)
    (limited : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (J.filter fun i => F i e = F i e').card ≤ M)
    (H : ℕ) :
    (∑ i ∈ J, (richPart (pairsOf E (F i)) H).card) ≤
      M*(richPart (cross E) H).card + J.card*P.card^2 := by
  let G := richPart (cross E) H
  let L (p : Quad K) := J.filter fun i => F i p.1 = F i p.2.swap
  have bound (p : Quad K) (hp : p ∈ G) :
      (L p).card ≤ M + if p.1 = p.2.swap then J.card else 0 := by
    split_ifs with eq
    · exact (card_le_card (filter_subset _ _)).trans (Nat.le_add_left _ _)
    rw [add_zero]
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (richPart_spec hp).1
    obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp ha).1
    exact limited _ u _ v eq
  have hi : (∑ p ∈ G, (L p).card) ≤ M*G.card + J.card*P.card^2 := by
    refine (sum_le_sum bound).trans ?_
    rw [sum_add_distrib,sum_const,← sum_filter,sum_const,smul_eq_mul,smul_eq_mul,
      mul_comm G.card,mul_comm _ J.card]
    have h : G ⊆ cross E := sdiff_subset
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _
      ((card_le_card (filter_subset_filter _ h)).trans (cross_card sub)))
  refine le_trans ?_ hi
  simp only [L,card_filter]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [← card_filter]
  exact card_le_card fun p hp => mem_filter.mpr
    ⟨rich_mono (inc i hi) hp,pairsOf_equal (richPart_spec hp).1⟩

theorem combine (sub : E ⊆ P ×ˢ P) (size : 4*(I^2*D) ≤ P.card)
    (pop : J.Nonempty) (cnt : D*M ≤ J.card)
    (inc : ∀ i ∈ J, pairsOf E (F i) ⊆ cross E)
    (limited : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (J.filter fun i => F i e = F i e').card ≤ M)
    (each : ∀ i ∈ J, P.card^3 ≤ 2*(I^2*D)*(richPart (pairsOf E (F i)) H).card) :
    P.card^3 ≤ 4*I^2*(richPart (cross E) H).card := by
  have mass := sum_le_sum each
  rw [sum_const,smul_eq_mul,← mul_sum] at mass
  have cost := mass.trans (Nat.mul_le_mul_left _ (overlap_count sub inc limited H))
  let u := (richPart (cross E) H).card
  have c1 := Nat.mul_le_mul_right (4*I^2*u) cnt
  have c2 := Nat.mul_le_mul_right (J.card*P.card^2) size
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr pop)
  change J.card * P.card^3 ≤ 2*(I^2*D)*(M*u+J.card*P.card^2) at cost
  change J.card*P.card^3 ≤ J.card*(4*I^2*u)
  linarith only [cost,c1,c2]

set_option maxHeartbeats 1200000 in
theorem family_forces (C R : ℕ) (hr : 0 < R) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ E ⊆ P ×ˢ P, (∀ e ∈ E, e.1 ≠ e.2) →
    ∀ I D H M T : ℕ, 0 < T → T ≤ R → P.card^2 ≤ I*E.card →
    4*(I^2*D) ≤ P.card → 162698884*H*(I^2*D) ≤ R*T^2 →
    ∀ (α ι : Type) [DecidableEq α] (J : Finset ι), J.Nonempty → D*M ≤ J.card →
    ∀ F : ι → Plane K × Plane K → α,
    (∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (J.filter fun i => F i e = F i e').card ≤ M) →
    (∀ i ∈ J, (E.image (F i)).card ≤ D*P.card ∧
      ∃ A ⊆ P ×ˢ P, ∃ B ⊆ P ×ˢ P, R^2*A.card ≤ P.card^2 ∧ T^2*B.card ≤ P.card^2 ∧
      ValidCode E A B (F i)) →
    P.card^3 ≤ 4*I^2*(richPart (cross E) H).card := by
  obtain ⟨n,force⟩ := code_forces C R hr
  refine ⟨n,?_⟩
  intro K P hn hp hd E sub ne I D H M T ht le many size limit α ι inst J pop cnt F limited codes
  refine combine sub size pop cnt ?_ limited ?_
  · intro i hi
    obtain ⟨_,_,_,_,_,_,_,h⟩ := codes i hi
    exact pairsOf_cross h
  intro i hi
  obtain ⟨small,A,ha,B,hb,ca,cb,h⟩ := codes i hi
  exact force K P hn hp hd A ha B hb T ht le ca cb E sub ne α (F i) h I D H many small limit

#print axioms family_forces
end Erdos657.Geometry.IslandForce
