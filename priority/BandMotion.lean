import BandMark
import TensorRegular

/-!
# Charging a repeated color to a pair of sites

A motion with at least twelve matches has many off-diagonal pairs
in its largest class. Each of these pairs leaves a trace either on
one of the two edges or on the first match.
-/

noncomputable section
namespace Erdos657.Geometry.Bands
open Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}


def tracePairs (P : Finset (Plane K)) (X Z : Plane K → ℂ) (B r : ℝ) :=
  (P ×ˢ P).filter fun e => relation X Z B r e.1 e.2

def charged (P : Finset (Plane K)) (E : Finset (PairSite K)) :=
  (cycles P P).filter fun p => (p.1 ∈ E ∨ p.2.swap ∈ E) ∨ leftPair p ∈ E

theorem charged_bound (hp : Proper P) (E : Finset (PairSite K)) :
    (charged P E).card ≤ 3*E.card*P.card := by
  have u := cycles_left hp id E
  have eq : Prod.map (id : Plane K → Plane K) (id : Plane K → Plane K) = id := rfl
  rw [eq,image_id] at u
  have incl : charged P E ⊆ ((cycles P P).filter fun p => p.1 ∈ E ∨ p.2.swap ∈ E) ∪
      ((cycles P P).filter fun p => leftPair p ∈ E) := by
    intro p hp
    obtain ⟨hp,v⟩ := mem_filter.mp hp
    exact mem_union.mpr (v.imp (fun l => mem_filter.mpr ⟨hp,l⟩) (fun l => mem_filter.mpr ⟨hp,l⟩))
  exact (card_le_card incl).trans (((card_union_le _ _).trans
    (Nat.add_le_add (cycles_edges hp E) u)).trans_eq (by ring))

set_option maxHeartbeats 600000 in
theorem one_motion (hb : 0 < B) (hr : 0 < r) (box : ∀ x ∈ P, ‖X x‖ ≤ B)
    (unit : ‖(g.1 : ℂ)‖ = 1) (large : 12 ≤ (sites P id g).card)
    (law : HeightLaw (sites P id g) X Z (target P id g) b c u)
    (hc : 1/2 ≤ ‖c‖) (hd : ‖c‖ ≤ 2) :
    (sites P id g).card^2 ≤
      72*((charged P (tracePairs P X Z B r)).filter fun p => spin p = g).card := by
  let a := target P id g
  let D := sites P id g
  obtain ⟨T,sub,sz,mono⟩ := largest_mark D (mark X Z a b u r)
  have incl := sub.trans (sites_sub P id g)
  have count : T.offDiag.card ≤
      ((charged P (tracePairs P X Z B r)).filter fun p => spin p = g).card := by
    apply card_le_card_of_injOn (frame P id g)
    · intro e he
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp he
      obtain ⟨mem,eq⟩ := frame_comp direct_action unit
        (mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem,?_⟩,eq⟩
      have tx : a e.1 ∈ P := (target_spec (sub hx)).1
      have ty : a e.2 ∈ P := (target_spec (sub hy)).1
      rcases same_mark hb hr (box _ (incl hx)) (box _ (incl hy)) hc hd
        (law _ (sub hx)) (law _ (sub hy)) (mono _ hx _ hy) with m|m|m
      · exact Or.inl (Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨incl hx,incl hy⟩,m⟩))
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨tx,ty⟩,m⟩))
      exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨incl hx,tx⟩,m⟩)
    exact fun _ _ _ _ eq => congrArg Prod.fst eq
  have c : 2 ≤ T.card := by change 12 ≤ D.card at large; omega
  have l : T.card^2 ≤ 2*T.offDiag.card := by
    rw [sq,offDiag_card]
    have t := Nat.mul_le_mul_right T.card c
    omega
  refine (Nat.pow_le_pow_left sz 2).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (l.trans (Nat.mul_le_mul_left 2 count))).trans_eq (by ring)

#print axioms charged_bound
#print axioms one_motion
end Erdos657.Geometry.Bands
