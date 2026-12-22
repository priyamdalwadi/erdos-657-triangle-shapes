import BandMotion

/-! # A point whose height is typical on a whole band -/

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


def band (P : Finset (Plane K)) (Z : Plane K → ℂ) (F t : ℝ) :=
  P.filter fun y => ‖Z y‖ ≤ F*t ∧ t ≤ F*‖Z y‖

theorem find_band (hn : 0 < P.card)
    (sp : Sparse P X r (2*D)) (many : P.card^2 ≤ D * (tracePairs P X Z B r).card) :
    ∃ x ∈ P, P.card ≤ 2*D * (band P Z (factor B r) ‖Z x‖).card := by
  let E := tracePairs P X Z B r
  let F (x : Plane K) := E.filter fun p => p.1 = x
  obtain ⟨x,hx,best⟩ := exists_max_image P (fun x => (F x).card) (card_pos.mp hn)
  have maps : Set.MapsTo Prod.fst (E : Set (PairSite K)) (P : Set (Plane K)) :=
    fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  have size : E.card ≤ P.card*(F x).card := by
    rw [card_eq_sum_card_fiberwise maps]
    exact (sum_le_sum best).trans_eq (by simp)
  have pick : P.card ≤ D*(F x).card := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [← sq,mul_left_comm]
    exact many.trans (Nat.mul_le_mul_left D size)
  let U := popBall P X x (4*r)
  let V := band P Z (factor B r) ‖Z x‖
  have incl : (F x).card ≤ U.card + V.card := by
    refine le_trans ?_ (card_union_le _ _)
    apply card_le_card_of_injOn Prod.snd
    · intro p h
      obtain ⟨h,e⟩ := mem_filter.mp h
      obtain ⟨h,rel⟩ := mem_filter.mp h
      rw [e] at rel
      have hy := (mem_product.mp h).2
      exact mem_union.mpr (rel.imp (fun l => mem_filter.mpr ⟨hy,l⟩) (fun l => mem_filter.mpr ⟨hy,l⟩))
    intro p hp q hq eq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have low : 2*D*U.card ≤ P.card := sp _ hx
  refine ⟨x,hx,?_⟩
  change P.card ≤ 2*D*V.card
  linarith only [low,pick,Nat.mul_le_mul_left D incl]

#print axioms find_band
end Erdos657.Geometry.Bands
