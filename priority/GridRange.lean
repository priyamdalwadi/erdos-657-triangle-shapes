import GridSupport

/-!
# Bands defined by local horizontal population

Measure the extent of a motion by the number of sites in balls
centered at its sources and extending to another source. Very small
extents are rare by properness, even in a nonuniform population.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {x y : Plane K} {m M : ℕ} {L : ℝ} {D : Finset (Plane K)}

def popBall (P : Finset (Plane K)) (X : Plane K → ℂ) (x : Plane K) (r : ℝ) :=
  P.filter fun z => ‖X z - X x‖ ≤ r

def rank (P : Finset (Plane K)) (X : Plane K → ℂ) (x y : Plane K) :=
  (popBall P X x ‖X y-X x‖).card

def reach (P : Finset (Plane K)) (X : Plane K → ℂ) (D : Finset (Plane K)) :=
  (D ×ˢ D).sup fun e => rank P X e.1 e.2

theorem rank_cap (P : Finset (Plane K)) (X : Plane K → ℂ) (x : Plane K) (m : ℕ) :
    (P.filter fun y => rank P X x y ≤ m).card ≤ m := by
  let A := P.filter fun y => rank P X x y ≤ m
  rcases A.eq_empty_or_nonempty with e|ha
  · change A.card ≤ m
    simp [e]
  obtain ⟨z,hz,hmax⟩ := exists_max_image A (fun y => ‖X y-X x‖) ha
  refine le_trans ?_ (mem_filter.mp hz).2
  exact card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,hmax y hy⟩

theorem small_rank (hp : Proper P) (X : Plane K → ℂ) (m : ℕ) :
    ((cycles P P).filter fun p => rank P X p.1.1 p.1.2 ≤ m).card ≤ m * P.card^2 := by
  let T := (P ×ˢ P).filter fun e => rank P X e.1 e.2 ≤ m
  have bound : T.card ≤ P.card * m := by
    have maps : Set.MapsTo Prod.fst (T : Set (PairSite K)) P :=
      fun _ h => (mem_product.mp (mem_filter.mp h).1).1
    rw [card_eq_sum_card_fiberwise maps,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun x _ => le_trans ?_ (rank_cap P X x m)
    apply card_le_card_of_injOn Prod.snd
    · intro e he
      obtain ⟨h,e'⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp h).1).2,
        by rw [← e']; exact (mem_filter.mp h).2⟩
    intro e he f hf h
    exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h
  refine le_trans ?_ ((cycles_source hp T).trans
    ((Nat.mul_le_mul_right _ bound).trans_eq (by ring)))
  apply card_le_card
  intro p h
  obtain ⟨h,r⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨h,mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp h).1).1,r⟩⟩

set_option maxHeartbeats 600000 in
theorem reach_bound (hx : x ∈ D) (hy : y ∈ D)
    (diam : ∀ u ∈ D, ∀ v ∈ D, ‖X v-X u‖ ≤ L * ‖X y-X x‖)
    (small : (popBall P X x (2*L*‖X y-X x‖)).card ≤ M) :
    rank P X x y ≤ reach P X D ∧ reach P X D ≤ M := by
  have hxy : (x,y) ∈ D ×ˢ D := mem_product.mpr ⟨hx,hy⟩
  unfold reach
  refine ⟨Finset.le_sup (f := fun e : PairSite K => rank P X e.1 e.2)
    hxy, Finset.sup_le ?_⟩
  intro e he
  obtain ⟨hu,hv⟩ := mem_product.mp he
  unfold rank
  refine (card_le_card ?_).trans small
  intro z hz
  obtain ⟨hz,l⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,(norm_sub_le_norm_sub_add_norm_sub (X z) (X e.1) (X x)).trans
    ((add_le_add (l.trans (diam _ hu _ hv)) (diam _ hx _ hu)).trans_eq (by ring))⟩

end Erdos657.Geometry.Grid
