import ShellCenter

/-! # A center that detects all heavy subdisks -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


def ball (X Y : Plane K → ℂ) (U : Finset (Plane K)) (x : Plane K) (a : ℝ) :=
  U.filter fun y => gap X Y y x ≤ a

theorem ball_subset : ball X Y U x a ⊆ U := filter_subset _ _

theorem ball_mono (le : a ≤ b) : ball X Y U x a ⊆ ball X Y U x b := by
  intro y hy
  obtain ⟨h,g⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨h,g.trans le⟩

theorem covered_ball (ne : U.Nonempty) (x : Plane K) (X Y : Plane K → ℂ) :
    ∃ y ∈ U, (ball X Y U x (gap X Y y x)).card = U.card := by
  obtain ⟨y,hy,h⟩ := exists_max_image U (fun y => gap X Y y x) ne
  exact ⟨y,hy,congrArg card (Subset.antisymm ball_subset
    (fun z hz => mem_filter.mpr ⟨hz,h z hz⟩))⟩

def Central (X Y : Plane K → ℂ) (U : Finset (Plane K)) (o : Plane K) : Prop :=
  ∀ x ∈ U, ∀ r : ℝ, 2*r < gap X Y x o →
    5 * (ball X Y U x r).card ≤ 4*U.card

theorem heavy_center (X Y : Plane K → ℂ) (ne : U.Nonempty) :
    ∃ o ∈ U, Central X Y U o := by
  let R (p : Plane K × Plane K) := gap X Y p.2 p.1
  let B := (U ×ˢ U).filter fun p => 4*U.card < 5*(ball X Y U p.1 (R p)).card
  have sz := card_pos.mpr ne
  have nb : B.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy,eq⟩ := covered_ball (card_pos.mp sz) x X Y
    refine ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩⟩
    change 4*U.card < 5*(ball X Y U x (gap X Y y x)).card
    omega
  obtain ⟨⟨o,v⟩,ho,least⟩ := exists_min_image B R nb
  obtain ⟨h,hb⟩ := mem_filter.mp ho
  refine ⟨o,(mem_product.mp h).1,?_⟩
  intro x hx r hr
  by_contra! big
  have some' : (ball X Y U x r).Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz,f⟩ := exists_max_image _ (fun y => gap X Y y x) some'
  have le : R (o,v) ≤ r := by
    refine (least (x,z) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,ball_subset hz⟩,?_⟩)).trans
      (mem_filter.mp hz).2
    exact big.trans_le (Nat.mul_le_mul_left _ (card_le_card (fun y hy =>
      mem_filter.mpr ⟨ball_subset hy,f y hy⟩)))
  have dis : Disjoint (ball X Y U x r) (ball X Y U o (R (o,v))) := by
    refine disjoint_left.mpr fun y hy ho => ?_
    have h₁ : gap X Y y x ≤ r := (mem_filter.mp hy).2
    have h₂ : gap X Y y o ≤ R (o,v) := (mem_filter.mp ho).2
    rw [gap_comm X Y y x] at h₁
    linarith only [h₁,h₂,le,hr,gap_triangle X Y x y o]
  have sum := card_le_card (union_subset
    (show ball X Y U x r ⊆ U from ball_subset)
    (show ball X Y U o (R (o,v)) ⊆ U from ball_subset))
  rw [card_union_of_disjoint dis] at sum
  change 4*U.card < 5*(ball X Y U o (R (o,v))).card at hb
  omega

#print axioms heavy_center
end Erdos657.Geometry.Shells
