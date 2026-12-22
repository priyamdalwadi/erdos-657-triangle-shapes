import NestedCutsPlan

/-!
# The original disk labels refine one another on the survivors
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Lower Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {K : Subfield ℝ} {P V W : Finset (Plane K)} {X Y : Plane K → ℂ}
  {D L k i j : ℕ} {N H : ℕ → ℕ} {B : ℕ → ℝ}
  {r : ℕ → Plane K → Plane K × ℝ}
  {x y : Plane K} {ε : ℝ}


namespace NestedCuts
variable (c : NestedCuts X Y P V W B H N L D k r)
include c

theorem sibling_witness (hk : 2 ≤ k) (hi : i < L) (hx : x ∈ W) :
    ∃ y ∈ W, pathLabel W r i y = pathLabel W r i x ∧ r i y ≠ r i x := by
  by_contra! h
  have s : cell W (pathLabel W r i) (pathLabel W r i x) ⊆
      cell P (pathLabel W r (i+1)) (pathLabel W r (i+1) x) := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_cell.mp hy
    exact mem_cell.mpr ⟨c.ambient (c.sub hy),(path_child hx).mpr ⟨hy,e,h y hy e⟩⟩
  have le := ((Nat.mul_le_mul_right _ hk).trans
    (Nat.mul_le_mul_left k (card_le_card s))).trans (c.drop i hi x hx)
  have pos : 0 < (cell W (pathLabel W r i) (pathLabel W r i x)).card := cell_pos hx
  omega

theorem disk_gap (hi : i < L) (hx : x ∈ W) (hy : y ∈ W) (ne : r i y ≠ r i x) :
    (B i-1)*(r i x).2 < gap X Y y x := by
  linarith only [c.away i hi x hx y hy ne,c.close hi hx,gap_triangle X Y y x (r i x).1]

theorem common_disk (hi : i < L) (hx : x ∈ W) (hy : y ∈ W) (e : r i y = r i x) :
    gap X Y y x ≤ 2*(r i x).2 := by
  have f := c.close hi hy
  rw [e] at f
  have g := c.close hi hx
  rw [gap_comm] at g
  exact (gap_triangle X Y _ _ _).trans ((add_le_add f g).trans_eq (two_mul _).symm)

/-- Every later occupied disk has a sibling. Both are represented
inside every earlier disk along that path. -/
theorem radius_decay (hk : 2 ≤ k) (ij : i < j) (hj : j < L) (hx : x ∈ W) :
    (B j-1)*(r j x).2 < 2*(r i x).2 := by
  obtain ⟨y,hy,e,ne⟩ := c.sibling_witness hk hj hx
  have same := (path_eq hy hx).mp e i ij
  exact (c.disk_gap hj hx hy ne).trans_le (c.common_disk (ij.trans hj) hx hy same)

theorem disk_refines (hk : 2 ≤ k) (big : ∀ i < L, 3 ≤ B i)
    (ij : i < j) (hj : j < L) : Refines W (r i) (r j) := by
  intro y hy x hx e
  by_contra ne
  have hi := ij.trans hj
  have a := c.common_disk hj hx hy e
  have f := c.radius_decay hk ij hj hx
  have g := c.disk_gap hi hx hy ne
  have lb (z : ℕ) (hz : z < L) :
      2*(r z x).2 ≤ (B z-1)*(r z x).2 :=
    mul_le_mul_of_nonneg_right (by linarith only [big z hz]) (c.valid z hz x hx).2.1.le
  exact (f.trans_le (lb i hi)).not_ge (g.le.trans (a.trans (lb j hj)))

theorem path_iff_disk (hk : 2 ≤ k) (big : ∀ i < L, 3 ≤ B i)
    (hi : i < L) (hx : x ∈ W) (hy : y ∈ W) :
    pathLabel W r (i+1) y = pathLabel W r (i+1) x ↔ r i y = r i x := by
  refine ⟨fun e => ((path_child hx).mp e).2.2,fun e => (path_eq hy hx).mpr ?_⟩
  intro j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with eq|lt
  · rwa [eq]
  exact c.disk_refines hk big lt hi _ hy _ hx e

theorem path_count (hk : 2 ≤ k) (big : ∀ i < L, 3 ≤ B i)
    (hi : i < L) : (W.image (pathLabel W r (i+1))).card ≤ N i := by
  rcases W.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  let f (a : Plane K × ℝ) := if h : ∃ y ∈ W, r i y = a then
    pathLabel W r (i+1) h.choose else pathLabel W r (i+1) x
  have sub : W.image (pathLabel W r (i+1)) ⊆ (W.image (r i)).image f := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    have h : ∃ z ∈ W, r i z = r i y := ⟨y,hy,rfl⟩
    refine mem_image.mpr ⟨r i y,mem_image_of_mem _ hy,?_⟩
    simp only [f,dite_eq_left h]
    exact (c.path_iff_disk hk big hi hy h.choose_spec.1).mpr h.choose_spec.2
  exact (card_le_card sub).trans (card_image_le.trans (c.count i hi))

#print axioms path_count
end NestedCuts
end Erdos657.Geometry.Shells
