import NestedCutsMass
import ShellBoth

/-!
# A hierarchy from independently obtained disk partitions

The disk at level i records the transition from address i to address
i+1. All earlier choices remain in the address. In particular the disk
families themselves do not have to refine one another.
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Lower Erdos657.Geometry.Grid
open scoped Classical

variable {K : Subfield ℝ} {P V W : Finset (Plane K)} {X Y : Plane K → ℂ}
  {D L k i : ℕ} {N H : ℕ → ℕ} {B : ℕ → ℝ} {S : ℕ → Finset (Plane K)}
  {A : ℕ → Finset (Plane K × ℝ)} {r : ℕ → Plane K → Plane K × ℝ}
  {x y : Plane K}

structure NestedCuts (X Y : Plane K → ℂ) (P V W : Finset (Plane K))
    (B : ℕ → ℝ) (H N : ℕ → ℕ) (L D k : ℕ)
    (r : ℕ → Plane K → Plane K × ℝ) : Prop where
  ambient : V ⊆ P
  sub : W ⊆ V
  retained : 49*V.card ≤ 100*W.card
  half : 5*L+5 ≤ D → V.card ≤ 2*W.card
  count : ∀ i < L, (W.image (r i)).card ≤ N i
  valid : ∀ i < L, ∀ x ∈ W, piece X Y V (H i) (r i x)
  member : ∀ i < L, ∀ x ∈ W, x ∈ inside X Y W (r i x)
  away : ∀ i < L, ∀ x ∈ W, ∀ y ∈ W, r i y ≠ r i x →
    B i * (r i x).2 < gap X Y y (r i x).1
  parent : ∀ i < L, ∀ x ∈ W, V.card ≤
    100*(L+1)*paths N i*(cell W (pathLabel W r i) (pathLabel W r i x)).card
  drop : ∀ i < L, ∀ x ∈ W,
    k*(cell P (pathLabel W r (i+1)) (pathLabel W r (i+1) x)).card ≤
      (cell W (pathLabel W r i) (pathLabel W r i x)).card

theorem retained_cell (hx : x ∈ W) :
    cell W (pathLabel W r i) (pathLabel W r i x) = cell W (stamp r i) (stamp r i x) := by
  ext y
  simp only [mem_cell]
  exact and_congr_right fun hy => (path_eq hy hx).trans stamp_eq.symm

theorem selected_child (hx : x ∈ W) :
    cell P (pathLabel W r (i+1)) (pathLabel W r (i+1) x) ⊆ cell W (r i) (r i x) := by
  intro y hy
  obtain ⟨hy,_,e⟩ := (path_child hx).mp (mem_cell.mp hy).2
  exact mem_cell.mpr ⟨hy,e⟩

set_option maxHeartbeats 700000 in
theorem nested_cuts (amb : V ⊆ P) (budget : 4*L+4 ≤ D)
    (scale : ∀ i < L, 100*k*(L+1)*paths N i ≤ H i)
    (family : ∀ i < L, Clusters X Y V (S i) (B i) (H i) D (N i) (A i)) :
    ∃ W r, NestedCuts X Y P V W B H N L D k r := by
  obtain ⟨Z,zv,zs,loss⟩ := common_core (V := V) (D := D) (L := L) S
    (fun i hi => by convert (family i hi).loss using 5)
  have ex (i : ℕ) (hi : i < L) (x : Plane K) (hx : x ∈ Z) :
      ∃ p ∈ A i, x ∈ inside X Y (S i) p := (family i hi).cover x (zs i hi hx)
  choose! r labels hit using ex
  obtain ⟨W,wz,cost,floor⟩ := prefix_core labels
    (fun i hi => (family i hi).count) V.card
  have mass := retained_mass zv wz budget loss cost
  have wv := wz.trans zv
  have insideW (i : ℕ) (hi : i < L) (x : Plane K) (hx : x ∈ W) :
      x ∈ inside X Y W (r i x) := mem_filter.mpr ⟨hx,(mem_filter.mp (hit i hi x (wz hx))).2⟩
  refine ⟨W,r,amb,wv,mass.1,mass.2,?_,
    fun i hi x hx => (family i hi).valid _ (labels i hi x (wz hx)),insideW,?_,?_,?_⟩
  · intro i hi
    exact (card_le_card (image_subset_iff.mpr
      (fun x hx => labels i hi x (wz hx)))).trans (family i hi).count
  · intro i hi x hx y hy ne
    have h := family i hi
    apply h.away y (zs i hi (wz hy)) _ (labels i hi x (wz hx))
    exact disjoint_left.mp (h.separate (labels i hi y (wz hy)) (labels i hi x (wz hx)) ne)
      (hit i hi y (wz hy))
  · intro i hi x hx
    rw [retained_cell hx]
    exact floor i hi x hx
  intro i hi x hx
  rw [retained_cell hx]
  apply small_child (paths_pos N i) (floor i hi x hx) (scale i hi)
  have sub : cell W (r i) (r i x) ⊆ inside X Y V (r i x) := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_cell.mp hy
    rw [← e]
    exact mem_filter.mpr ⟨wv hy,(mem_filter.mp (insideW i hi y hy)).2⟩
  exact (Nat.mul_le_mul_left _ (card_le_card ((selected_child hx).trans sub))).trans
    ((family i hi).valid _ (labels i hi x (wz hx))).2.2

theorem nested_splits (amb : V ⊆ P) (budget : 4*L+4 ≤ D)
    (scale : ∀ i < L, 100*k*(L+1)*paths N i ≤ H i)
    (family : ∀ i < L, Split X Y V (B i) (H i) D (N i)) :
    ∃ W r, NestedCuts X Y P V W B H N L D k r := by
  unfold Split at family
  choose! S A h using family
  exact nested_cuts amb budget scale h

#print axioms nested_splits
end Erdos657.Geometry.Shells
