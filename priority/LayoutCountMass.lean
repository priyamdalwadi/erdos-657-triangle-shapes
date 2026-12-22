import LayoutCountTag
import ShellNested

/-!
# Disk populations in the original and surviving sets
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Lower Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {K : Subfield ℝ} {P U V W W₁ W₂ : Finset (Plane K)} {X Y : Plane K → ℂ}
  {D L M k i J : ℕ} {N H : ℕ → ℕ} {B : ℕ → ℝ}
  {r s : ℕ → Plane K → Plane K × ℝ} {x y : Plane K}
  {Z : Plane K → ℂ} {E : Plane K → ℝ} {R : ℕ → Plane K → ℝ} {ε η : ℝ}

namespace NestedCuts

variable (c : NestedCuts X Y P U W B H N M D k r)
include c

theorem disk_drop (hk : 2 ≤ k) (big : ∀ i < M, 3 ≤ B i)
    (hi : i+1 < M) (hx : x ∈ W) :
    k*(cell W (r (i+1)) (r (i+1) x)).card ≤ (cell W (r i) (r i x)).card := by
  have a : cell W (r (i+1)) (r (i+1) x) ⊆
      cell P (pathLabel W r (i+1+1)) (pathLabel W r (i+1+1) x) := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_cell.mp hy
    exact mem_cell.mpr ⟨c.ambient (c.sub hy),(c.path_iff_disk hk big hi hx hy).mpr e⟩
  have b : cell W (pathLabel W r (i+1)) (pathLabel W r (i+1) x) ⊆ cell W (r i) (r i x) := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_cell.mp hy
    exact mem_cell.mpr ⟨hy,((path_child hx).mp e).2.2⟩
  exact (Nat.mul_le_mul_left k (card_le_card a)).trans
    ((c.drop (i+1) hi x hx).trans (card_le_card b))

theorem disk_mass (hi : i < M) (hx : x ∈ W) :
    H i * (cell W (r i) (r i x)).card ≤ 3*W.card := by
  have a : cell W (r i) (r i x) ⊆ inside X Y U (r i x) := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_cell.mp hy
    rw [← e]
    exact mem_filter.mpr ⟨c.sub hy,(mem_filter.mp (c.member i hi y hy)).2⟩
  refine (Nat.mul_le_mul_left _ (card_le_card a)).trans
    ((c.valid i hi x hx).2.2.trans ?_)
  have h := c.retained
  omega

end NestedCuts

theorem tagged_mass (cu : NestedCuts X Y P U W₁ B H N M D k r)
    (cv : NestedCuts X Y P V W₂ B H N M D k s) (dis : Disjoint W₁ W₂)
    (hi : i < M) (hx : x ∈ W₁ ∪ W₂) :
    H i * (cell (W₁ ∪ W₂) (diskTag W₁ r s i) (diskTag W₁ r s i x)).card ≤
      3*(W₁ ∪ W₂).card := by
  rcases mem_union.mp hx with a|b
  · rw [diskTag_cell_left a]
    exact (cu.disk_mass hi a).trans (Nat.mul_le_mul_left _ (card_le_card subset_union_left))
  rw [diskTag_cell_right dis b]
  exact (cv.disk_mass hi b).trans (Nat.mul_le_mul_left _ (card_le_card subset_union_right))

#print axioms NestedCuts.disk_drop
#print axioms tagged_mass
end Erdos657.Geometry.Shells
