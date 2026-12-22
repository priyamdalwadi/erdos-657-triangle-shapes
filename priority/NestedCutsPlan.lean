import NestedCuts
import IslandForceBinPath

/-!
# Geometry and ordered tests on the surviving addresses
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Lower Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {K : Subfield ℝ} {P V W : Finset (Plane K)} {X Y : Plane K → ℂ}
  {D L k i : ℕ} {N H : ℕ → ℕ} {B : ℕ → ℝ}
  {r : ℕ → Plane K → Plane K × ℝ}
  {x y : Plane K} {ε : ℝ}

theorem NestedCuts.small (c : NestedCuts X Y P V W B H N L D k r)
    (hi : i < L) (hx : x ∈ W) :
    k*(cell P (pathLabel W r (i+1)) (pathLabel W r (i+1) x)).card ≤
      (cell P (pathLabel W r i) (pathLabel W r i x)).card := by
  refine (c.drop i hi x hx).trans (card_le_card ?_)
  exact filter_subset_filter _ (c.sub.trans c.ambient)

theorem NestedCuts.close (c : NestedCuts X Y P V W B H N L D k r)
    (hi : i < L) (hx : x ∈ W) : gap X Y x (r i x).1 ≤ (r i x).2 :=
  (mem_filter.mp (c.member i hi x hx)).2

theorem NestedCuts.diameter (c : NestedCuts X Y P V W B H N L D k r)
    (hi : i < L) (hx : x ∈ W) (hy : y ∈ W)
    (eq : pathLabel W r (i+1) y = pathLabel W r (i+1) x) :
    gap X Y y x ≤ 2*(r i x).2 := by
  have e := ((path_child hx).mp eq).2.2
  have l := c.close hi hy
  rw [e] at l
  have m := c.close hi hx
  rw [gap_comm] at m
  exact (gap_triangle X Y _ _ _).trans ((add_le_add l m).trans_eq (two_mul _).symm)

theorem NestedCuts.sibling (c : NestedCuts X Y P V W B H N L D k r)
    (hi : i < L) (hx : x ∈ W) (hy : y ∈ W)
    (same : pathLabel W r i y = pathLabel W r i x)
    (diff : pathLabel W r (i+1) y ≠ pathLabel W r (i+1) x) :
    B i*(r i x).2 < gap X Y y (r i x).1 ∧
    (B i-1)*(r i x).2 < gap X Y y x := by
  have ne : r i y ≠ r i x := fun e => diff ((path_child hx).mpr ⟨hy,same,e⟩)
  have le := c.away i hi x hx y hy ne
  exact ⟨le,by linarith only [le,c.close hi hx,gap_triangle X Y y x (r i x).1]⟩

def readout (W : Finset (Plane K)) (r : ℕ → Plane K → Plane K × ℝ)
    (F : ℕ → Plane K × ℝ → ℝ) (i : ℕ) (x : Plane K) :=
  if x ∈ W then Real.exp (F i (r i x)) else 0

theorem NestedCuts.plan (c : NestedCuts X Y P V W B H N L D k r)
    (F : ℕ → Plane K × ℝ → ℝ)
    (distinguish : ∀ i < L, ∀ x ∈ W, ∀ y ∈ W,
      pathLabel W r i x = pathLabel W r i y → F i (r i x) = F i (r i y) → r i x = r i y) :
    IslandForce.Bin.Plan P W (pathLabel W r) (readout W r F) L := by
  refine ⟨c.sub.trans c.ambient,fun _ _ _ _ => (path_zero _ _ _).trans
    (path_zero _ _ _).symm,?_,?_⟩
  · intro i hi
    refine ⟨path_refines P W r (Nat.le_succ _),?_⟩
    intro x _ y _ e
    by_cases hy : y ∈ W
    · obtain ⟨hx,_,t⟩ := (path_child hy).mp e
      simp only [readout,hx,hy,ite_true,t]
    have hx : x ∉ W := fun h => hy ((path_child h).mp e.symm).1
    simp only [readout,hx,hy,ite_false]
  intro i hi x hx y hy e t
  simp only [readout,hx,hy,ite_true] at t
  exact (path_child hy).mpr ⟨hx,e,distinguish i hi x hx y hy e (Real.exp_injective t)⟩

theorem readout_lt {F : ℕ → Plane K × ℝ → ℝ} (hx : x ∈ W) (hy : y ∈ W) :
    readout W r F i x < readout W r F i y ↔ F i (r i x) < F i (r i y) := by
  simp only [readout,hx,hy,ite_true,Real.exp_lt_exp]

theorem NestedCuts.ties (c : NestedCuts X Y P V W B H N L D k r)
    {F : ℕ → Plane K × ℝ → ℝ}
    (p : IslandForce.Bin.Plan P W (pathLabel W r) (readout W r F) L)
    (hk : 2 ≤ ε*(k:ℝ)) (i : ℕ) (hi : i < L) (x : Plane K) (hx : x ∈ W) :
    ((tie P (pathLabel W r i) (readout W r F i) x).card:ℝ) ≤
      ε/2 * (cell P (pathLabel W r i) (pathLabel W r i x)).card := by
  have sub : tie P (pathLabel W r i) (readout W r F i) x ⊆
      cell P (pathLabel W r (i+1)) (pathLabel W r (i+1) x) := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    obtain ⟨yp,l⟩ := mem_cell.mp hy
    have yw : y ∈ W := by
      by_contra no
      simp only [readout,no,hx,ite_true,ite_false] at e
      exact (Real.exp_pos _).ne e
    exact mem_cell.mpr ⟨yp,p.sep i hi y yw x hx l e⟩
  have h := (Nat.mul_le_mul_left k (card_le_card sub)).trans (c.small hi hx)
  have cast : (k:ℝ) * ((tie P (pathLabel W r i) (readout W r F i) x).card:ℝ) ≤
      (cell P (pathLabel W r i) (pathLabel W r i x)).card := by exact_mod_cast h
  have pos : 0 < (k:ℝ) := by
    by_contra! le
    rw [le_antisymm le (Nat.cast_nonneg _),mul_zero] at hk
    norm_num at hk
  apply le_of_mul_le_mul_left _ pos
  refine cast.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hk
    (Nat.cast_nonneg (α := ℝ) (cell P (pathLabel W r i) (pathLabel W r i x)).card)]

#print axioms NestedCuts.ties
end Erdos657.Geometry.Shells
