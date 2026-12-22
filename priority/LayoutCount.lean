import LayoutCountMass
import GeoTreeData

/-!
# Joining two nested families into an ordered layout

A disk at level L is a terminal parent. Actual terminal positions can
still distinguish its children at level L+1. Their multiplicity is
bounded by the population of the original disk on the appropriate side.
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Lower Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {K : Subfield ℝ} {P U V W W₁ W₂ : Finset (Plane K)} {X Y : Plane K → ℂ}
  {D L M k i J : ℕ} {N H : ℕ → ℕ} {B : ℕ → ℝ}
  {r s : ℕ → Plane K → Plane K × ℝ} {x y : Plane K}
  {Z : Plane K → ℂ} {E : Plane K → ℝ} {R : ℕ → Plane K → ℝ} {ε η : ℝ}

private theorem occupancy_bound {T C p n h : ℕ} (ht : T ≤ 2*n)
    (hc : h*C ≤ 3*p) (pos : 0 < h) (cap : 6*(n:ℝ) ≤ η*h) :
    T*(C:ℝ) ≤ η*p := by
  have ht' : (T:ℝ) ≤ 2*n := by exact_mod_cast ht
  have hc' : (h:ℝ)*C ≤ 3*p := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pos : (0:ℝ) < h)
  calc
    _ = (T:ℝ)*(h*C) := by ring
    _ ≤ (2*(n:ℝ))*(3*p) := mul_le_mul ht' hc' (by positivity) (by positivity)
    _ = (6*(n:ℝ))*p := by ring
    _ ≤ η*h*p := mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg p)
    _ = _ := by ring

private theorem split_bound {u v : ℕ} (hk : 2 ≤ k) (sm : 2 ≤ ε*k) (e : k*u ≤ v) :
    (u:ℝ) ≤ ε/2*v := by
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ep := nonneg_of_mul_nonneg_left ((show (0:ℝ) ≤ 2 by norm_num).trans sm) kp
  have e' : (k:ℝ)*u ≤ v := by exact_mod_cast e
  linarith only [mul_le_mul_of_nonneg_right sm (Nat.cast_nonneg u),
    mul_le_mul_of_nonneg_left e' ep]

theorem layout_counts (cu : NestedCuts X Y P U W₁ B H N M D k r)
    (cv : NestedCuts X Y P V W₂ B H N M D k s)
    (dis : Disjoint U V) (len : L+1 < M) (hk : 2 ≤ k) (big : ∀ i < M, 3 ≤ B i)
    (cnt : 2*N (L+1) ≤ J) (sm : 2 ≤ ε*k)
    (pos : 0 < H (L+1)) (cap : 6*(N L : ℝ) ≤ η*H (L+1))
    (disks : ∀ i ≤ L, ∀ x ∈ W₁ ∪ W₂, disk (W₁ ∪ W₂) Z (R i x) x =
      cell (W₁ ∪ W₂) (diskTag W₁ r s i) (diskTag W₁ r s i x))
    (term : ∀ x ∈ W₁ ∪ W₂, ∀ y ∈ W₁ ∪ W₂, Z y = Z x ↔
      diskTag W₁ r s (L+1) y = diskTag W₁ r s (L+1) x) :
    ((W₁ ∪ W₂).image Z).card ≤ J ∧
    (∀ i < L, ∀ x ∈ W₂, ((disk (W₁ ∪ W₂) Z (R (i+1) x) x).card:ℝ) ≤
      ε/2 * (disk (W₁ ∪ W₂) Z (R i x) x).card) ∧
    ∀ z ∈ W₁ ∪ W₂, ((W₁ ∪ W₂).image (terminalDisk (W₁ ∪ W₂) Z R L)).card *
      ((cell (W₁ ∪ W₂) Z (Z z)).card:ℝ) ≤ η * (W₁ ∪ W₂).card := by
  have sep : Disjoint W₁ W₂ := dis.mono cu.sub cv.sub
  have count (i) (hi : i < M) : ((W₁ ∪ W₂).image (diskTag W₁ r s i)).card ≤ 2*N i :=
    diskTag_count sep (cu.count i hi) (cv.count i hi)
  refine ⟨?_,?_,?_⟩
  · exact (label_count_le _ (diskTag W₁ r s (L+1)) Z (fun x hx y hy =>
      (term x hx y hy).mpr)).trans ((count _ len).trans cnt)
  · intro i hi x hx
    have hx' := mem_union_right W₁ hx
    rw [disks (i+1) hi x hx',disks i hi.le x hx',diskTag_cell_right sep hx,
      diskTag_cell_right sep hx]
    exact split_bound hk sm (cv.disk_drop hk big (by omega) hx)
  intro z hz
  have parents :
      ((W₁ ∪ W₂).image (terminalDisk (W₁ ∪ W₂) Z R L)).card ≤ 2*N L := by
    refine le_trans (label_count_le _ (diskTag W₁ r s L) _ ?_) (count L (by omega))
    intro x hx y hy e
    unfold terminalDisk
    rw [disks L le_rfl _ hy,disks L le_rfl _ hx,e]
  have eq : cell (W₁ ∪ W₂) Z (Z z) =
      cell (W₁ ∪ W₂) (diskTag W₁ r s (L+1)) (diskTag W₁ r s (L+1) z) := by
    ext y
    rw [mem_cell,mem_cell]
    exact and_congr_right fun hy => term z hz y hy
  rw [eq]
  exact occupancy_bound parents (tagged_mass cu cv sep len hz) pos cap

theorem layout_join (cu : NestedCuts X Y P U W₁ B H N M D k r)
    (cv : NestedCuts X Y P V W₂ B H N M D k s)
    (dis : Disjoint U V) (len : L+1 < M) (hk : 2 ≤ k) (big : ∀ i < M, 3 ≤ B i)
    (cnt : 2*N (L+1) ≤ J) (sm : 2 ≤ ε*k)
    (pos : 0 < H (L+1)) (cap : 6*(N L : ℝ) ≤ η*H (L+1))
    (disks : ∀ i ≤ L, ∀ x ∈ W₁ ∪ W₂, disk (W₁ ∪ W₂) Z (R i x) x =
      cell (W₁ ∪ W₂) (diskTag W₁ r s i) (diskTag W₁ r s i x))
    (term : ∀ x ∈ W₁ ∪ W₂, ∀ y ∈ W₁ ∪ W₂, Z y = Z x ↔
      diskTag W₁ r s (L+1) y = diskTag W₁ r s (L+1) x)
    (cuts : MetricCuts (W₁ ∪ W₂) Z R L 2 (distortion J))
    (terminal : ∀ x ∈ W₁ ∪ W₂, 16*E x ≤ R L x)
    (resolution : ∀ x ∈ W₁ ∪ W₂, ∀ y ∈ W₁ ∪ W₂, Z y ≠ Z x →
      16*distortion J*E x ≤ ‖Z y-Z x‖) :
    Layout (W₁ ∪ W₂) W₂ Z E R L J ε η := by
  obtain ⟨a,b,c⟩ := layout_counts cu cv dis len hk big cnt sm pos cap disks term
  refine ⟨a,cuts,b,terminal,resolution,?_⟩
  intro z hz
  convert c z hz using 5

#print axioms layout_counts
#print axioms layout_join
end Erdos657.Geometry.Shells
