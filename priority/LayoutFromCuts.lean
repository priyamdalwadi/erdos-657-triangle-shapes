import LayoutCombine
import LayoutCells
import LayoutChoose
import LayoutCountRoom

/-! # A layout from the actual survivor disks -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}
  {T : Finset (Plane K)} {A : Finset (Plane K × ℝ)} {p q : Plane K × ℝ}
open Erdos657.Geometry.Tree Erdos657.Geometry.IslandForce
variable {U' V' W : Finset (Plane K)}
  {u v : ℂ} {i L k : ℕ} {Q A₀ G : ℝ} {l : ℕ → Plane K → Plane K × ℝ}
  {h q : ℕ → ℕ}
  {label : ℕ → Plane K → Bool × (Plane K × ℝ)} {R : ℕ → Plane K → ℝ}
  {c : Plane K → Plane K} {Z : Plane K → ℂ}

variable {l' : ℕ → Plane K → Plane K × ℝ}

theorem round_layout
    (cu : NestedCuts X Y P U U' (fun _ => B) h q (L+2) D k l)
    (cv : NestedCuts X Y P V V' (fun _ => B) h q (L+2) D k l')
    (dis : Disjoint U V) (hk : 2 ≤ k) (hb : 3 ≤ B)
    (cnt : 2*q (L+1) ≤ J) (sm : 2 ≤ ε*k)
    (pos : 0 < h (L+1)) (cap : 6*(q L : ℝ) ≤ η*h (L+1))
    (w : Rounding X Y (U' ∪ V') L B Q A₀ G (joinedRadius U' l l') (diskTag U' l l') c Z)
    (ha : 64*(1+‖u‖+‖v‖) ≤ A₀) (hg : distortion J ≤ G) (hh : layoutGap J ≤ G) :
    ∃ r, Layout (U' ∪ V') V' Z (envelope X Y (X ∘ c) (Y ∘ c) u v) r L J ε η := by
  obtain ⟨count,split,occ⟩ := layout_counts (L := L) cu cv dis (by omega) hk
    (fun _ _ => hb) cnt sm pos cap w.disks w.term
  refine layout_choose subset_union_right count hh ?_ ?_ ?_ ?_ split ?_
    (w.resolution ha hg) ?_
  · intro i hi x hx
    exact mul_pos w.posA (w.pos i (by omega) x hx)
  · intro i hi x hx
    exact mul_le_mul_of_nonneg_left (w.anti (i+1) (by omega) i (by omega) x hx) w.posA.le
  · intro i hi x hx y hy le
    exact congrArg (fun z => A₀*z) (w.equal i (by omega) x hx y hy
      ((w.iff_near (i := i) (by omega) hx hy).mp le))
  · intro i hi x hx y hy
    by_cases e : diskTag U' l l' i y = diskTag U' l l' i x
    · exact Or.inl (w.short (by omega) hx hy e)
    exact Or.inr (w.long (by omega) hx hy e).le
  · intro x hx
    exact (w.error ha hx).trans (mul_le_mul_of_nonneg_left
      (w.anti (L+1) le_rfl L (by omega) x hx) w.posA.le)
  intro z hz
  convert occ z hz using 5

#print axioms round_layout
end Erdos657.Geometry.Shells
