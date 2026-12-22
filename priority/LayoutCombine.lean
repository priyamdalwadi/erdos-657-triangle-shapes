import LayoutRounding
import LayoutCountTag

/-! # Combining two disk trees without assuming their radii agree -/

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

theorem cross_wide (h : d+a+b ≤ ‖X e-X o‖) (du : Disk X Y U o a)
    (dv : Disk X Y V e b) (hx : x ∈ U) (hy : y ∈ V) : d ≤ gap X Y y x := by
  apply le_max_of_le_left
  have le := (dv y hy).1
  rw [norm_sub_rev] at le
  linarith only [h,(du x hx).1,le,norm_sub_le_norm_sub_add_norm_sub (X e) (X y) (X o),
    norm_sub_le_norm_sub_add_norm_sub (X y) (X x) (X o)]

theorem NestedCuts.small_radius (cu : NestedCuts X Y P U U' (fun _ => B) h q M D k l)
    (hk : 2 ≤ k) (du : Disk X Y U o a) (hi : i < M) (hx : x ∈ U') :
    (B-1)*(l i x).2 < 2*a := by
  obtain ⟨y,hy,_,ne⟩ := cu.sibling_witness hk hi hx
  exact (cu.disk_gap hi hx hy ne).trans_le (gap_in_box du (cu.sub hy) (cu.sub hx))

theorem NestedCuts.anti (cu : NestedCuts X Y P U U' (fun _ => B) h q M D k l)
    (hk : 2 ≤ k) (hb : 3 ≤ B) (hi : i < M) (hj : J ≤ i) (hx : x ∈ U') :
    (l i x).2 ≤ (l J x).2 := by
  rcases hj.eq_or_lt with e|e
  · rw [e]
  have b : (B-1)*(l i x).2 < 2*(l J x).2 := cu.radius_decay hk e hi hx
  have pos := (cu.valid i hi x hx).2.1
  linarith only [b,mul_le_mul_of_nonneg_right hb pos.le]

def joinedRadius (W : Finset (Plane K)) (l l' : ℕ → Plane K → Plane K × ℝ)
    (i : ℕ) (x : Plane K) : ℝ := (diskTag W l l' i x).2.2

theorem combine_hierarchy
    (cu : NestedCuts X Y P U U' (fun _ => B) h q (L+2) D k l)
    (cv : NestedCuts X Y P V V' (fun _ => B) h q (L+2) D k l')
    (dis : Disjoint U V) (hk : 2 ≤ k) (hb : 3 ≤ B)
    (du : Disk X Y U o a) (dv : Disk X Y V e a) (hd : d+a+a ≤ ‖X e-X o‖)
    (small : 2*a ≤ d) :
    Hierarchy X Y (U' ∪ V') L B (joinedRadius U' l l') (diskTag U' l l') := by
  have sep := dis.mono cu.sub cv.sub
  constructor
  · intro i hi x hx
    have hi : i < L+2 := by omega
    rcases mem_union.mp hx with h|h
    · rw [joinedRadius,diskTag_left h]
      exact (cu.valid i hi x h).2.1
    rw [joinedRadius,diskTag_right sep h]
    exact (cv.valid i hi x h).2.1
  · intro i hi j hj x hx
    have hi : i < L+2 := by omega
    rcases mem_union.mp hx with h|h
    · simp only [joinedRadius,diskTag_left h]
      exact cu.anti hk hb hi hj h
    simp only [joinedRadius,diskTag_right sep h]
    exact cv.anti hk hb hi hj h
  · intro i _ x _ y _ eq
    rw [joinedRadius,joinedRadius,eq]
  · intro i hi x hx y hy eq
    have hi : i < L+2 := by omega
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · rw [diskTag_left hx,diskTag_left hy] at eq
      rw [joinedRadius,diskTag_left hx]
      exact cu.common_disk hi hx hy (congrArg Prod.snd eq)
    · simp [diskTag_left hx,diskTag_right sep hy] at eq
    · simp [diskTag_right sep hx,diskTag_left hy] at eq
    rw [diskTag_right sep hx,diskTag_right sep hy] at eq
    rw [joinedRadius,diskTag_right sep hx]
    exact cv.common_disk hi hx hy (congrArg Prod.snd eq)
  intro i hi x hx y hy ne
  have hi : i < L+2 := by omega
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · rw [joinedRadius,diskTag_left hx]
    exact cu.disk_gap hi hx hy fun e => ne (by rw [diskTag_left hx,diskTag_left hy,e])
  · rw [joinedRadius,diskTag_left hx]
    exact (cu.small_radius hk du hi hx).trans_le (small.trans
      (cross_wide hd du dv (cu.sub hx) (cv.sub hy)))
  · rw [joinedRadius,diskTag_right sep hx,gap_comm X Y y x]
    exact (cv.small_radius hk dv hi hx).trans_le (small.trans
      (cross_wide hd du dv (cu.sub hy) (cv.sub hx)))
  rw [joinedRadius,diskTag_right sep hx]
  exact cv.disk_gap hi hx hy fun e => ne (by rw [diskTag_right sep hx,diskTag_right sep hy,e])

#print axioms combine_hierarchy
end Erdos657.Geometry.Shells
