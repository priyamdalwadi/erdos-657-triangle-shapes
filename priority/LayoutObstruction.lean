import LayoutFromCuts
import LayoutAnchors
import LayoutLimits

/-! # Visible configurations violate the uniform depth bound -/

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


set_option maxHeartbeats 1300000 in
theorem visible_obstruction
    (hp : Proper P) (hd : (distances P).card ≤ C*P.card) (hn : 0 < P.card)
    (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V)
    (su : P.card ≤ I*U.card) (sv : P.card ≤ I*V.card)
    (lim : Limits (C*(I*2)) ((I*2)^2) k L ε η)
    (hb : 3 ≤ B) (du : Disk (horizontal σ s t) (vertical σ s t) U o a)
    (dv : Disk (horizontal σ s t) (vertical σ s t) V e a)
    (dx : d+a+a ≤ ‖horizontal σ s t e-horizontal σ s t o‖)
    (small : 2*a ≤ d)
    (chord : parallel U V (horizontal σ s t) (vertical σ s t) u v δ)
    (vis : Visibility (horizontal σ s t) (vertical σ s t) u v (U ∪ V) Q A₀)
    (pos : 0 ≤ δ) (sm : 16*δ ≤ 1) (pq : 0 ≤ Q) (pa : 0 < A₀)
    (ha : 64*(1+‖u‖+‖v‖) ≤ A₀)
    (cu : CanSplit (horizontal σ s t) (vertical σ s t) P U B (L+2) k q)
    (cv : CanSplit (horizontal σ s t) (vertical σ s t) P V B (L+2) k q)
    (cnt : 2*room q (L+2) = J) (fine : 16*δ*Q*distortion J ≤ 1)
    (gg : 1 ≤ G) (gd : distortion J ≤ G) (gl : layoutGap J ≤ G)
    (high : Q*(G*A₀)+4 ≤ B) : False := by
  obtain ⟨U',l,cu⟩ := cu
  obtain ⟨V',l',cv⟩ := cv
  have h := combine_hierarchy (L := L) cu cv dis lim.drop hb du dv dx small
  let c := anchor (diskTag U' l l') L
  have ea := fun (x : Plane K) (hx : x ∈ U' ∪ V') => tag_anchor cu cv dis hx
  have w := vis.rounding (c := c) h ea (fun x _ y _ e => congrArg (fun p => p.2.1) e)
    pq pa gg high
  obtain ⟨count,ph,cap⟩ := layout_room q (L := L) (M := L+2) (by omega) lim.drop lim.mass
  obtain ⟨R,layout⟩ := round_layout cu cv dis lim.drop hb (count.trans_eq cnt) lim.tie ph cap
    w ha gd gl
  have mass := population su (cu.half le_rfl)
  have mass' := population sv (cv.half le_rfl)
  have ru := cu.sub.trans hu
  have rv := cv.sub.trans hv
  have sub := union_subset ru rv
  have big := mass.trans (Nat.mul_le_mul_left _ (card_le_card
    (show U' ⊆ U' ∪ V' from subset_union_left)))
  have nz : 0 < (U' ∪ V').card := Nat.pos_of_mul_pos_left (hn.trans_le big)
  apply lim.depth.not_ge
  exact embedded_depth (sub_proper hp sub) (sub_distances hd sub big) nz
    subset_union_left subset_union_right (dis.mono cu.sub cv.sub)
    (paired_mass ru rv mass mass') lim.pos lim.small lim.nn lim.cap σ s t
    (fun x hx y hy => chord x (cu.sub hx) y (cv.sub hy)) pos sm pq fine
    (F := horizontal σ s t ∘ c) (H := vertical σ s t ∘ c)
    (fun x hx y hy => (vis _ (ea x hx).1 _ (ea y hy).1).1) layout

#print axioms visible_obstruction
end Erdos657.Geometry.Shells
