import IslandForceBinMask
import IslandForceBinLoss
import GeoTreePin

/-!
# Selecting one scalar pin for a family of target tests

A failed sibling test removes just one designated child. The test can
be charged to either endpoint. Choose the cheaper side when available.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C I L : ℕ} {ε : ℝ}
  {α : Type} {q : ℕ → Plane K → α} {f : ℕ → Plane K → ℝ}
  {Z : Plane K → ℝ} {E : Plane K → Plane K → ℝ} {d : K → ℝ}

variable {O : Finset (Plane K)} {X Y : Plane K → ℂ} {u v : ℂ}
  {δ R : ℝ} {tol : Plane K → ℝ} {m : ℕ} {β : Type} {F : ℕ → α → ℝ}

theorem entropy_detect (p : Cuts V q F L) (t : Transverse O V X Y u v δ R tol)
    (hm : 0 < m) (ho : m ≤ O.card)
    (I : Finset β) (l r : β → Plane K) (child : β → ℕ × α)
    (pairs : ∀ i ∈ I, l i ∈ V ∧ r i ∈ V ∧ 0 < span X Y (l i) (r i)) :
    ∃ o ∈ O, ∃ ω : ℂ, ‖ω‖ ≤ 1 ∧ ∃ bad : ℕ → α → Prop,
      (m:ℝ) * hiddenEntropy V q bad L ≤ 2*(∑ i ∈ I, childWeight V q L (child i)) ∧
      ∀ i ∈ I, ¬bad (child i).1 (child i).2 →
        tol o * span X Y (l i) (r i) <
          lossFactor m * |pin X Y (X o) (Y o) ω (r i)-pin X Y (X o) (Y o) ω (l i)| := by
  obtain ⟨o,ho',ω,hω,B,_,bound,see⟩ := t.pinned_detect hm ho I l r
    (fun i => childWeight V q L (child i)) (fun _ _ => p.weight_nn _) pairs
  refine ⟨o,ho',ω,hω,mask B child,
    (mul_le_mul_of_nonneg_left (p.mask_le B child) (Nat.cast_nonneg m)).trans bound,?_⟩
  exact fun i hi h => see i hi (fun hb => h ⟨i,hb,rfl⟩)

#print axioms entropy_detect
end Erdos657.Geometry.IslandForce.Bin
