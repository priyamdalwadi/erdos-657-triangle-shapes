import LayoutCombine

/-! # Terminal centers give representative values in the projected chart -/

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

theorem tag_anchor
    (cu : NestedCuts X Y P U U' (fun _ => B) h q (L+2) D k l)
    (cv : NestedCuts X Y P V V' (fun _ => B) h q (L+2) D k l')
    (dis : Disjoint U V) (hx : x ∈ U' ∪ V') :
    let a := anchor (diskTag U' l l') L
    a x ∈ U ∪ V ∧ gap X Y x (a x) ≤ joinedRadius U' l l' (L+1) x := by
  have sep := dis.mono cu.sub cv.sub
  rcases mem_union.mp hx with h|h
  · simp only [anchor,joinedRadius,diskTag_left h]
    exact ⟨mem_union_left _ (cu.valid _ (Nat.lt_succ_self _) x h).1,
      cu.close (Nat.lt_succ_self _) h⟩
  simp only [anchor,joinedRadius,diskTag_right sep h]
  exact ⟨mem_union_right _ (cv.valid _ (Nat.lt_succ_self _) x h).1,
    cv.close (Nat.lt_succ_self _) h⟩

def Visibility (X Y : Plane K → ℂ) (u v : ℂ) (W : Finset (Plane K)) (Q A₀ : ℝ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W,
    IslandForce.span X Y x y ≤ Q*‖IslandForce.proj X Y u v y-IslandForce.proj X Y u v x‖ ∧
    ‖IslandForce.proj X Y u v y-IslandForce.proj X Y u v x‖ ≤ (A₀/4)*gap X Y y x

theorem Visibility.rounding (vis : Visibility X Y u v (U ∪ V) Q A₀)
    (hc : Hierarchy X Y W L B R label)
    (ha : ∀ x ∈ W, c x ∈ U ∪ V ∧ gap X Y x (c x) ≤ R (L+1) x)
    (he : ∀ x ∈ W, ∀ y ∈ W, label (L+1) y = label (L+1) x → c y = c x)
    (pq : 0 ≤ Q) (pa : 0 < A₀) (high : 1 ≤ G) (big : Q*(G*A₀)+4 ≤ B) :
    Rounding X Y W L B Q A₀ G R label c (rounded X Y u v c) := by
  refine ⟨hc,?_,fun _ hx => (ha _ hx).2,?_,?_,pq,pa,high,big⟩
  · intro x hx y hy h
    simp only [rounded,IslandForce.proj,Function.comp_apply,he _ hx _ hy h]
  · intro x hx y hy
    have h := (vis _ (ha x hx).1 _ (ha y hy).1).1
    exact le_trans (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))) h
  exact fun x hx y hy => (vis _ (ha x hx).1 _ (ha y hy).1).2

#print axioms Visibility.rounding
end Erdos657.Geometry.Shells
