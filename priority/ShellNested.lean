import NestedCuts
import ShellLayerGap

/-! # Simultaneous nested partitions on the two islands -/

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


def CanSplit (X Y : Plane K → ℂ) (P U : Finset (Plane K)) (B : ℝ) (L k : ℕ)
    (q : ℕ → ℕ) :=
  ∃ W r, NestedCuts X Y P U W (fun _ => B) (fun i => 100*k*(L+1)*room q i)
    q L (5*L+5) k r

variable {L k : ℕ} {q : ℕ → ℕ}

theorem nest_one (hu : U ⊆ P)
    (h : ∀ i < L, Split X Y U B (100*k*(L+1)*room q i) (5*L+5) (q i)) :
    CanSplit X Y P U B L k q := by
  unfold Split at h
  choose! S A data using h
  exact nested_cuts (S := S) (A := A) (N := q) (H := fun i => 100*k*(L+1)*room q i)
    (B := fun _ => B) (k := k) (L := L) (D := 5*L+5) hu (by omega) (fun _ _ => le_rfl) data

theorem nest_both (hu : U ⊆ P) (hv : V ⊆ P)
    (h : Layers X Y U V (100*k*(L+1)) (5*L+5) L (fun _ => B) q) :
    CanSplit X Y P U B L k q ∧ CanSplit X Y P V B L k q :=
  ⟨nest_one hu (fun i hi => (h i hi).1),nest_one hv (fun i hi => (h i hi).2)⟩

def NestedGap : Prop :=
  ∀ C I : ℕ, ∀ L d : ℝ, 0 < L → 0 < d →
  ∃ k W : ℕ, ∀ N : ℕ, ∃ B : ℝ, ∃ n : ℕ, ∃ η : ℝ, 3 ≤ B ∧ 0 < η ∧
  ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
    {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {r : ℝ},
    Window C I n η P U V σ s t o e (12*r) (12*r) (d/2) →
    let X := horizontal σ s t
    let Y := vertical σ s t
    o ∈ P → e ∈ P → (∀ x ∈ P, ‖X x‖ ≤ L) → Tube.Tube P X Y 1 0 r →
    ∀ q, room q W = N → CanSplit X Y P U B W k q → CanSplit X Y P V B W k q → False

theorem layers_of_nested (h : NestedGap) : LayerGap := by
  intro C I L d hL hd
  obtain ⟨k,W,test⟩ := h C I L d hL hd
  refine ⟨100*k*(W+1),5*W+5,W,?_⟩
  intro N
  obtain ⟨B,n,η,big,pos,rule⟩ := test N
  refine ⟨B,n,η,big,pos,?_⟩
  intro K P U V σ s t o e r w X Y ho he box thin q hq lay
  obtain ⟨cu,cv⟩ := nest_both (k := k) (L := W) (B := B) w.left w.right lay
  exact rule w ho he box thin q hq cu cv

theorem islands_of_nested (h : NestedGap) : Bands.IslandGap :=
  islands_of_layers (layers_of_nested h)

#print axioms nest_both
#print axioms islands_of_nested
end Erdos657.Geometry.Shells
