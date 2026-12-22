import LayoutPressure

/-! # Only the persistent tangency case remains in the disk argument -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}


def TangentGap : Prop :=
  ∀ C I : ℕ, ∀ L d : ℝ, 0 < L → 0 < d →
  ∃ k W : ℕ, ∀ N : ℕ, ∃ B : ℝ, ∃ n : ℕ, ∃ η : ℝ,
  ∃ m J : ℕ, ∃ F : ℝ, 3 ≤ B ∧ 0 < η ∧ 0 < m ∧ 1 ≤ F ∧
  ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
    {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {r : ℝ},
    Window C I n η P U V σ s t o e (12*r) (12*r) (d/2) →
    let X := horizontal σ s t
    let Y := vertical σ s t
    o ∈ P → e ∈ P → (∀ x ∈ P, ‖X x‖ ≤ L) → Tube.Tube P X Y 1 0 r →
    Persistent X Y U F m J →
    ∀ q, room q W = N → CanSplit X Y P U B W k q → CanSplit X Y P V B W k q → False

theorem nested_of_tangent (h : TangentGap) : NestedGap := by
  intro C I L d hL hd
  obtain ⟨k,W,test⟩ := h C I L d hL hd
  refine ⟨k,W,?_⟩
  intro N
  obtain ⟨B,n,η,m,J,F,big,pos,hm,hf,rule⟩ := test N
  obtain ⟨a,τ,ht,force⟩ := forced_tangent C I J hm hf (half_pos hd) hL
  refine ⟨B,n+a,min η τ,big,lt_min pos ht,?_⟩
  intro K P U V σ s t o e r w X Y ho he box thin q hq cu cv
  have left := w.reduce (N := n) (by omega) (min_le_left _ _) (Subset.refl _) w.mass le_rfl
  rcases force (w.reduce (by omega) (min_le_right _ _) (Subset.refl _) w.mass le_rfl)
    ho he box thin with hp|hp
  · exact rule left ho he box thin hp q hq cu cv
  exact rule left.exchange he ho box thin hp q hq cv cu

theorem islands_of_tangent (h : TangentGap) : Bands.IslandGap :=
  islands_of_nested (nested_of_tangent h)

#print axioms islands_of_tangent
end Erdos657.Geometry.Shells
