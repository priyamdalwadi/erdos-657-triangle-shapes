import LayoutCutoff

/-! # The visible case of the two-island exclusion -/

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

variable {F : ℝ}

set_option maxHeartbeats 1200000 in
theorem visible_disks (C I : ℕ) (hf : 2 ≤ F) (hd : 0 < d) (ha : 0 < A₀) :
    ∃ n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {r : ℝ},
    Window C I n η P U V σ s t o e (12*r) (12*r) d →
    let X := horizontal σ s t
    let Y := vertical σ s t
    o ∈ P → e ∈ P → (∀ x ∈ P, ‖X x‖ ≤ A₀) → Tube.Tube P X Y 1 0 r →
      ClearView X Y U F → ClearView X Y V F → False := by
  obtain ⟨k,L,ε,τ,lim⟩ := choose_limits (C*(I*2)) ((I*2)^2)
  choose B η big pos stop using visible_cutoff (C := C) (I := I) lim hf hd ha
  obtain ⟨M,n,δ,hδ,make⟩ := layer_selection C I (100*k*(L+2+1)) (5*(L+2)+5) (L+2) big
  obtain ⟨ρ,hρ,le⟩ := min_prefix pos M
  refine ⟨n+1,min ρ δ,lt_min hρ hδ,?_⟩
  intro K P U V σ s t o e r w X Y ho he bound thin lu lv
  obtain ⟨q,cnt,data⟩ := make
    (w.reduce (by omega) (min_le_right _ _) (Subset.refl _) w.mass le_rfl)
  let j := room q (L+2)
  have lay : Layers X Y U V (100*k*(L+2+1)) (5*(L+2)+5) (L+2)
      (fun _ => B j) q := fun i hi => data i hi
  obtain ⟨cu,cv⟩ := nest_both (L := L+2) (k := k) w.left w.right lay
  exact stop j (w.reduce (N := 1) (by omega) ((min_le_left _ _).trans (le j cnt))
    (Subset.refl _) w.mass le_rfl) ho he bound thin q rfl cu cv lu lv

#print axioms visible_disks
end Erdos657.Geometry.Shells
