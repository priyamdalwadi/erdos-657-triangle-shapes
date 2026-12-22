import LayoutView

/-! # A bounded visible tree cannot occur at any fixed projection constant -/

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

set_option maxHeartbeats 1600000 in
theorem visible_cutoff (lim : Limits (C*(I*2)) ((I*2)^2) k L ε τ)
    (hf : 2 ≤ F) (hd : 0 < d) (ha : 0 < A₀) (N : ℕ) :
    ∃ B η : ℝ, 3 ≤ B ∧ 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {r : ℝ},
    Window C I 1 η P U V σ s t o e (12*r) (12*r) d →
    let X := horizontal σ s t
    let Y := vertical σ s t
    o ∈ P → e ∈ P → (∀ x ∈ P, ‖X x‖ ≤ A₀) → Tube.Tube P X Y 1 0 r →
    ∀ q : ℕ → ℕ, room q (L+2) = N →
      CanSplit X Y P U B (L+2) k q → CanSplit X Y P V B (L+2) k q →
      ClearView X Y U F → ClearView X Y V F → False := by
  let J := 2*N
  let Q := 2*F/d
  let G := max (distortion J) (layoutGap J)
  let B := Q*(G*speed A₀)+4
  have pq : 0 ≤ Q := by
    have : 0 < F := by linarith
    unfold Q
    positivity
  have pg : 1 ≤ G := (layoutGap_one J).trans (le_max_right _ _)
  have pp : 0 < speed A₀ := by unfold speed; positivity
  have big : 3 ≤ B := by
    unfold B
    linarith only [mul_nonneg pq (mul_nonneg (zero_le_one.trans pg) pp.le)]
  obtain ⟨η,hη,shrink⟩ := view_scale J hf hd
  refine ⟨B,η,big,hη,?_⟩
  intro K P U V σ s t o e r w X Y ho he bound thin q eq cu cv lu lv
  have hr : 0 < r := by linarith only [w.rad]
  obtain ⟨sm,sh,one,tiny,fine⟩ := shrink r hr w.small
  obtain ⟨para,vis,le⟩ := view_control w ho he bound thin hf sm one lu lv
  exact visible_obstruction w.proper w.few w.large w.left w.right w.apart w.mass w.other
    lim big w.box w.box' w.dx sh para vis (by positivity) tiny pq pp le cu cv
    (congrArg (2*·) eq) fine pg (le_max_left _ _) (le_max_right _ _) le_rfl

#print axioms visible_cutoff
end Erdos657.Geometry.Shells
