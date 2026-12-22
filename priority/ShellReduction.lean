import ShellConsequence
import ShellCoupled

/-! # Applying the cluster partitions to a graph obstruction -/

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


def AdaptiveGap : Prop :=
  ∀ C I : ℕ, ∀ L d : ℝ, 0 < L → 0 < d →
  ∃ H D : ℕ, ∀ N : ℕ, ∃ B : ℝ, ∃ n : ℕ, ∃ η : ℝ, 3 ≤ B ∧ 0 < η ∧
  ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
    {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {r : ℝ},
    Window C I n η P U V σ s t o e (12*r) (12*r) (d/2) →
    let X := horizontal σ s t
    let Y := vertical σ s t
    o ∈ P → e ∈ P → (∀ x ∈ P, ‖X x‖ ≤ L) → Tube.Tube P X Y 1 0 r →
    Split X Y U B H D N → Split X Y V B H D N → False

theorem islands_of_adaptive (rule : AdaptiveGap) : Bands.IslandGap := by
  intro C I L d hL hd
  obtain ⟨H,D,force⟩ := rule C I L d hL hd
  choose B size small big pos test using force
  obtain ⟨N,m,τ,hτ,get⟩ := adaptive_pair C I H D big
  obtain ⟨n,cap⟩ := max_prefix size N
  obtain ⟨η,hη,limit⟩ := min_prefix pos N
  let r := min (d/100) (d*min τ η/400)
  have hr : 0 < r := by unfold r; positivity
  have sm : 100*r ≤ d := by linarith only [show r ≤ d/100 from min_le_left _ _]
  have tiny : 400*r ≤ d*min τ η := by
    linarith only [show r ≤ d*min τ η/400 from min_le_right _ _]
  refine ⟨r,r,hr,hr,m+n,?_⟩
  intro K P hn hp few σ s t nz X Y bound thin isl
  obtain ⟨U,V,o,e,w,ho,he⟩ := tube_islands hp few hn (left_ne_zero_of_mul nz)
    (right_ne_zero_of_mul nz) hr sm tiny thin isl
  obtain ⟨i,hi,cu,cv⟩ := get (w.reduce (by omega) (min_le_left _ _) (Subset.refl _) w.mass le_rfl)
  exact test i (w.reduce ((cap i hi).trans (Nat.le_add_left _ _))
    ((min_le_right _ _).trans (limit i hi)) (Subset.refl _) w.mass le_rfl)
    ho he bound thin cu cv

#print axioms islands_of_adaptive
end Erdos657.Geometry.Shells
