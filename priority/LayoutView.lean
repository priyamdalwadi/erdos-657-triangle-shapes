import LayoutObstruction
import LayoutVisible

/-! # Uniform parameters for two islands with no tangential chords -/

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

def ClearView (X Y : Plane K → ℂ) (U : Finset (Plane K)) (F : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ U, IslandForce.span X Y x y ≤ F*‖X y+Y y-(X x+Y x)‖

def speed (A : ℝ) := 64*(3+4*A)

theorem view_control (w : Window C I n η P U V σ s t o e (12*r) (12*r) d)
    (ho : o ∈ P) (he : e ∈ P) (box : ∀ x ∈ P, ‖horizontal σ s t x‖ ≤ A₀)
    (thin : Tube.Tube P (horizontal σ s t) (vertical σ s t) 1 0 r)
    (hm : 2 ≤ F) (small : 4*F*r ≤ d) (hr : r ≤ 1)
    (lu : ClearView (horizontal σ s t) (vertical σ s t) U F)
    (lv : ClearView (horizontal σ s t) (vertical σ s t) V F) :
    let X := horizontal σ s t
    let Y := vertical σ s t
    let u := X e-X o
    let v := Y e-Y o
    parallel U V X Y u v (24*r) ∧ Visibility X Y u v (U ∪ V) (2*F/d) (speed A₀) ∧
    64*(1+‖u‖+‖v‖) ≤ speed A₀ := by
  intro X Y u v
  obtain ⟨ch,dist⟩ := w.visible_bounds ho he box thin hm small lu lv
  have pos : 0 ≤ A₀ := (norm_nonneg _).trans (box o ho)
  refine ⟨ch,?_,?_⟩
  · intro x hx y hy
    obtain ⟨l,h⟩ := dist x hx y hy
    refine ⟨l,h.trans ?_⟩
    rw [gap_comm X Y x y]
    exact mul_le_mul_of_nonneg_right (by unfold speed; linarith only [pos])
      ((norm_nonneg _).trans (le_max_left _ _))
  have a : ‖u‖ ≤ A₀+A₀ := (norm_sub_le _ _).trans (add_le_add (box e he) (box o ho))
  have b : ‖v‖ ≤ ‖u‖+2*r := (tube_pair thin he ho).1
  unfold speed
  linarith only [a,b,hr]

theorem view_scale (J : ℕ) (hf : 2 ≤ F) (hd : 0 < d) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ r : ℝ, 0 < r → 8*(12*r+12*r) ≤ d*τ →
      4*F*r ≤ d ∧ 2*(12*r) ≤ d ∧ r ≤ 1 ∧ 16*(24*r) ≤ 1 ∧
      16*(24*r)*(2*F/d)*distortion J ≤ 1 := by
  have p : 0 < F := by linarith
  have q := distortion_pos J
  let c := 384*(2*F/d)*distortion J
  have pc : 0 < c := by unfold c; positivity
  let b := min (d/24) (min (d/(4*F)) (min (1/384) (1/c)))
  have pb : 0 < b := by unfold b; positivity
  refine ⟨b/d,div_pos pb hd,?_⟩
  intro r hr bound
  rw [mul_div_cancel₀ _ hd.ne'] at bound
  have le : r ≤ b := by linarith
  obtain ⟨l,a,u,v⟩ := show r ≤ d/24 ∧ r ≤ d/(4*F) ∧ r ≤ 1/384 ∧ r ≤ 1/c by
    simpa only [b,le_min_iff] using le
  have s := (le_div_iff₀ (by positivity)).mp a
  have t := (le_div_iff₀ pc).mp v
  refine ⟨by linarith only [s],by linarith only [l],by linarith only [u],by linarith only [u],?_⟩
  unfold c at t
  exact le_trans (le_of_eq (by ring : 16*(24*r)*(2*F/d)*distortion J =
    r*(384*(2*F/d)*distortion J))) t

#print axioms view_scale
end Erdos657.Geometry.Shells
