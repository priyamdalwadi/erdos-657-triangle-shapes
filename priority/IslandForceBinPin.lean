import IslandForceBinTarget
import IslandForceProjection

/-!
# Pin at an arbitrary point of the source chart

The error in an increment of the pinned quadratic observable is
bounded by the source radius times the target displacement. There
is no bound on the width of the target in this estimate.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C I L : ℕ} {ε : ℝ}
  {α : Type} {q : ℕ → Plane K → α} {f : ℕ → Plane K → ℝ}
  {Z : Plane K → ℝ} {E : Plane K → Plane K → ℝ} {d : K → ℝ}

open Erdos657.Derivative Erdos657.Core Erdos657.Geometry.Residues Erdos657.Geometry.Tube

variable {X Y : Plane K → ℂ} {u v ω : ℂ} {δ : ℝ}
  {σ : complexField K →+* ℂ} {s t : Vec}
  {A : ℕ → α → Plane K} {r : ℕ → α → ℝ}

def pin (X Y : Plane K → ℂ) (u v ω : ℂ) (y : Plane K) : ℝ :=
  (ω*((u-X y)*(v-Y y))).re

def realLength (σ : complexField K →+* ℂ) (s : Vec) (ω : ℂ) (g : K) : ℝ :=
  (ω*(s.1*s.2*σ (complexCode (g,0)))).re

theorem pin_error {x : Plane K} (a : ‖X x-u‖ ≤ δ) (b : ‖Y x-v‖ ≤ δ)
    (unit : ‖ω‖ ≤ 1) (y w : Plane K) :
    |pin X Y (X x) (Y x) ω y - pin X Y (X x) (Y x) ω w -
      (pin X Y u v ω y - pin X Y u v ω w)| ≤ δ * span X Y y w := by
  unfold pin
  rw [← Complex.sub_re,← Complex.sub_re,← Complex.sub_re,← mul_sub,
    ← mul_sub,← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) unit).trans ?_
  have e : (X x-X y)*(Y x-Y y)-(X x-X w)*(Y x-Y w)-
      ((u-X y)*(v-Y y)-(u-X w)*(v-Y w)) =
    (Y x-v)*(X w-X y)+(X x-u)*(Y w-Y y) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,span,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    (mul_le_mul_of_nonneg_right a (norm_nonneg _))

theorem sees_pin
    (box : ∀ x ∈ U, ‖horizontal σ s t x-u‖ ≤ δ ∧ ‖vertical σ s t x-v‖ ≤ δ)
    (unit : ‖ω‖ ≤ 1) :
    Sees U V (realLength σ s ω)
      (pin (horizontal σ s t) (vertical σ s t) u v ω)
      (fun y w => δ * span (horizontal σ s t) (vertical σ s t) y w) := by
  intro x hx y _ w _
  have h := pin_error (box x hx).1 (box x hx).2 unit y w
  simpa only [pin,realLength,embedded_product] using h

theorem pin_rank (hp : Proper P) (hd : (distances P).card ≤ C * P.card)
    (hu : U ⊆ P) (dis : Disjoint U V) (hn : 0 < P.card)
    (many : P.card^2 ≤ I * (U.card * V.card))
    (p : Plan P V q f L) (he : 0 < ε) (small : 12*(I:ℝ)*ε ≤ 1)
    (ties : ∀ i < L, ∀ y ∈ V, ((tie P (q i) (f i) y).card:ℝ) ≤
      ε/2 * (cell P (q i) (q i y)).card)
    (box : ∀ x ∈ U, ‖horizontal σ s t x-u‖ ≤ δ ∧ ‖vertical σ s t x-v‖ ≤ δ)
    (unit : ‖ω‖ ≤ 1)
    (h : Target V q f (pin (horizontal σ s t) (vertical σ s t) u v ω)
      (fun y w => δ * span (horizontal σ s t) (vertical σ s t) y w) A r L) :
    (L:ℝ)*ε^2 ≤ 1024*C*I^2 :=
  target_rank hp hd hu dis hn many p he small ties (sees_pin box unit) h

#print axioms pin_rank
end Erdos657.Geometry.IslandForce.Bin
