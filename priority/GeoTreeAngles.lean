import IslandForceProjection

/-!
# Detecting a target displacement from perturbed source chords

The exact squared-length projections at two source anchors eliminate
the quadratic part on subtraction. This permits sensitivity thresholds
that are much smaller than the total width of the target cluster.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Lower Erdos657.Geometry.IslandForce
open scoped Classical

variable {K : Subfield ℝ} {O V : Finset (Plane K)}
  {X Y : Plane K → ℂ} {u v : ℂ} {δ R : ℝ} {o p y w : Plane K}

def crossValue (X Y : Plane K → ℂ) (x y : Plane K) := (X y-X x)*(Y y-Y x)

def signal (X Y : Plane K → ℂ) (o y w : Plane K) := crossValue X Y o w - crossValue X Y o y

def wedge (X Y : Plane K → ℂ) (u v : ℂ) (o p : Plane K) :=
  v*(X p-X o) - u*(Y p-Y o)

def angular (X Y : Plane K → ℂ) (o p y w : Plane K) :=
  wedge X Y (X y-X o) (Y w-Y o) o p

theorem signal_factor (X Y : Plane K → ℂ) (o y w : Plane K) :
    signal X Y o y w = (Y w-Y o)*(X w-X y)+(X y-X o)*(Y w-Y y) := by
  unfold signal crossValue
  ring

theorem signal_change (X Y : Plane K → ℂ) (x o y w : Plane K) :
    ‖signal X Y x y w-signal X Y o y w‖ ≤
      IslandForce.span X Y o x * IslandForce.span X Y y w := by
  rw [signal_factor,signal_factor]
  rw [show (Y w-Y x)*(X w-X y)+(X y-X x)*(Y w-Y y) -
      ((Y w-Y o)*(X w-X y)+(X y-X o)*(Y w-Y y)) =
      (Y o-Y x)*(X w-X y)+(X o-X x)*(Y w-Y y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_sub_rev (Y o),norm_sub_rev (X o)]
  unfold IslandForce.span
  linarith only [mul_nonneg (norm_nonneg (X x-X o)) (norm_nonneg (X w-X y)),
    mul_nonneg (norm_nonneg (Y x-Y o)) (norm_nonneg (Y w-Y y))]

theorem wedge_change (chord : parallel O V X Y u v δ)
    (ho : o ∈ O) (hy : y ∈ V) (hw : w ∈ V) (p : Plane K) :
    ‖wedge X Y u v o p‖ ≤ ‖angular X Y o p y w‖ + δ*IslandForce.span X Y o p := by
  have e : angular X Y o p y w-wedge X Y u v o p =
      (Y w-Y o-v)*(X p-X o) - (X y-X o-u)*(Y p-Y o) := by
    unfold angular wedge
    ring
  have l : ‖angular X Y o p y w-wedge X Y u v o p‖ ≤ δ*IslandForce.span X Y o p := by
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,IslandForce.span,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (chord _ ho _ hw).2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (chord _ ho _ hy).1 (norm_nonneg _))
  have t := (norm_sub_le (angular X Y o p y w) _).trans (add_le_add le_rfl l)
  rwa [sub_sub_cancel] at t

theorem angular_control (X Y : Plane K → ℂ) (o p y w : Plane K)
    (a : ‖X y-X o‖+‖Y w-Y o‖ ≤ R)
    (b : ‖X y-X p‖+‖Y w-Y p‖ ≤ R) :
    ‖angular X Y o p y w‖ * IslandForce.span X Y y w ≤
      R*(‖signal X Y o y w‖+‖signal X Y p y w‖) := by
  have hx : angular X Y o p y w * (X w-X y) =
      (X y-X o)*signal X Y p y w-(X y-X p)*signal X Y o y w := by
    simp only [signal_factor,angular,wedge]
    ring
  have hy : angular X Y o p y w * (Y w-Y y) =
      (Y w-Y p)*signal X Y o y w-(Y w-Y o)*signal X Y p y w := by
    simp only [signal_factor,angular,wedge]
    ring
  rw [IslandForce.span,mul_add,← norm_mul,← norm_mul,hx,hy]
  refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
  simp only [norm_mul]
  linarith only [mul_le_mul_of_nonneg_right a (norm_nonneg (signal X Y p y w)),
    mul_le_mul_of_nonneg_right b (norm_nonneg (signal X Y o y w))]

structure Transverse (O V : Finset (Plane K)) (X Y : Plane K → ℂ)
    (u v : ℂ) (δ R : ℝ) (tol : Plane K → ℝ) : Prop where
  chord : parallel O V X Y u v δ
  pos : 0 ≤ R
  bound : ∀ o ∈ O, ∀ y ∈ V, ∀ w ∈ V, ‖X y-X o‖ + ‖Y w-Y o‖ ≤ R
  angle : ∀ o ∈ O, ∀ p ∈ O, o ≠ p →
    R*(tol o + tol p) + δ*IslandForce.span X Y o p < ‖wedge X Y u v o p‖

variable {tol : Plane K → ℝ}

theorem Transverse.single (t : Transverse O V X Y u v δ R tol)
    (hy : y ∈ V) (hw : w ∈ V) (nz : 0 < IslandForce.span X Y y w)
    (ho : o ∈ O) (hp : p ∈ O)
    (lo : ‖signal X Y o y w‖ ≤ tol o * IslandForce.span X Y y w)
    (lp : ‖signal X Y p y w‖ ≤ tol p * IslandForce.span X Y y w) : o = p := by
  by_contra ne
  have l := wedge_change t.chord ho hy hw p
  have a : R*(tol o+tol p) < ‖angular X Y o p y w‖ := by
    linarith only [t.angle o ho p hp ne,l]
  have g := angular_control X Y o p y w (t.bound o ho y hy w hw) (t.bound p hp y hy w hw)
  linarith only [g,mul_lt_mul_of_pos_right a nz,mul_le_mul_of_nonneg_left (add_le_add lo lp) t.pos]

#print axioms Transverse.single
end Erdos657.Geometry.Tree
