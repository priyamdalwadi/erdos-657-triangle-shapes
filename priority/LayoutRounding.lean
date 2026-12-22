import NestedCutsDecay
import GeoTreeDisplay
import ShellNested

/-! # Rounding the two surviving sets at a common terminal level -/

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


structure Hierarchy (X Y : Plane K → ℂ) (W : Finset (Plane K)) (L : ℕ) (B : ℝ)
    (R : ℕ → Plane K → ℝ) (label : ℕ → Plane K → Bool × (Plane K × ℝ)) : Prop where
  pos : ∀ i ≤ L+1, ∀ x ∈ W, 0 < R i x
  anti : ∀ i ≤ L+1, ∀ j ≤ i, ∀ x ∈ W, R i x ≤ R j x
  equal : ∀ i ≤ L+1, ∀ x ∈ W, ∀ y ∈ W, label i y = label i x → R i y = R i x
  close : ∀ i ≤ L+1, ∀ x ∈ W, ∀ y ∈ W, label i y = label i x →
    gap X Y y x ≤ 2*R i x
  far : ∀ i ≤ L+1, ∀ x ∈ W, ∀ y ∈ W, label i y ≠ label i x →
    (B-1)*R i x < gap X Y y x

variable {label : ℕ → Plane K → Bool × (Plane K × ℝ)} {R : ℕ → Plane K → ℝ}

def anchor (label : ℕ → Plane K → Bool × (Plane K × ℝ)) (L : ℕ) (x : Plane K) :=
  (label (L+1) x).2.1

def rounded (X Y : Plane K → ℂ) (u v : ℂ) (a : Plane K → Plane K) :=
  IslandForce.proj (X ∘ a) (Y ∘ a) u v

variable {c : Plane K → Plane K} {Z : Plane K → ℂ}

structure Rounding (X Y : Plane K → ℂ) (W : Finset (Plane K)) (L : ℕ)
    (B Q A₀ G : ℝ) (R : ℕ → Plane K → ℝ) (label : ℕ → Plane K → Bool × (Plane K × ℝ))
    (c : Plane K → Plane K) (Z : Plane K → ℂ) : Prop extends Hierarchy X Y W L B R label where
  anchor_eq : ∀ x ∈ W, ∀ y ∈ W, label (L+1) y = label (L+1) x → Z y = Z x
  width : ∀ x ∈ W, gap X Y x (c x) ≤ R (L+1) x
  lower : ∀ x ∈ W, ∀ y ∈ W, gap X Y (c y) (c x) ≤ Q*‖Z y-Z x‖
  upper : ∀ x ∈ W, ∀ y ∈ W, ‖Z y-Z x‖ ≤ (A₀/4)*gap X Y (c y) (c x)
  posQ : 0 ≤ Q
  posA : 0 < A₀
  one : 1 ≤ G
  factor : Q*(G*A₀)+4 ≤ B

variable (w : Rounding X Y W L B Q A₀ G R label c Z)

include w in
theorem Rounding.short (hi : i ≤ L+1) (hx : x ∈ W) (hy : y ∈ W)
    (same : label i y = label i x) : ‖Z y-Z x‖ ≤ A₀*R i x := by
  have a := (w.width x hx).trans (w.anti _ le_rfl _ hi _ hx)
  have b := (w.width y hy).trans (w.anti _ le_rfl _ hi _ hy)
  rw [w.equal _ hi x hx y hy same,gap_comm X Y y (c y)] at b
  have close : gap X Y (c y) (c x) ≤ 4*R i x := by
    linarith only [a,b,w.close i hi x hx y hy same,
      gap_triangle X Y (c y) y (c x),gap_triangle X Y y x (c x)]
  exact (w.upper x hx y hy).trans ((mul_le_mul_of_nonneg_left close
    (div_nonneg w.posA.le (by norm_num))).trans_eq (by ring))

include w in
theorem Rounding.long (hi : i ≤ L+1) (hx : x ∈ W) (hy : y ∈ W)
    (ne : label i y ≠ label i x) : G * (A₀ * R i x) < ‖Z y-Z x‖ := by
  have m := w.far i hi x hx y hy ne
  have n := w.far i hi y hy x hx (Ne.symm ne)
  rw [gap_comm X Y x y] at n
  have rx := (w.width x hx).trans (w.anti _ le_rfl _ hi _ hx)
  have ry := (w.width y hy).trans (w.anti _ le_rfl _ hi _ hy)
  rw [gap_comm X Y x (c x)] at rx
  have t : gap X Y y x ≤ R i y + R i x + Q*‖Z y-Z x‖ := by
    linarith only [rx,ry,w.lower x hx y hy,
      gap_triangle X Y y (c y) x,gap_triangle X Y (c y) (c x) x]
  have b := w.factor
  have pg : 0 < G := lt_of_lt_of_le zero_lt_one w.one
  by_contra! le
  have a := mul_le_mul_of_nonneg_left le w.posQ
  rcases le_total (R i x) (R i y) with h|h
  · have a' := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h w.posA.le) pg.le) w.posQ)
    linarith only [n,t,a,a',h,mul_le_mul_of_nonneg_right b (w.pos i hi y hy).le,w.pos i hi y hy]
  linarith only [m,t,a,h,mul_le_mul_of_nonneg_right b (w.pos i hi x hx).le,w.pos i hi x hx]

#print axioms Rounding.long
end Erdos657.Geometry.Shells
