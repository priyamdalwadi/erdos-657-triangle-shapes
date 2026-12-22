import AdaptiveGain

/-! # Normalizing the original affine tube and returning to its coordinates -/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}


variable {S T : Finset (Quad K)} {op : Quad K → Turn K} {f : Plane K → Plane K}
  {q : Plane K → Plane K} {B W H : ℕ} {δ u τ : ℝ}
open Erdos657.Derivative
variable {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}

variable {a b c e : ℂ} {β κ d ε : ℝ}

def normalize_y (a : ℂ) (s : Vec) : Vec := (s.1,s.2/a)

theorem normed_height (ha : a ≠ 0) (σ : complexField K →+* ℂ) (s t : Vec) (x : Plane K) :
    a*vertical σ (normalize_y a s) (normalize_y a t) x = vertical σ s t x := by
  simp only [vertical,normalize_y]
  field_simp

theorem tube_oscillation (ha : 0 < ‖a‖)
    (tube : Tube.Tube P (horizontal σ s t) (vertical σ s t) a b τ) :
    Osc P (horizontal σ s t) (vertical σ (normalize_y a s) (normalize_y a t)) (2*τ/‖a‖) := by
  intro x hx y hy
  have nz := norm_pos_iff.mp ha
  rw [le_div_iff₀ ha,mul_comm,← norm_mul,mul_sub,mul_sub,
    normed_height nz,normed_height nz]
  have k := norm_sub_le (vertical σ s t y-a*horizontal σ s t y-b)
    (vertical σ s t x-a*horizontal σ s t x-b)
  rw [show vertical σ s t y-vertical σ s t x-a*(horizontal σ s t y-horizontal σ s t x) =
    (vertical σ s t y-a*horizontal σ s t y-b) - (vertical σ s t x-a*horizontal σ s t x-b) by ring]
  exact k.trans ((add_le_add (tube _ hy) (tube _ hx)).trans_eq (two_mul _).symm)

theorem return_tube (ha : 0 < ‖a‖) :
    nearLine P (horizontal σ s t) (transverse σ (normalize_y a s) (normalize_y a t))
      c e (ε/2*(2*τ/‖a‖)) ⊆
    nearLine P (horizontal σ s t) (vertical σ s t) (a*(1+c)) (a*e) (ε*τ) := by
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,?_⟩
  have hz : vertical σ s t x-a*(1+c)*horizontal σ s t x-a*e =
      a*(transverse σ (normalize_y a s) (normalize_y a t) x-c*horizontal σ s t x-e) := by
    unfold transverse
    rw [mul_sub a (_ - _) e,mul_sub a (_ - _) (c * _),mul_sub a (vertical _ _ _ _) _,
      normed_height (norm_pos_iff.mp ha)]
    change vertical σ s t x-a*(1+c)*horizontal σ s t x-a*e =
      vertical σ s t x - a*horizontal σ s t x - a*(c*horizontal σ s t x) - a*e
    ring
  rw [hz,norm_mul]
  exact (mul_le_mul_of_nonneg_left h ha.le).trans_eq (by field_simp)

theorem thinner (hb : 0 < β) (hd : 0 < d) (hk : 0 < κ)
    (hr : 0 < r) (gap : 4*r ≤ d) (ht : 0 < τ)
    (small : τ ≤ min (κ/(2*d)) (1/(32*β))*‖a‖*r^2) :
    0 < ‖a‖ ∧ 2*τ/‖a‖ ≤ κ*r ∧ 8*β*τ ≤ ‖a‖*(r/2)^2 := by
  have ha : 0 < ‖a‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg _),mul_zero,zero_mul] at small
    exact ht.not_ge small
  have p (z : ℝ) (h : min (κ/(2*d)) (1/(32*β)) ≤ z) : τ ≤ z*‖a‖*r^2 :=
    small.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ha.le) (sq_nonneg _))
  refine ⟨ha,?_,?_⟩
  · have j := p _ (min_le_left _ _)
    field_simp at j
    have r' : r ≤ d := by linarith
    rw [div_le_iff₀ ha]
    apply le_of_mul_le_mul_left _ hd
    have t := mul_le_mul_of_nonneg_right r' (show 0 ≤ κ*‖a‖*r by positivity)
    linarith only [t,j]
  have j := p _ (min_le_right _ _)
  field_simp at j
  linarith only [j]

#print axioms thinner
#print axioms tube_oscillation
#print axioms return_tube
end Erdos657.Geometry.Grid
