import AdaptiveNormalize

/-!
# A uniform improvement for a diffuse affine tube

A positive proportion of the original population fits in a new tube
with arbitrarily small relative width. The proportion is uniform in
the box, the scale of separation and the requested improvement.
-/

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

set_option maxHeartbeats 1300000 in
theorem diffuse_tube (C M : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ B d ε : ℝ, 0 < B → 0 < d → 0 < ε →
    ∃ J n : ℕ, ∃ κ : ℝ, 0 < κ ∧
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ r τ : ℝ, 0 < r → 4*r ≤ d → 0 < τ →
    (∀ x ∈ P, ‖X x‖ ≤ B) → Apart P X d M → Sparse P X r J →
    ∀ a b : ℂ, τ ≤ κ*‖a‖*r^2 → Tube.Tube P X Y a b τ →
    ∃ c e : ℂ, P.card ≤ D*(nearLine P X Y c e (ε*τ)).card := by
  obtain ⟨D,hD,line⟩ := line_patch C M
  refine ⟨D,hD,?_⟩
  intro B d ε hb hd he
  obtain ⟨J,n,κ,hk,test⟩ := line B d (ε/2) hb hd (by positivity)
  refine ⟨J,n,min (κ/(2*d)) (1/(32*B)),by positivity,?_⟩
  intro K P hn hp hd' σ s t nz X Y r τ hr gap ht box ap sp a b small thin
  obtain ⟨ha,sh,cost⟩ := thinner hb hd hk hr gap ht small
  have sq : ApproxSquare P X (r/2) := by
    apply approx_square box thin _ ha cost
    intro x _ y _ z _ w _ h
    unfold X Y
    rw [embedded_product,embedded_product,h]
  have osc := tube_oscillation ha thin
  have nz' : (normalize_y a s).1 * (normalize_y a s).2 ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul nz)
      (div_ne_zero (right_ne_zero_of_mul nz) (norm_pos_iff.mp ha))
  obtain ⟨c,e,count⟩ := test K P hn hp hd' σ (normalize_y a s) (normalize_y a t) nz'
    r (2*τ/‖a‖) hr gap (by positivity) sh box ap sp sq osc
  exact ⟨a*(1+c),a*e,count.trans (Nat.mul_le_mul_left _ (card_le_card
    (return_tube (σ := σ) (s := s) (t := t) (ε := ε) (τ := τ) (c := c) (e := e) ha)))⟩

#print axioms diffuse_tube
end Erdos657.Geometry.Grid
