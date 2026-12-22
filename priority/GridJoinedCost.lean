import GridJoinedMiss

/-! # The arithmetic of the local population bands -/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {A a b m n : ℕ}

theorem rare_weight (ha : 0 < A) (hd : 2*A^2*m ≤ D)
    (small : D*a ≤ n^3) (scale : 2*A^2*m*b ≤ n) :
    ((a:ℝ) + b*(n:ℝ)^2)*m ≤ (1/(A:ℝ))^2 * (n:ℝ)^3 := by
  have h : A^2 * ((a+b*n^2)*m) ≤ n^3 := by
    have t := (Nat.mul_le_mul_right a hd).trans small
    have u := Nat.mul_le_mul_right (n^2) scale
    linarith only [t,u]
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul]
  apply (le_div_iff₀ (by positivity : 0 < (A:ℝ)^2)).mpr
  rw [mul_comm]
  exact_mod_cast h

theorem anchor_mass (count :
    P.card^3 ≤ 16*(M^2*C)*((double (H^2) (aligned P X r)).filter (far X d)).card)
    (ha : 0 < A) (bound : 64*(M^2*C) ≤ A) :
    4*(1/(A:ℝ))*(P.card:ℝ)^3 ≤
      ∑ g ∈ anchors P X r d H, ((sites P id g).card:ℝ)^2 := by
  have h : 4*P.card^3 ≤ A * ∑ g ∈ anchors P X r d H, (sites P id g).card^2 := by
    have low := count.trans (Nat.mul_le_mul_left _ anchor_weight)
    exact (Nat.mul_le_mul_left 4 low).trans (by
      rw [← mul_assoc,show 4*(16*(M^2*C)) = 64*(M^2*C) by ring]
      exact Nat.mul_le_mul_right _ bound)
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < A)).mpr
  rw [mul_comm _ (A:ℝ)]
  exact_mod_cast h

theorem cost_bands {m : ℕ} (ha : 0 < A) (hk : 0 < H) (h : m ≤ H) :
    1+(m:ℝ)/(H:ℝ) ≤ ((2*A:ℕ):ℝ)*(1/(A:ℝ)) := by
  have u : (m:ℝ)/H ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
  push_cast
  rw [mul_assoc,mul_one_div,div_self (by positivity : (A:ℝ) ≠ 0)]
  linarith

def System (P : Finset (Plane K)) (X : Plane K → ℂ) (L : ℝ) (A H : ℕ)
    (q : Fin (2*A) → Plane K → Plane K) (lo top : Fin (2*A) → ℕ) : Prop :=
  (∀ i j, i ≠ j → top i ≤ lo j ∨ top j ≤ lo i) ∧
  (∀ i, A*(P.image (q i)).card ≤ H) ∧
  (P.image (fun x i => q i x)).card ≤ H ∧
  (∀ i, 2*A^2*(P.image (q i)).card*lo i ≤ P.card) ∧
  ∀ i, ∀ x ∈ P, ∀ y ∈ P, q i x = q i y →
    (popBall P X x (2*L*‖X y-X x‖)).card ≤ top i

#print axioms rare_weight
#print axioms anchor_mass
end Erdos657.Geometry.Grid
