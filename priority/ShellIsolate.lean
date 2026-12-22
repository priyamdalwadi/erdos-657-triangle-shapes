import ShellRing

/-! # A separated split with loss proportional to the selected child -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


variable {f : ℕ → ℝ}

theorem isolated (C I D : ℕ) (hf : ∀ j, 1 ≤ f j) :
    ∃ N n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      let X := horizontal σ s t
      let Y := vertical σ s t
      ∃ J ≤ N, ∃ x ∈ U, ∃ r : ℝ, 0 < r ∧
        P.card ≤ J*(ball X Y U x r).card ∧
        5*(ball X Y U x (f J*r)).card ≤ 4*U.card ∧
        D*(ball X Y U x (f J*r)).card ≤ (D+1)*(ball X Y U x r).card := by
  let g (j) := scale (f j) 1 (D*j+1)
  have hg (j) : 0 < g j := by
    have pos : 0 < f j := lt_of_lt_of_le zero_lt_one (hf j)
    unfold g scale
    positivity
  obtain ⟨N,n,η,hη,rule⟩ := satellite C I hg
  refine ⟨N,n,η,hη,?_⟩
  intro K P U V σ s t o e a b d w X Y
  obtain ⟨J,hJ,x,hx,r,hr,mass,limit⟩ := rule w
  rw [show g J*r = scale (f J) r (D*J+1) by unfold g scale; ring] at mass
  obtain ⟨ρ,hρ,le,hm,cost⟩ := choose_ring (hf J) hr D mass w.left
  exact ⟨J,hJ,x,hx,ρ,hρ,hm,(Nat.mul_le_mul_left _ (card_le_card
    (ball_mono le))).trans limit,cost⟩

#print axioms isolated
end Erdos657.Geometry.Shells
