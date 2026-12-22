import BandDiffuse
import ZoomPiece

/-!
# The diffuse horizontal zoom of a separated island is impossible

The bounds on local mass are chosen successively before the radii.
Neither island is assumed to lie close to a graph in its own coordinates.
-/

noncomputable section
namespace Erdos657.Geometry.Bands
open Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}

variable {U V : Finset (Plane K)} {h τ : ℝ} {I : ℕ}

open Erdos657.Geometry.Zoom

set_option maxHeartbeats 1100000 in
theorem island_concentration (C I : ℕ) :
    ∃ F : ℕ, ∀ ρ : ℝ, 0 < ρ →
    ∃ L : ℕ, ∀ h : ℝ, 0 < h → 4*h ≤ ρ →
    ∃ J : ℕ, ∀ r : ℝ, 0 < r → 4*r ≤ ρ →
    ∃ A n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ K : Subfield ℝ, ∀ P U V : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → V ⊆ P → Disjoint U V → P.card ≤ I*U.card → P.card ≤ I*V.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1 ≠ 0 → s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ (o e : Plane K) (a b d τ : ℝ),
    0 < a → 0 < b → 0 < d → 0 < τ → τ ≤ η → 8*(a+b) ≤ d*τ →
    Disk X Y U o a → Disk X Y V e b →
    d+a+b ≤ ‖X e-X o‖ → d+a+b ≤ ‖Y e-Y o‖ →
    Sparse U X (ρ*a) F → Sparse U X (h*a) L → Sparse U X (r*a) J →
    ¬ Sparse U X (τ*a) A := by
  obtain ⟨D,f⟩ := island_tube C I
  obtain ⟨F,first⟩ := diffuse_exclusion (C*(I*D))
  refine ⟨D*F,?_⟩
  intro ρ hp
  obtain ⟨L,second⟩ := first 1 ρ (by norm_num) hp
  refine ⟨D*L,?_⟩
  intro h hh hs
  obtain ⟨J,m,third⟩ := second h hh hs
  refine ⟨D*J,?_⟩
  intro r hr rs
  obtain ⟨δ,pos,rule⟩ := third r hr rs
  obtain ⟨A,n,test⟩ := f (δ/5) (by positivity)
  refine ⟨A,n+I*D*m+1,δ/5,by positivity,?_⟩
  intro K P U V hn hp hd hu hv dis su sv σ s t h₁ h₂ X Y o e a b d τ ha hb hpos ht
    fine sm du dv dx dy sp sparse spread last
  have mass := test K P U V (by omega) hp hd hu hv dis su sv σ s t h₁ h₂ o e a b d τ
    ha hb hpos ht fine sm du dv dx dy last
  obtain ⟨T,sub,sz,s',t',nz,nz',box,tube,_,pass⟩ :=
    transfer h₁ h₂ ha (fun x hx => (du x hx).1) mass
  have size : P.card ≤ I*D*T.card := by rw [mul_assoc]; exact su.trans (Nat.mul_le_mul_left _ sz)
  have large : m ≤ T.card := by
    by_contra! bad
    by_cases e : I*D = 0
    · rw [e,zero_mul] at size
      omega
    have l := Nat.mul_lt_mul_of_pos_left bad (Nat.pos_of_ne_zero e)
    omega
  refine rule K T large (sub_proper hp (sub.trans hu)) (sub_distances hd (sub.trans hu) size)
    σ s' t' (mul_ne_zero nz nz') box (pass F ρ sp) (pass L h sparse) (pass J r spread) ?_
  intro x hx
  rw [one_mul,sub_zero]
  exact (tube x hx).trans_eq (by ring)

#print axioms island_concentration
end Erdos657.Geometry.Bands
