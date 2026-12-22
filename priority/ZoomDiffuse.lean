import ZoomNet
import AtomScale

/-!
# A positive affine piece on an island with diffuse projections

First choose the mass threshold. At any prescribed tube width, a
finer scale may be used to test horizontal dispersion. The two radii
are only required to be small compared with the separation.
-/

noncomputable section
namespace Erdos657.Geometry.Zoom
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Derivative
open Erdos657.Geometry.Residues Erdos657.Geometry.Grid Erdos657.Geometry.Tube
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

theorem diffuse_tube (C I : ℕ) :
    ∃ D J : ℕ, ∀ η : ℝ, 0 < η → ∃ A n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ P U V : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → V ⊆ P → Disjoint U V → P.card ≤ I*U.card → P.card ≤ I*V.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1 ≠ 0 → s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ (o e : Plane K) (a b d τ : ℝ),
    0 < a → 0 < b → 0 < d → 0 < τ → τ ≤ η → 4*(a+b) ≤ d*τ →
    Disk X Y U o a → Disk X Y V e b →
    d+a+b ≤ ‖X e-X o‖ → d+a+b ≤ ‖Y e-Y o‖ →
    Sparse U (projection X Y o e) (a*(a+9*b)) J →
    Sparse U X (τ*a) A → MassTube U X Y (5*(η*a)) D := by
  let B := 16*I^8*C^2
  obtain ⟨J,n,pairs⟩ := isle_diffuse C I
  refine ⟨2*(4*B)^2,J,?_⟩
  intro η he
  obtain ⟨A,m,tubes⟩ := slow_tube (C*I) B η he
  refine ⟨A,n+I*m+1,?_⟩
  intro K P U V hn hp hd hu hv dis su sv σ s t h₁ h₂ X Y o e a b d τ ha hb hpos ht fine
    sm du dv dx dy proj sp
  have many := pairs K P U V (by omega) hp hd hu hv dis su sv σ s t o e a b d
    ha hb du dv dx dy proj
  have size : m ≤ U.card := by
    by_contra! bad
    have h := Nat.mul_le_mul_left I bad.le
    omega
  apply tubes K U size (sub_proper hp hu) (sub_distances hd hu su) σ s t h₁ h₂ a d
    (2*(a+b)) τ o ha hpos ht fine (by positivity) (by linarith only [sm])
    (fun x hx => (du _ hx).1) sp
  exact (Nat.pow_le_pow_left (card_le_card hu) 3).trans many

#print axioms diffuse_tube
end Erdos657.Geometry.Zoom
