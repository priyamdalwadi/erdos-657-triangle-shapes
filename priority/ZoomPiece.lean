import ZoomIslands

/-!
# A rescaled sample for the diffuse graph estimate

The scale enforcing spread may be fixed ahead of the tube width.
The mass loss is independent of all three horizontal tests.
-/

noncomputable section
namespace Erdos657.Geometry.Zoom
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Derivative
open Erdos657.Geometry.Residues Erdos657.Geometry.Grid Erdos657.Geometry.Tube
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

theorem apart_of_sparse {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ} {ρ : ℝ}
    (sp : Sparse P X ρ 2) : Apart P X (4*ρ) 2 := by
  intro x hx
  let A := P.filter fun y => ‖X y-X x‖ ≤ 4*ρ
  let B := P.filter fun y => 4*ρ ≤ ‖X y-X x‖
  have sub : P ⊆ A ∪ B := by
    intro y hy
    rcases le_total ‖X y-X x‖ (4*ρ) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
  have sz := (card_le_card sub).trans (card_union_le _ _)
  have lo : 2*A.card ≤ P.card := sp x hx
  change P.card ≤ 2*B.card
  omega

theorem island_piece (C I : ℕ) :
    ∃ D : ℕ, ∀ η : ℝ, 0 < η → ∃ A n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ P U V : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → V ⊆ P → Disjoint U V → P.card ≤ I*U.card → P.card ≤ I*V.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1 ≠ 0 → s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ (o e : Plane K) (a b d τ ρ δ : ℝ) (H : ℕ),
    0 < a → 0 < b → 0 < d → 0 < τ → τ ≤ η → 8*(a+b) ≤ d*τ →
    Disk X Y U o a → Disk X Y V e b →
    d+a+b ≤ ‖X e-X o‖ → d+a+b ≤ ‖Y e-Y o‖ →
    Sparse U X (τ*a) A → Sparse U X (ρ*a) (D*H) → Sparse U X (δ*a) (D*2) →
    ∃ T ⊆ U, U.card ≤ D*T.card ∧ ∃ s' t' : Vec, s'.1 ≠ 0 ∧ s'.2 ≠ 0 ∧
      (∀ x ∈ T, ‖horizontal σ s' t' x‖ ≤ 1) ∧
      (∀ x ∈ T, ‖vertical σ s' t' x-horizontal σ s' t' x‖ ≤ 5*η) ∧
      Osc T (horizontal σ s' t') (vertical σ s' t') (10*η) ∧
      Sparse T (horizontal σ s' t') ρ H ∧ Apart T (horizontal σ s' t') (4*δ) 2 := by
  obtain ⟨D,f⟩ := island_tube C I
  refine ⟨D,?_⟩
  intro η he
  obtain ⟨A,n,test⟩ := f η he
  refine ⟨A,n,?_⟩
  intro K P U V hn hp hd hu hv dis su sv σ s t h₁ h₂ X Y o e a b d τ ρ δ H ha hb hpos ht
    fine sm du dv dx dy sp sparse spread
  have mass := test K P U V hn hp hd hu hv dis su sv σ s t h₁ h₂ o e a b d τ
    ha hb hpos ht fine sm du dv dx dy sp
  obtain ⟨T,sub,sz,s',t',nz,nz',box,tube,osc,pass⟩ :=
    transfer h₁ h₂ ha (fun x hx => (du x hx).1) mass
  exact ⟨T,sub,sz,s',t',nz,nz',box,tube,osc,pass H ρ sparse,apart_of_sparse (pass 2 δ spread)⟩

#print axioms island_piece
end Erdos657.Geometry.Zoom
