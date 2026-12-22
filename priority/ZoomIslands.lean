import ZoomDiffuse
import ZoomTransfer

/-!
# A diffuse horizontal zoom of one island forces a line

If the polarized projection concentrates, its level set already
provides the desired line. Thus the sole dispersion hypothesis is
on the first coordinate. The tube mass is uniform in both radii and
in the tolerance.
-/

noncomputable section
namespace Erdos657.Geometry.Zoom
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Derivative
open Erdos657.Geometry.Residues Erdos657.Geometry.Grid Erdos657.Geometry.Tube
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {U : Finset (Plane K)} {X Y : Plane K → ℂ}
  {J D : ℕ} {a b d η τ : ℝ} {o e : Plane K}

theorem projection_line (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (ht : 0 < τ) (fine : τ ≤ η) (small : 8*(a+b) ≤ d*τ)
    (dx : d+a+b ≤ ‖X e-X o‖) (dy : d+a+b ≤ ‖Y e-Y o‖)
    (crowded : ¬ Sparse U (projection X Y o e) (a*(a+9*b)) J) :
    MassTube U X Y (5*(η*a)) J := by
  unfold Sparse at crowded
  push Not at crowded
  obtain ⟨x,_,size⟩ := crowded
  have nx : 0 < ‖X e-X o‖ := by linarith
  have ny : 0 < ‖Y e-Y o‖ := by linarith
  have nz := norm_pos_iff.mp nx
  let c := -(Y e-Y o)/(X e-X o)
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr (norm_pos_iff.mp ny)) nz
  have eq : c*(X e-X o) = -(Y e-Y o) := div_mul_cancel₀ _ nz
  have nc : ‖c‖*‖X e-X o‖ = ‖Y e-Y o‖ := by rw [← norm_mul,eq,norm_neg]
  refine ⟨c,Y x-c*X x,hc,size.le.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro y hy
  obtain ⟨hy,w⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hy,?_⟩
  have id : (Y y-(c*X y+(Y x-c*X x)))*(X e-X o) =
      projection X Y o e y - projection X Y o e x := by
    unfold projection
    linear_combination (X x-X y)*eq
  apply le_of_mul_le_mul_right _ nx
  rw [← norm_mul,id,mul_right_comm ‖c‖,nc]
  have u : d*τ ≤ ‖Y e-Y o‖*η :=
    mul_le_mul (by linarith only [dy,ha,hb]) fine ht.le ny.le
  refine w.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (small.trans u) ha.le,
    sq_nonneg a,mul_pos ha hb]

theorem mass_mono {r : ℝ} (h : MassTube U X Y r D) (le : D ≤ J) : MassTube U X Y r J := by
  obtain ⟨c,z,nz,sz⟩ := h
  exact ⟨c,z,nz,sz.trans (Nat.mul_le_mul_right _ le)⟩

theorem island_tube (C I : ℕ) :
    ∃ D : ℕ, ∀ η : ℝ, 0 < η → ∃ A n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ P U V : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → V ⊆ P → Disjoint U V → P.card ≤ I*U.card → P.card ≤ I*V.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1 ≠ 0 → s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ (o e : Plane K) (a b d τ : ℝ),
    0 < a → 0 < b → 0 < d → 0 < τ → τ ≤ η → 8*(a+b) ≤ d*τ →
    Disk X Y U o a → Disk X Y V e b →
    d+a+b ≤ ‖X e-X o‖ → d+a+b ≤ ‖Y e-Y o‖ →
    Sparse U X (τ*a) A → MassTube U X Y (5*(η*a)) D := by
  obtain ⟨D,J,f⟩ := diffuse_tube C I
  refine ⟨D+J,?_⟩
  intro η he
  obtain ⟨A,n,test⟩ := f η he
  refine ⟨A,n,?_⟩
  intro K P U V hn hp hd hu hv dis su sv σ s t h₁ h₂ X Y o e a b d τ ha hb hpos ht fine
    sm du dv dx dy sp
  by_cases proj : Sparse U (projection X Y o e) (a*(a+9*b)) J
  · exact mass_mono (test K P U V hn hp hd hu hv dis su sv σ s t h₁ h₂ o e a b d τ
      ha hb hpos ht fine (by linarith) du dv dx dy proj sp) (Nat.le_add_right _ _)
  exact mass_mono (projection_line ha hb hpos ht fine sm dx dy proj) (Nat.le_add_left _ _)

#print axioms island_tube
#print axioms transfer
end Erdos657.Geometry.Zoom
