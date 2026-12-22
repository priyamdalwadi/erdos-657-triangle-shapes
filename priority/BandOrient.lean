import BandSide

/-! # Orientation of a crossing with small horizontal error -/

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


theorem aligned_cross (ap : ApproxSquare P X r) (hr : 0 < r) (hd : 4*r ≤ d)
    (hu : U ⊆ P) (hv : V ⊆ P) (small : SmallDisk X U d) (small' : SmallDisk X V d)
    (sep : ∀ x ∈ U, ∀ y ∈ V, 3*d ≤ ‖X y-X x‖) (dis : Disjoint U V)
    (hp : p ∈ twinPairs U V) : Close X r p := by
  obtain ⟨hx,hy,hz,hw,_⟩ := twinPairs_mem hp
  have co : p ∈ couples P.offDiag := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_offDiag.mpr ⟨hu hx,hv hy,?_⟩,
      mem_offDiag.mpr ⟨hv hw,hu hz,?_⟩⟩,(mem_filter.mp (twinPairs_sub hu hv hp)).2⟩
    · exact fun e => disjoint_left.mp dis (e ▸ hx) hy
    exact fun e => disjoint_left.mp dis hz (e ▸ hw)
  rcases choose_order ap hr co with l|l
  · exact l
  change ‖(X p.2.1-X p.1.1)-(X p.2.2-X p.1.2)‖ ≤ r at l
  have a := norm_sub_le (X p.2.1-X p.1.2) (X p.2.2-X p.1.1)
  have f := norm_sub_le ((X p.2.1-X p.1.1)-(X p.2.2-X p.1.2))
    ((X p.2.1-X p.1.2)-(X p.2.2-X p.1.1))
  rw [show (X p.2.1-X p.1.1-(X p.2.2-X p.1.2))-
      (X p.2.1-X p.1.2-(X p.2.2-X p.1.1)) = 2*(X p.1.2-X p.1.1) by ring,
      norm_mul] at f
  norm_num at f
  exfalso
  linarith only [f,a,l,hr,hd,small _ hx _ hz,small' _ hy _ hw,sep _ hx _ hy]

theorem near_cross (nz : s.1*s.2 ≠ 0) (hr : 0 < r) (hd : 4*r ≤ d)
    (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V)
    (osc : Osc P (horizontal σ s t) (vertical σ s t) r)
    (sep : ∀ x ∈ U, ∀ y ∈ V, 3*d ≤ ‖horizontal σ s t y-horizontal σ s t x‖)
    (hp : p ∈ twinPairs U V) (close : Close (horizontal σ s t) r p) :
    ‖reverse_coef σ s (revSpin p)-1‖ ≤ 1/4 := by
  obtain ⟨hx,hy,hz,hw,_⟩ := twinPairs_mem hp
  have ne : p.1.1 ≠ p.1.2 := fun e => disjoint_left.mp dis (e ▸ hx) hy
  obtain ⟨a,b⟩ := revSpin_hits p ne
  have unit := revSpin_unit (twinPairs_sub hu hv hp) ne
  have hit := (reverse_coord σ s t (left_ne_zero_of_mul nz) unit a b).2
  let X := horizontal σ s t
  have nr : ‖(X p.1.2-X p.1.1)-(X p.2.1-X p.2.2)‖ ≤ r := by
    rw [show (X p.1.2-X p.1.1)-(X p.2.1-X p.2.2) =
      (X p.2.2-X p.1.1)-(X p.2.1-X p.1.2) by ring]
    exact close
  exact reverse_anchor hr (by linarith only [hd,hr,sep _ hx _ hy]) nr
    (osc _ (hu hz) _ (hv hw)) hit.symm

#print axioms aligned_cross
#print axioms near_cross
end Erdos657.Geometry.Bands
