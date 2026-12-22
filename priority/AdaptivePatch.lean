import AdaptiveLine

/-!
# From a shared pair of labels to a line on a cell

A direct motion and a reversing representative that use the same
source and target labels force the line estimate on the whole source
cell. The last estimate transfers relative match count to population.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}

variable {q : Plane K → Plane K} {W : ℕ} {Z : Plane K → ℂ}
  {δ τ : ℝ} {E : Finset (Plane K)} {f g : Plane K → Plane K}
  {b c d b' c' d' : ℂ}

def commonCells (D E : Finset (Plane K)) (q : Plane K → Plane K)
    (f g : Plane K → Plane K) (s : Plane K) : Prop :=
  ∃ x ∈ D, ∃ y ∈ E, q x = s ∧ q y = s ∧ q (g y) = q (f x)

def nearLine (A : Finset (Plane K)) (X Z : Plane K → ℂ) (b d : ℂ) (u : ℝ) :=
  A.filter fun x => ‖Z x-b*X x-d‖ ≤ u

theorem cell_line (net : Net P X R η q) (h : Radii P X m r R)
    (hη : 0 < η) (small : η ≤ 1/32) (ap : A ⊆ P)
    (size : W*m ≤ A.card) (hw : 0 < W)
    (osc : ∀ x ∈ A, ∀ y ∈ A, ‖Z y-Z x‖ ≤ δ)
    (wide : FiberWidth A Z q τ)
    (sub : D ⊆ A) (tgt : ∀ x ∈ D, f x ∈ A) (law : HeightLaw D X Z f b c d)
    (good : cost A q D ≤ W * (D.card : ℝ)^2) (hc : ‖c‖ ≤ 2)
    (sub' : E ⊆ A) (tgt' : ∀ x ∈ E, g x ∈ A) (law' : HeightLaw E X Z g b' c' d')
    (good' : cost A q E ≤ W * (E.card : ℝ)^2) (hc' : ‖c'‖ ≤ 2)
    (gap : 1 ≤ ‖c-c'‖) :
    (A.filter fun x => commonCells D E q f g (q x)) ⊆
      nearLine A X Z ((b'-b)/(c-c')) ((d'-d)/(c-c')) (6*τ + 192*η*δ) := by
  intro u hu
  obtain ⟨hu,x,hx,y,hy,ex,ey,e⟩ := mem_filter.mp hu
  have a := law.transfer net h hη small ap sub good size hw osc tgt hc wide
    hx hu (tgt x hx) ex rfl
  have a' := law'.transfer net h hη small ap sub' good' size hw osc tgt' hc' wide
    hy hu (tgt x hx) ey e
  refine mem_filter.mpr ⟨hu,subtract_height (z := b*X u+c*Z u+d) rfl ?_ gap⟩
  rw [norm_sub_rev] at a
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Z (f x)) _).trans
    ((add_le_add a a').trans_eq (by ring))

theorem shared_line (net : Net P X R η q) (h : Radii P X m r R)
    (hη : 0 < η) (small : η ≤ 1/32) (ap : A ⊆ P)
    (size : W*m ≤ A.card) (hw : 0 < W)
    (osc : ∀ x ∈ A, ∀ y ∈ A, ‖Z y-Z x‖ ≤ δ)
    (wide : FiberWidth A Z q τ)
    (sub : D ⊆ A) (tgt : ∀ x ∈ D, f x ∈ A) (law : HeightLaw D X Z f b c d)
    (good : cost A q D ≤ W * (D.card : ℝ)^2) (hc : ‖c‖ ≤ 2)
    (sub' : E ⊆ A) (tgt' : ∀ x ∈ E, g x ∈ A) (law' : HeightLaw E X Z g b' c' d')
    (good' : cost A q E ≤ W * (E.card : ℝ)^2) (hc' : ‖c'‖ ≤ 2)
    (gap : 1 ≤ ‖c-c'‖) (ne : D.Nonempty) {ρ : ℝ} (hr : 0 ≤ ρ)
    (many : ρ * D.card ≤
      ((D.filter fun x => ∃ y ∈ E, q y = q x ∧ q (g y) = q (f x)).card : ℝ)) :
    ρ^2 * A.card ≤ (W : ℝ) *
      (nearLine A X Z ((b'-b)/(c-c')) ((d'-d)/(c-c')) (6*τ + 192*η*δ)).card := by
  have support := cell_line net h hη small ap size hw osc wide sub tgt law good hc
    sub' tgt' law' good' hc' gap
  refine le_trans (support_density sub q (commonCells D E q f g) ne hr good ?_)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card support)) (Nat.cast_nonneg _))
  refine many.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x hx
  obtain ⟨hx,y,hy,e,e'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,x,hx,y,hy,rfl,e,e'⟩

#print axioms shared_line

end Erdos657.Geometry.Grid
