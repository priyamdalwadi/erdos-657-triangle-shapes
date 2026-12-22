import GridTube

/-!
# A separated aligned edge controls the horizontal shear

Only one separated edge is needed for a direct motion. Its displacement
bound then holds uniformly on the entire population.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues
open Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)}
  {σ : complexField K →+* ℂ} {s t : Vec} {p : Quad K} {δ r d B : ℝ}

set_option maxHeartbeats 600000 in
theorem direct_anchor (osc : Osc P (horizontal σ s t) (vertical σ s t) δ)
    (box : ∀ x ∈ P, ‖horizontal σ s t x‖ ≤ B)
    (hd : 0 < d) (hr : 4*r ≤ d)
    (hp : p ∈ cycles P P) (ne : p.1.1 ≠ p.1.2)
    (close : Close (horizontal σ s t) r p)
    (apart : d ≤ ‖horizontal σ s t p.1.2 - horizontal σ s t p.1.1‖) :
    ‖σ (spin p).1-1‖ ≤ 1/4 ∧
    ∀ u ∈ P, ∀ v ∈ P,
      ‖σ (spin p).1-1‖ * ‖horizontal σ s t v-horizontal σ s t u‖ ≤ (10*B/d)*δ := by
  let X := horizontal σ s t
  let Y := vertical σ s t
  let m := σ (spin p).1
  obtain ⟨h,j⟩ := spin_hits p ne
  obtain ⟨l,b⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hx,hy⟩ := mem_product.mp l
  obtain ⟨hw,hz⟩ := mem_product.mp b
  have one : X p.2.1 - X p.2.2 = m * (X p.1.2-X p.1.1) :=
    direct_horizontal σ s t h j
  have two : m * (Y p.2.1 - Y p.2.2) = Y p.1.2 - Y p.1.1 := by
    have e := congrArg σ (turn_mirror (spin_unit hp ne) j h)
    simp only [mirror_sub,complexCode_sub,map_mul,map_sub] at e
    simp only [Y,m,vertical,add_sub_add_right_eq_sub,← mul_sub]
    rw [← e]
    ring
  have bound : ‖m-1‖ * d ≤ r := by
    refine (mul_le_mul_of_nonneg_left apart (norm_nonneg _)).trans ?_
    rw [← norm_mul]
    change ‖(m-1)*(X p.1.2-X p.1.1)‖ ≤ r
    rw [show (m-1)*(X p.1.2-X p.1.1) =
      -((X p.2.2-X p.1.1)-(X p.2.1-X p.1.2)) by linear_combination -one,norm_neg]
    exact close
  have sm : ‖m-1‖ ≤ 1/4 := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hr,bound]
  have plus : 1 ≤ 2 * ‖m+1‖ := by
    have e := norm_sub_le (m+1) (m-1)
    rw [show m+1-(m-1) = 2 by ring] at e
    norm_num at e
    linarith only [sm,e]
  have b' := tilt_bound plus two one (osc _ hx _ hy)
    (by rw [norm_sub_rev]; exact osc _ hz _ hw)
  have v : ‖m-1‖ * d ≤ 5 * δ := (mul_le_mul_of_nonneg_left apart (norm_nonneg _)).trans b'
  refine ⟨sm,?_⟩
  intro u hu w hw
  have h := (norm_sub_le _ _).trans (add_le_add (box w hw) (box u hu))
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg (m-1))).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right v ((norm_nonneg _).trans (box u hu))]

#print axioms direct_anchor
end Erdos657.Geometry.Grid
