import AlphaFew

/-!
# Four shifted meshes for approximate equality of complex displacements
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C N J W : ℕ}
  {S : Finset (Quad K)} {X : Plane K → ℂ} {r : ℝ}

def line (b : Bool) (x : ℝ) : ℤ := (⌊x⌋ + if b then 1 else 0) / 2

theorem line_close {x y : ℝ} (h : |x-y| ≤ 1) : ∃ b, line b x = line b y := by
  have e : ⌊x⌋ ≤ ⌊y⌋ + 1 := by
    have u : x ≤ y+1 := by linarith [(abs_le.mp h).2]
    simpa only [Int.floor_add_one] using Int.floor_mono u
  have f : ⌊y⌋ ≤ ⌊x⌋ + 1 := by
    have u : y ≤ x+1 := by linarith [(abs_le.mp h).1]
    simpa only [Int.floor_add_one] using Int.floor_mono u
  by_cases hh : line false x = line false y
  · exact ⟨false,hh⟩
  refine ⟨true,?_⟩
  simp only [line,Bool.false_eq_true,if_false,add_zero,if_true] at hh ⊢
  omega

theorem line_diam {x y : ℝ} {b : Bool} (h : line b x = line b y) : |x-y| ≤ 2 := by
  unfold line at h
  have e : ⌊x⌋ ≤ ⌊y⌋ + 1 := by omega
  have f : ⌊y⌋ ≤ ⌊x⌋ + 1 := by omega
  have u : (⌊x⌋ : ℝ) ≤ ⌊y⌋ + 1 := by exact_mod_cast e
  have v : (⌊y⌋ : ℝ) ≤ ⌊x⌋ + 1 := by exact_mod_cast f
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x,Int.floor_le y,
    Int.lt_floor_add_one x,Int.lt_floor_add_one y]

abbrev Offset := Bool × Bool

def mesh (r : ℝ) (b : Offset) (z : ℂ) : ℤ × ℤ :=
  (line b.1 (z.re/r),line b.2 (z.im/r))

theorem mesh_close {z w : ℂ} (hr : 0 < r) (h : ‖z-w‖ ≤ r) :
    ∃ b, mesh r b z = mesh r b w := by
  have le {x y : ℝ} (a : |x-y| ≤ r) : |x/r-y/r| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_pos hr,div_le_one hr]
    exact a
  obtain ⟨u,hu⟩ := line_close (le (x := z.re) (y := w.re) ((Complex.abs_re_le_norm _).trans h))
  obtain ⟨v,hv⟩ := line_close (le (x := z.im) (y := w.im) ((Complex.abs_im_le_norm _).trans h))
  exact ⟨(u,v),Prod.ext hu hv⟩

theorem mesh_diam {z w : ℂ} {b : Offset} (hr : 0 < r) (h : mesh r b z = mesh r b w) :
    ‖z-w‖ ≤ 4*r := by
  have le {x y : ℝ} {i : Bool} (a : line i (x/r) = line i (y/r)) : |x-y| ≤ 2*r := by
    have d := line_diam a
    rwa [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr] at d
  have e := le (x := z.re) (y := w.re) (i := b.1) (congrArg Prod.fst h)
  have f := le (x := z.im) (y := w.im) (i := b.2) (congrArg Prod.snd h)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  linarith

#print axioms mesh_close
#print axioms mesh_diam
end Erdos657.Geometry.Tube
