import AdaptiveSigns
import AdaptiveBucketing

/-!
# Horizontal displacement on an anchored motion

Use the two split coordinates for a single edge to control the signs.
This keeps both displacements nearly constant on their full domains.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}


variable {S T : Finset (Quad K)} {op : Quad K → Turn K} {f : Plane K → Plane K}
  {q : Plane K → Plane K} {B W H : ℕ} {δ u τ : ℝ}
open Erdos657.Derivative
variable {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}

def pivot (A : Finset (Plane K)) (X : Plane K → ℂ) (f : Plane K → Plane K) (g : Turn K) :=
  if h : (sites A f g).Nonempty then X (target A f g h.choose) - X h.choose else 0

theorem tight_of_differences
    (h : ∀ x ∈ sites A f g, ∀ y ∈ sites A f g,
      ‖(X (target A f g y)-X (target A f g x))-(X y-X x)‖ ≤ 6*δ) :
    Tight A X δ f (pivot A X f) g := by
  intro y hy
  have ne : (sites A f g).Nonempty := ⟨y,hy⟩
  rw [pivot,dif_pos ne]
  rw [show X (target A f g y) - X y - (X (target A f g ne.choose) - X ne.choose) =
    (X (target A f g y)-X (target A f g ne.choose))-(X y-X ne.choose) by ring]
  exact h _ ne.choose_spec y hy

theorem tight_reverse (nz : s.1 ≠ 0)
    (osc : Osc A (horizontal σ s t) (vertical σ s t) δ)
    (unit : ‖(g.1 : ℂ)‖ = 1) (small : ‖reverse_coef σ s g-1‖ ≤ 1/4) :
    Tight A (horizontal σ s t) δ mirror (pivot A (horizontal σ s t) mirror) g := by
  apply tight_of_differences
  intro x hx y hy
  obtain ⟨a,b⟩ := reverse_coord σ s t nz unit (target_spec hx).2 (target_spec hy).2
  exact reverse_shift small a b
    (osc x (sites_sub _ _ _ hx) y (sites_sub _ _ _ hy))
    (osc _ (target_spec hx).1 _ (target_spec hy).1)

theorem tight_direct (osc : Osc A (horizontal σ s t) (vertical σ s t) δ)
    (unit : ‖(g.1 : ℂ)‖ = 1) (small : ‖σ g.1-1‖ ≤ 1/4) :
    Tight A (horizontal σ s t) δ id (pivot A (horizontal σ s t) id) g := by
  apply tight_of_differences
  intro x hx y hy
  have ax : Hit g x (target A id g x) := (target_spec hx).2
  have ay : Hit g y (target A id g y) := (target_spec hy).2
  have a := direct_horizontal σ s t ax ay
  have b : σ g.1 * (vertical σ s t (target A id g y)-vertical σ s t (target A id g x)) =
      vertical σ s t y-vertical σ s t x := by
    have e := congrArg σ (turn_mirror unit ay ax)
    simp only [mirror_sub,complexCode_sub,map_mul,map_sub] at e
    simp only [vertical,add_sub_add_right_eq_sub,← mul_sub]
    rw [← e]
    ring
  have plus : 1 ≤ 2 * ‖σ g.1+1‖ := by
    have e := norm_sub_le (σ g.1+1) (σ g.1-1)
    rw [show σ g.1+1-(σ g.1-1) = 2 by ring] at e
    norm_num at e
    linarith only [small,e]
  have sc := osc x (sites_sub _ _ _ hx) y (sites_sub _ _ _ hy)
  have tc := osc _ (target_spec hx).1 _ (target_spec hy).1
  rw [norm_sub_rev] at tc
  rw [a,← sub_one_mul,norm_mul]
  exact (tilt_bound plus b a sc tc).trans
    (mul_le_mul_of_nonneg_right (by norm_num) ((norm_nonneg _).trans sc))

set_option maxHeartbeats 700000 in
theorem anchor_signs (nz : s.1 ≠ 0) (pos : 0 < u) (thin : δ ≤ u)
    (osc : Osc A (horizontal σ s t) (vertical σ s t) δ)
    (hp : p ∈ aligned A (horizontal σ s t) u)
    (long : far (horizontal σ s t) (8*u) p) :
    ‖σ (spin p).1-1‖ ≤ 1/4 ∧ ‖reverse_coef σ s (revSpin p)-1‖ ≤ 1/4 := by
  let X := horizontal σ s t
  let Y := vertical σ s t
  have ne := distinct hp
  have c := aligned_sub hp
  have h : ‖(X p.2.2-X p.2.1)-(X p.1.1-X p.1.2)‖ ≤ u := by
    rw [show (X p.2.2-X p.2.1)-(X p.1.1-X p.1.2) =
      (X p.2.2-X p.1.1)-(X p.2.1-X p.1.2) by ring]
    exact (mem_filter.mp hp).2
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_product.mp (mem_filter.mp c).1).1
  constructor
  · have gap : 8*u ≤ ‖X p.1.1-X p.1.2‖ := by rw [norm_sub_rev]; exact long.1
    obtain ⟨a,b⟩ := spin_hits p ne
    apply le_of_mul_le_mul_right _ (show 0 < ‖X p.1.1-X p.1.2‖ by linarith)
    rw [← norm_mul,sub_mul,one_mul,← direct_horizontal σ s t b a]
    linarith only [h,gap,pos]
  obtain ⟨a,b⟩ := revSpin_hits p ne
  exact reverse_anchor pos long.2 h ((osc _ hy _ hx).trans thin)
    (reverse_coord σ s t nz (reverse_action.unit c ne) b a).1

#print axioms anchor_signs
#print axioms tight_direct
#print axioms tight_reverse
end Erdos657.Geometry.Grid
