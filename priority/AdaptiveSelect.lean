import AdaptiveShifts

/-!
# Selecting a pair of motions for the line estimate

An abundant collection of eligible, regular comparisons yields a pair
of opposite orientations sharing many source and target labels.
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

variable {F : ℕ}

set_option maxHeartbeats 1200000 in
theorem choose_motions (net : Net P (horizontal σ s t) R η q) (rad : Radii P (horizontal σ s t) m r R)
    (hη : 0 < η) (small : η ≤ 1/32) (pack : PackingLimit (1/4) B)
    (pos : 0 < δ) (fine : 54*δ ≤ η*r) (thin : δ ≤ u) (nz : s.1 ≠ 0)
    (ne : A.Nonempty) (ap : A ⊆ P) (hp : Proper A)
    (osc : Osc A (horizontal σ s t) (vertical σ s t) δ)
    (many : A.card^3 ≤ F*((regular A (horizontal σ s t) u q C H).filter fun p =>
      far (horizontal σ s t) (8*u) p ∧ R p.1.1 ≤ R p.2.2).card) :
    ∃ g h : Turn K, ‖(g.1 : ℂ)‖ = 1 ∧ ‖(h.1 : ℂ)‖ = 1 ∧
      ‖σ g.1-1‖ ≤ 1/4 ∧ ‖reverse_coef σ s h-1‖ ≤ 1/4 ∧
      Good A id q (128*C) H g ∧ Good A mirror q (128*C) H h ∧
      (sites A id g).card ≤ divisor F (128*C) B*(shared A q g h).card := by
  let X := horizontal σ s t
  let S := (regular A X u q C H).filter fun p => far X (8*u) p ∧ R p.1.1 ≤ R p.2.2
  have sub : S ⊆ aligned A X u :=
    (filter_subset _ _).trans ((filter_subset _ _).trans sdiff_subset)
  have ok (p) (h : p ∈ S) := (mem_filter.mp h).2.2
  have dir (g : Turn K) (hg : g ∈ S.image spin) :
      ‖(g.1 : ℂ)‖ = 1 ∧ ‖σ g.1-1‖ ≤ 1/4 ∧ Good A id q (128*C) H g := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨a,b,_⟩ := mem_filter.mp hp
    exact ⟨direct_action.unit (aligned_sub (sub hp)) (distinct (sub hp)),
      (anchor_signs nz (pos.trans_le thin) thin osc (sub hp) b).1,(mem_filter.mp a).2.1⟩
  have rev (g : Turn K) (hg : g ∈ S.image revSpin) :
      ‖(g.1 : ℂ)‖ = 1 ∧ ‖reverse_coef σ s g-1‖ ≤ 1/4 ∧ Good A mirror q (128*C) H g := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨a,b,_⟩ := mem_filter.mp hp
    exact ⟨reverse_action.unit (aligned_sub (sub hp)) (distinct (sub hp)),
      (anchor_signs nz (pos.trans_le thin) thin osc (sub hp) b).2,(mem_filter.mp a).2.2⟩
  obtain ⟨g,hg,h,hh,d⟩ := many_shared (w := pivot A X id) (z := pivot A X mirror)
    (W := 128*C) (H := H) net rad hη small pack pos fine ne ap hp sub many ok
    (fun g hg => tight_direct osc (dir g hg).1 (dir g hg).2.1)
    (fun g hg => tight_reverse nz osc (rev g hg).1 (rev g hg).2.1)
    (fun g hg => (rev g hg).2.2)
  exact ⟨g,h,(dir g hg).1,(rev h hh).1,(dir g hg).2.1,(rev h hh).2.1,
    (dir g hg).2.2,(rev h hh).2.2,d⟩

set_option maxHeartbeats 1200000 in
theorem line_of_regular (net : Net P (horizontal σ s t) R η q) (rad : Radii P (horizontal σ s t) m r R)
    (hη : 0 < η) (small : η ≤ 1/32) (pack : PackingLimit (1/4) B)
    (pos : 0 < δ) (fine : 54*δ ≤ η*r) (thin : δ ≤ u) (nz : s.1*s.2 ≠ 0)
    (ne : A.Nonempty) (ap : A ⊆ P) (hp : Proper A)
    (osc : Osc A (horizontal σ s t) (vertical σ s t) δ)
    (size : (128*C)*m ≤ A.card) (hc : 0 < C) (width : FiberWidth A (transverse σ s t) q τ)
    (many : A.card^3 ≤ F*((regular A (horizontal σ s t) u q C H).filter fun p =>
      far (horizontal σ s t) (8*u) p ∧ R p.1.1 ≤ R p.2.2).card) :
    ∃ b d : ℂ, A.card ≤ (divisor F (128*C) B)^2*(128*C)*
      (nearLine A (horizontal σ s t) (transverse σ s t) b d (6*τ+192*η*δ)).card := by
  obtain ⟨g,h,ug,uh,ng,nh,dg,dh,cnt⟩ := choose_motions net rad hη small pack
    pos fine thin (left_ne_zero_of_mul nz) ne ap hp osc many
  obtain ⟨d,gd⟩ := direct_height σ s t A ug
  obtain ⟨e,he⟩ := reverse_height σ s t A uh nz
  obtain ⟨a,b,gap⟩ := height_signs ng nh
  let D := divisor F (128*C) B
  have positive : 0 < (D : ℝ) := Nat.cast_pos.mpr (divisor_pos _ _ _)
  have many' : (D : ℝ)⁻¹ * (sites A id g).card ≤ (shared A q g h).card := by
    rw [inv_mul_le_iff₀ positive]
    exact_mod_cast cnt
  have o (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      ‖transverse σ s t y-transverse σ s t x‖ ≤ δ := by
    unfold transverse
    rw [show (vertical σ s t y-horizontal σ s t y)-(vertical σ s t x-horizontal σ s t x) =
      (vertical σ s t y-vertical σ s t x)-(horizontal σ s t y-horizontal σ s t x) by ring]
    exact osc _ hx _ hy
  have line := shared_line net rad hη small ap size (by positivity) o width
    (sites_sub A id g) (fun _ hx => (target_spec hx).1) gd dg.2 a
    (sites_sub A mirror h) (fun _ hx => (target_spec hx).1) he dh.2 b gap
    (card_pos.mp (lt_of_le_of_lt (Nat.zero_le H) dg.1)) (by positivity : 0 ≤ (D:ℝ)⁻¹) many'
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),← mul_assoc] at line
  exact ⟨_,_,by exact_mod_cast line⟩

#print axioms line_of_regular
end Erdos657.Geometry.Grid
