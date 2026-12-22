import GeoTreeJoined
import GeoTreeLag

/-!
# Passing from approximate translations to exact order on occupied cuts

The scalar representatives can have different errors at different
terminal clusters. A source point with a distinct terminal partner
going to the same target parent has small error at the target scale.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι : Type} {P D : Finset ι} {W E : ι → ℝ} {R : ℕ → ι → ℝ}
  {L i : ℕ} {b : ι → ι} {x y : ι} {ε : ℝ}

structure Precision (P : Finset ι) (W E : ι → ℝ) (R : ℕ → ι → ℝ) (L : ℕ) : Prop where
  terminal : ∀ x ∈ P, 16 * E x ≤ R L x
  distinct : ∀ x ∈ P, ∀ y ∈ P, W y ≠ W x → 16 * E x ≤ |W y-W x|

def Shadow (D : Finset ι) (b : ι → ι) (W E : ι → ℝ) :=
  ∀ x ∈ D, ∀ y ∈ D,
    |(W (b y)-W (b x)) - (W y-W x)| ≤
      2*(E x + E y) + E (b x) + E (b y) + |W y-W x|/4

def resolved (P D : Finset ι) (b : ι → ι) (W : ι → ℝ) (R : ℕ → ι → ℝ) (L : ℕ) :=
  D \ lag D b (address P W R L) W

private theorem close_transfer {u v r ex ey tx ty : ℝ}
    (tiny : 4*|v| ≤ r) (left : 16*ex ≤ |u|) (right : 16*ey ≤ |u|)
    (l : 16*tx ≤ r) (h : 16*ty ≤ r)
    (near : |v-u| ≤ 2*(ex+ey)+tx+ty+|u|/4) : |u| ≤ r := by
  have tri := abs_sub_le u v 0
  rw [sub_zero,sub_zero,abs_sub_comm u v] at tri
  linarith only [tiny,left,right,l,h,near,tri,abs_nonneg v]

private theorem far_transfer {u v r ex ey tx ty : ℝ}
    (far : 4*r ≤ |v|) (hr : 0 < r)
    (left : 16*ex ≤ |v|) (right : 16*ey ≤ |v|)
    (l : 16*tx ≤ |v|) (h : 16*ty ≤ |v|)
    (near : |v-u| ≤ 2*(ex+ey)+tx+ty+|u|/4) :
    r < |u| ∧ (v < 0 ↔ u < 0) := by
  have tri := abs_sub_le v u 0
  rw [sub_zero,sub_zero] at tri
  have gap : r < |u| := by linarith only [far,hr,left,right,l,h,near,tri]
  refine ⟨gap,?_⟩
  have lft := le_abs_self (v-u)
  have rgt := neg_le_abs (v-u)
  constructor
  · intro nv
    by_contra! pu
    rw [abs_of_neg nv] at left right l h
    rw [abs_of_nonneg pu] at near
    linarith only [nv,pu,left,right,l,h,near,rgt]
  intro nu
  by_contra! pv
  rw [abs_of_nonneg pv] at left right l h
  rw [abs_of_neg nu] at near
  linarith only [nu,pv,left,right,l,h,near,lft]

theorem Precision.at_level (p : Precision P W E R L) (c : Cuts P W R L ε)
    (hi : i ≤ L) (hx : x ∈ P) : 16 * E x ≤ R i x :=
  (p.terminal x hx).trans (c.anti L le_rfl i hi x hx)

theorem Shadow.stay (h : Shadow D b W E) (p : Precision P W E R L) (c : Cuts P W R L ε)
    (sub : D ⊆ P) (tgt : ∀ x ∈ D, b x ∈ P)
    (hx : x ∈ D) (hy : y ∈ D) (hi : i ≤ L) (near : |W (b y)-W (b x)| ≤ R i (b x)) :
    |W y-W x| ≤ R i (b x) := by
  by_cases e : W y = W x
  · simpa [e] using (c.pos i hi _ (tgt x hx)).le
  have le := p.at_level c hi (tgt y hy)
  rw [c.same i hi _ (tgt x hx) _ (tgt y hy) near] at le
  have r := p.distinct y (sub hy) x (sub hx) (Ne.symm e)
  rw [abs_sub_comm] at r
  exact close_transfer (c.frame.tiny hi (tgt x hx) (tgt y hy) near)
    (p.distinct x (sub hx) y (sub hy) e) r (p.at_level c hi (tgt x hx)) le (h x hx y hy)

theorem Shadow.precise (h : Shadow D b W E) (p : Precision P W E R L) (c : Cuts P W R L ε)
    (sub : D ⊆ P) (tgt : ∀ x ∈ D, b x ∈ P)
    (hx : x ∈ resolved P D b W R L) : 16 * E x ≤ R L (b x) := by
  obtain ⟨xd,no⟩ := mem_sdiff.mp hx
  have bad : ¬ ∀ y ∈ D, address P W R L (b y) = address P W R L (b x) → W y = W x :=
    fun e => no (mem_filter.mpr ⟨xd,e⟩)
  push Not at bad
  obtain ⟨y,hy,e,ne⟩ := bad
  have near := (c.frame.tag le_rfl (tgt x xd) (tgt y hy)).mp e
  exact (p.distinct _ (sub xd) _ (sub hy) ne).trans (h.stay p c sub tgt xd hy le_rfl near)

theorem Shadow.move (h : Shadow D b W E) (p : Precision P W E R L) (c : Cuts P W R L ε)
    (sub : D ⊆ P) (tgt : ∀ x ∈ D, b x ∈ P)
    (hx : x ∈ resolved P D b W R L) (hy : y ∈ resolved P D b W R L)
    (hi : i ≤ L) (far : R i (b x) < |W (b y)-W (b x)|) :
    R i (b x) < |W y-W x| ∧ (W (b y) < W (b x) ↔ W y < W x) := by
  have xd := (mem_sdiff.mp hx).1
  have yd := (mem_sdiff.mp hy).1
  have bx := tgt x xd
  have by' := tgt y yd
  have u := c.pos i hi _ bx
  have l : 4 * R i (b x) ≤ |W (b y)-W (b x)| := by
    rcases c.gap i hi _ bx _ bx _ by' with e|e
    · linarith
    exact e
  have v : R i (b y) < |W (b y)-W (b x)| := by
    by_contra! le
    rw [abs_sub_comm] at le
    rw [c.same i hi _ by' _ bx le] at far
    exact far.not_ge (by rwa [abs_sub_comm])
  have t := far_transfer l u
    (((h.precise p c sub tgt hx).trans (c.anti L le_rfl i hi _ bx)).trans far.le)
    (((h.precise p c sub tgt hy).trans (c.anti L le_rfl i hi _ by')).trans v.le)
    ((p.at_level c hi bx).trans far.le) ((p.at_level c hi by').trans v.le)
    (h x xd y yd)
  simpa only [sub_neg] using t

#print axioms Shadow.move
end Erdos657.Geometry.Tree
