import GeoTreeTail

/-!
# Projecting complex island centers

The distortion parameter applies to the finite alphabet of centers.
The motions only have to be close to translations on the actual points.
No separation is required between two points in the same terminal cell.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι : Type} {P D : Finset ι} {X Z : ι → ℂ} {ω : ℂ} {A η ε : ℝ}
  {R : ℕ → ι → ℝ} {L i : ℕ} {b : ι → ι} {x y : ι}

def project (ω : ℂ) (Z : ι → ℂ) (x : ι) := (ω*Z x).re

def separated (P : Finset ι) (Z : ι → ℂ) (ω : ℂ) (A : ℝ) :=
  ∀ x ∈ P, ∀ y ∈ P, ‖Z y-Z x‖ ≤ A * |project ω Z y-project ω Z x|

def roundError (X Z : ι → ℂ) (x : ι) := ‖X x-Z x‖

theorem projected_gap (h : ‖ω‖ ≤ 1) (Z : ι → ℂ) (x y : ι) :
    |project ω Z y-project ω Z x| ≤ ‖Z y-Z x‖ := by
  unfold project
  rw [← Complex.sub_re,← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h

theorem gap_error (X Z : ι → ℂ) (x y : ι) :
    ‖(X y-X x)-(Z y-Z x)‖ ≤ roundError X Z x + roundError X Z y := by
  rw [show (X y-X x)-(Z y-Z x) = (X y-Z y)-(X x-Z x) by ring,add_comm]
  exact norm_sub_le _ _

theorem near_shadow (sub : D ⊆ P)
    (unit : ‖ω‖ ≤ 1) (sep : separated P Z ω A) (pos : 0 ≤ η) (one : η ≤ 1)
    (fine : η*A ≤ 1/4)
    (near : ∀ x ∈ D, ∀ y ∈ D, ‖(X (b y)-X (b x)) - (X y-X x)‖ ≤ η*‖X y-X x‖) :
    Shadow D b (project ω Z) (roundError X Z) := by
  intro x hx y hy
  let S := X y - X x
  let T := X (b y)-X (b x)
  let U := Z y - Z x
  let V := Z (b y)-Z (b x)
  let d := |project ω Z y-project ω Z x|
  let e := roundError X Z x + roundError X Z y
  have ps : ‖S - U‖ ≤ e := gap_error _ _ _ _
  have pt : ‖V - T‖ ≤ roundError X Z (b x) + roundError X Z (b y) := by
    rw [norm_sub_rev]
    exact gap_error _ _ _ _
  have m : ‖S‖ ≤ e + A*d := by
    have t := (norm_add_le _ _).trans (add_le_add ps (sep x (sub hx) y (sub hy)))
    change ‖S-U+U‖ ≤ _ at t
    rwa [sub_add_cancel] at t
  have n : ‖T-S‖ ≤ e + d/4 := by
    refine (near _ hx _ hy).trans ((mul_le_mul_of_nonneg_left m pos).trans ?_)
    rw [mul_add,← mul_assoc]
    have nn : 0 ≤ e := (norm_nonneg _).trans ps
    exact add_le_add (mul_le_of_le_one_left nn one)
      ((mul_le_mul_of_nonneg_right fine (abs_nonneg _)).trans_eq (by unfold d; ring))
  have l : |(project ω Z (b y)-project ω Z (b x)) - (project ω Z y-project ω Z x)| ≤
      ‖V-U‖ := by
    unfold project
    rw [← Complex.sub_re,← Complex.sub_re,← Complex.sub_re,← mul_sub,← mul_sub,← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) unit
  have e1 := (norm_add_le _ _).trans (add_le_add pt n)
  have e2 := (norm_add_le _ _).trans (add_le_add e1 ps)
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at e2
  exact l.trans (e2.trans_eq (by unfold d e; ring))

def disk (P : Finset ι) (Z : ι → ℂ) (r : ℝ) (x : ι) :=
  P.filter fun y => ‖Z y-Z x‖ ≤ r

structure MetricCuts (P : Finset ι) (Z : ι → ℂ) (R : ℕ → ι → ℝ)
    (L : ℕ) (ε A : ℝ) : Prop where
  pos : ∀ i ≤ L, ∀ x ∈ P, 0 < R i x
  anti : ∀ i ≤ L, ∀ j ≤ i, ∀ x ∈ P, R i x ≤ R j x
  same : ∀ i ≤ L, ∀ x ∈ P, ∀ y ∈ P, ‖Z y-Z x‖ ≤ R i x → R i y = R i x
  gap : ∀ i ≤ L, ∀ z ∈ P, ∀ x ∈ P, ∀ y ∈ P,
    4*‖Z y-Z x‖ ≤ R i z ∨ 4*A*R i z ≤ ‖Z y-Z x‖
  drop : ∀ i < L, ∀ x ∈ P, ((disk P Z (R (i+1) x) x).card:ℝ) ≤
    ε/2 * (disk P Z (R i x) x).card

theorem MetricCuts.close (c : MetricCuts P Z R L ε A) (ha : 0 < A)
    (unit : ‖ω‖ ≤ 1) (sep : separated P Z ω A) (hi : i ≤ L) (hx : x ∈ P) (hy : y ∈ P) :
    |project ω Z y-project ω Z x| ≤ R i x ↔ ‖Z y-Z x‖ ≤ R i x := by
  refine ⟨fun e => ?_,fun e => (projected_gap unit _ _ _).trans e⟩
  rcases c.gap i hi _ hx _ hx _ hy with h|h
  · linarith only [h,norm_nonneg (Z y-Z x)]
  have l := h.trans ((sep x hx y hy).trans (mul_le_mul_of_nonneg_left e ha.le))
  linarith only [l,mul_pos ha (c.pos _ hi _ hx)]

theorem MetricCuts.band_eq (c : MetricCuts P Z R L ε A) (ha : 0 < A)
    (unit : ‖ω‖ ≤ 1) (sep : separated P Z ω A) (hi : i ≤ L) (hx : x ∈ P) :
    band P (project ω Z) (R i x) x = disk P Z (R i x) x := by
  ext y
  simp only [band,disk,mem_filter]
  exact and_congr_right fun hy => c.close ha unit sep hi hx hy

theorem MetricCuts.scalar (c : MetricCuts P Z R L ε A) (ha : 0 < A)
    (unit : ‖ω‖ ≤ 1) (sep : separated P Z ω A) : Cuts P (project ω Z) R L ε := by
  refine ⟨c.pos,c.anti,?_,?_,?_⟩
  · exact fun i hi x hx y hy e => c.same i hi x hx y hy ((c.close ha unit sep hi hx hy).mp e)
  · intro i hi z hz x hx y hy
    rcases c.gap i hi z hz x hx y hy with h|h
    · exact Or.inl ((mul_le_mul_of_nonneg_left (projected_gap unit Z x y)
        (by norm_num : (0:ℝ) ≤ 4)).trans h)
    right
    apply le_of_mul_le_mul_left _ ha
    linarith only [h,sep x hx y hy]
  intro i hi x hx
  rw [c.band_eq ha unit sep hi hx,c.band_eq ha unit sep hi.le hx]
  exact c.drop i hi x hx

#print axioms MetricCuts.scalar
#print axioms near_shadow
end Erdos657.Geometry.Tree
