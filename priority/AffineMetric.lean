import AffineTriple
import AffineQuadratic

/-!
# Recovering the metric from area ratios

Let u, v, w be equal-length displacement vectors in three different
directions. Writing w = a u + b v gives 2ab cos(u,v) = 1 - a² - b².
The coefficients a and b are ratios of oriented areas, unchanged under
every nonsingular real linear change of coordinates.
-/

noncomputable section
namespace Erdos657.Affine
open Core Reduction Heron Finset
open scoped Classical Pointwise

def Areas (P : Finset Point) (K : Subfield ℝ) : Prop :=
  ∀ u ∈ P-P, ∀ v ∈ P-P, det u v ≠ 0 → ∀ x ∈ P-P, det u x / det u v ∈ K

def axes (u x : Point) : Point :=
  ((u.1*x.1+u.2*x.2)/Heron.sq u, det u x/Heron.sq u)

theorem axes_length {u x : Point} (h : Heron.sq u ≠ 0) (e : Heron.sq u = Heron.sq x) :
    (axes u x).1^2 + (axes u x).2^2 = 1 := by
  have q : ((u.1*x.1+u.2*x.2)^2 + (det u x)^2) = Heron.sq u * Heron.sq x := by
    simp only [det,Heron.sq]
    ring
  simp only [axes,div_pow,← add_div,q,← e]
  rw [← _root_.sq,div_self (pow_ne_zero _ h)]

theorem expansion {u v : Point} (h : Heron.sq u ≠ 0) (j : det u v ≠ 0) (x : Point) :
    (axes u x).1 = det x v/det u v + det u x/det u v * (axes u v).1 ∧
    (axes u x).2 = det u x/det u v * (axes u v).2 := by
  constructor
  · simp only [axes]
    field_simp
    simp only [det,Heron.sq]
    ring
  · simp only [axes]
    field_simp

theorem recover {u v w : Point} (h : Heron.sq u ≠ 0) (e : Heron.sq u = Heron.sq v)
    (f : Heron.sq u = Heron.sq w) (j : det u v ≠ 0) (k : det u w ≠ 0) (l : det v w ≠ 0) :
    let a := det w v/det u v
    let b := det u w/det u v
    (axes u v).1 = (1-a^2-b^2)/(2*a*b) := by
  intro a b
  have ha : a ≠ 0 := div_ne_zero (by rw [show det w v = -det v w by unfold det; ring]; exact neg_ne_zero.mpr l) j
  have hb : b ≠ 0 := div_ne_zero k j
  have norm := axes_length h f
  rw [(expansion h j w).1,(expansion h j w).2] at norm
  change (a + b*(axes u v).1)^2 + (b*(axes u v).2)^2 = 1 at norm
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb)).mpr
  linear_combination norm - b^2 * axes_length h e

theorem ratios {P : Finset Point} {K : Subfield ℝ} (a : Areas P K)
    {u v : Point} (hu : u ∈ P-P) (hv : v ∈ P-P) (j : det u v ≠ 0)
    {x : Point} (hx : x ∈ P-P) : det x v/det u v ∈ K ∧ det u x/det u v ∈ K := by
  have eq (z : Point) : det v z = -det z v := by unfold det; ring
  have h := a v hv u hu (by rw [eq]; exact neg_ne_zero.mpr j) x hx
  rw [eq,eq,neg_div_neg_eq] at h
  exact ⟨h,a u hu v hv j x hx⟩

theorem frame_field {P : Finset Point} {K : Subfield ℝ} {b : ℕ}
    (bound : DegreeAtMost K b) (a : Areas P K) (t : Triple P) :
    ∃ u : Point, Heron.sq u ≠ 0 ∧ ∃ L : Subfield ℝ, DegreeAtMost L (b*2) ∧
      ∀ x ∈ P-P, (axes u x).1 ∈ L ∧ (axes u x).2 ∈ L := by
  obtain ⟨u,hu,v,hv,w,hw,h,e,f,j,k,l⟩ := t
  obtain ⟨ha,hb⟩ := ratios a hu hv j hw
  have co : (axes u v).1 ∈ K := by
    rw [recover h e f j k l]
    exact K.div_mem (K.sub_mem (K.sub_mem K.one_mem (K.pow_mem ha 2)) (K.pow_mem hb 2))
      (K.mul_mem (K.mul_mem (by norm_num) ha) hb)
  have sin : (axes u v).2^2 ∈ K := by
    rw [show (axes u v).2^2 = 1 - (axes u v).1^2 by linarith [axes_length h e]]
    exact K.sub_mem K.one_mem (K.pow_mem co 2)
  obtain ⟨L,inc,sn,bd⟩ := quadratic bound sin
  refine ⟨u,h,L,bd,?_⟩
  intro x hx
  obtain ⟨p,q⟩ := ratios a hu hv j hx
  rw [(expansion h j x).1,(expansion h j x).2]
  exact ⟨inc (K.add_mem p (K.mul_mem q co)),L.mul_mem (inc q) sn⟩

#print axioms frame_field
end Erdos657.Affine
