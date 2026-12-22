import AffineMetric

/-!
# Affine coordinates and differences of squared distances

Two independent real linear forms taking field values on differences
supply all the area ratios. A pair of squared-distance measurements
gives one such form after subtraction.
-/

noncomputable section
namespace Erdos657.Affine
open Finset Erdos657.Core Heron
open scoped Classical Pointwise

def proj (a x : Point) := a.1*x.1 + a.2*x.2

def Chart (P : Finset Point) (K : Subfield ℝ) : Prop :=
  ∃ a b : Point, det a b ≠ 0 ∧
    ∀ x ∈ P-P, proj a x ∈ K ∧ proj b x ∈ K

theorem chart_areas {P : Finset Point} {K : Subfield ℝ} (h : Chart P K) : Areas P K := by
  obtain ⟨a,b,nz,good⟩ := h
  have ht (x : Point) (hx : x ∈ P-P) (y : Point) (hy : y ∈ P-P) :
      det a b * det x y ∈ K := by
    rw [show det a b * det x y = proj a x * proj b y - proj a y * proj b x by
      simp only [det,proj]; ring]
    exact K.sub_mem (K.mul_mem (good x hx).1 (good y hy).2)
      (K.mul_mem (good y hy).1 (good x hx).2)
  intro u hu v hv _ x hx
  have mem := K.div_mem (ht u hu x hx) (ht u hu v hv)
  rwa [mul_div_mul_left _ _ nz] at mem

theorem chart_of_affine {P : Finset Point} {K : Subfield ℝ} {a b t : Point}
    (nz : det a b ≠ 0) (h : ∀ x ∈ P, proj a x + t.1 ∈ K ∧ proj b x + t.2 ∈ K) :
    Chart P K := by
  refine ⟨a,b,nz,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
  have e (p : Point) (s : ℝ) : proj p (x-y) = (proj p x+s)-(proj p y+s) := by
    simp only [proj,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [e a t.1,e b t.2]
  exact ⟨K.sub_mem (h x hx).1 (h y hy).1,K.sub_mem (h x hx).2 (h y hy).2⟩

def ScaledPins (P : Finset Point) (K : Subfield ℝ) : Prop :=
  ∃ o a b : Point, ∃ r : ℝ, r ≠ 0 ∧ det (a-o) (b-o) ≠ 0 ∧
    ∀ x ∈ P, r * d o x ∈ K ∧ r * d a x ∈ K ∧ r * d b x ∈ K

theorem pins_chart {P : Finset Point} {K : Subfield ℝ} (h : ScaledPins P K) : Chart P K := by
  obtain ⟨o,a,b,r,hr,hn,h⟩ := h
  let v (p : Point) : Point := (2*r*(p.1-o.1),2*r*(p.2-o.2))
  have ht : det (v a) (v b) ≠ 0 := by
    rw [show det (v a) (v b) = (2*r)^2 * det (a-o) (b-o) by
      simp only [v,det,Prod.fst_sub,Prod.snd_sub]; ring]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hr)) hn
  refine ⟨v a,v b,ht,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
  have e (p : Point) :
      proj (v p) (x-y) = (r*d o x-r*d p x)-(r*d o y-r*d p y) := by
    simp only [proj,v,d,Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [e a,e b]
  exact ⟨K.sub_mem (K.sub_mem (h x hx).1 (h x hx).2.1) (K.sub_mem (h y hy).1 (h y hy).2.1),
    K.sub_mem (K.sub_mem (h x hx).1 (h x hx).2.2) (K.sub_mem (h y hy).1 (h y hy).2.2)⟩

#print axioms chart_areas
#print axioms pins_chart
end Erdos657.Affine
