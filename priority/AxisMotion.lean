import AxisMark

/-!
# Source values for a direct motion between two axes

When the motion has one match in each direction between the axes,
its two coordinate slopes are nonzero. For either direction the
coordinate vanishing on the target axis forces a single source value.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {g : Turn K} {x y z w u v : Plane K}


private theorem same_source (law : Parallel P id X X)
    (hx : x ∈ P) (hy : y ∈ P) (hu : u ∈ P) (hz : z ∈ P) (hw : w ∈ P) (hv : v ∈ P)
    (h : Hit g x z) (j : Hit g y w) (k : Hit g u v)
    (nz : X z = 0) (nw : X w ≠ 0) (nv : X v = 0) : X u = X x := by
  obtain ⟨a,b,ne,f⟩ := law g
  have ha : a ≠ 0 := by
    intro e
    have t := f x hx y hy z hz w hw h j
    rw [e,zero_mul] at t
    exact mul_ne_zero (ne.resolve_left (not_not.mpr e))
      (sub_ne_zero.mpr (fun r => nw (r.symm.trans nz))) t
  have t := f u hu x hx v hv z hz k h
  rw [nv,nz,sub_self,mul_zero] at t
  exact sub_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_left ha)

theorem axis_two (hu : U ⊆ P) (hv : V ⊆ P) (rules : Rules P X Y)
    (vert : ∀ i ∈ U, X i = 0 ∧ Y i ≠ 0)
    (horiz : ∀ j ∈ V, X j ≠ 0 ∧ Y j = 0) (g : Turn K) :
    ∃ a b : F × F, ∀ p ∈ cycles U V, spin p = g →
      ((X p.1.1,Y p.1.1) = a ∨ (X p.1.1,Y p.1.1) = b) ∧
      ((X p.1.2,Y p.1.2) = a ∨ (X p.1.2,Y p.1.2) = b) := by
  by_cases chosen : ∃ p ∈ cycles U V, spin p = g
  · obtain ⟨p,hp,rfl⟩ := chosen
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hx,hy⟩ := mem_product.mp h₁
    obtain ⟨hw,hz⟩ := mem_product.mp h₂
    obtain ⟨h,j⟩ := spin_hits p (axis_ne vert horiz _ hx _ hy)
    refine ⟨(X p.1.1,Y p.1.1),(X p.1.2,Y p.1.2),?_⟩
    intro q hq eq
    obtain ⟨k₁,k₂⟩ := mem_product.mp (mem_filter.mp hq).1
    obtain ⟨hx',hy'⟩ := mem_product.mp k₁
    obtain ⟨hw',hz'⟩ := mem_product.mp k₂
    have hit := spin_hits q (axis_ne vert horiz _ hx' _ hy')
    rw [eq] at hit
    have first := same_source rules.directY (hu hx) (hv hy) (hu hx') (hv hz)
      (hu hw) (hv hz') h j hit.1 (horiz _ hz).2 (vert _ hw).2 (horiz _ hz').2
    have second := same_source rules.directX (hv hy) (hu hx) (hv hy') (hu hw)
      (hv hz) (hu hw') j h hit.2 (vert _ hw).1 (horiz _ hz).1 (vert _ hw').1
    exact ⟨Or.inl (Prod.ext ((vert _ hx').1.trans (vert _ hx).1.symm) first),
      Or.inr (Prod.ext second ((horiz _ hy').2.trans (horiz _ hy).2.symm))⟩
  · exact ⟨0,0,fun p hp h => (chosen ⟨p,hp,h⟩).elim⟩

#print axioms axis_two

end Erdos657.Geometry.Residues
