import AlphaData

/-!
# Restriction, translation and interchange of the two residue coordinates
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

theorem Parallel.shift {f : Plane K → Plane K} (h : Parallel P f X Y) (a b : F) :
    Parallel P f (fun x => X x - a) (fun x => Y x - b) := by
  intro g
  obtain ⟨u,v,n,m⟩ := h g
  refine ⟨u,v,n,?_⟩
  intro x hx y hy z hz w hw e e'
  simpa only [sub_sub_sub_cancel_right] using m x hx y hy z hz w hw e e'

theorem Parallel.mono {f : Plane K → Plane K} (h : Parallel P f X Y) (sub : U ⊆ P) :
    Parallel U f X Y := by
  intro g
  obtain ⟨u,v,n,m⟩ := h g
  exact ⟨u,v,n,fun x hx y hy z hz w hw => m x (sub hx) y (sub hy) z (sub hz) w (sub hw)⟩

theorem Rules.shift (h : Rules P X Y) (a b : F) :
    Rules P (fun x => X x - a) (fun x => Y x - b) := by
  refine ⟨?_,h.directX.shift a a,h.directY.shift b b,h.reverseX.shift b a,h.reverseY.shift a b⟩
  intro x hx y hy z hz w hw e
  simpa only [sub_sub_sub_cancel_right] using h.prod x hx y hy z hz w hw e

theorem Rules.mono (h : Rules P X Y) (sub : U ⊆ P) : Rules U X Y :=
  ⟨fun x hx y hy z hz w hw => h.prod x (sub hx) y (sub hy) z (sub hz) w (sub hw),
    h.directX.mono sub,h.directY.mono sub,h.reverseX.mono sub,h.reverseY.mono sub⟩

theorem Rules.swap (h : Rules P X Y) : Rules P Y X := by
  refine ⟨?_,h.directY,h.directX,h.reverseY,h.reverseX⟩
  intro x hx y hy z hz w hw e
  exact (mul_comm _ _).trans ((h.prod x hx y hy z hz w hw e).trans (mul_comm _ _))

#print axioms Rules.shift
#print axioms Rules.mono
#print axioms Rules.swap

end Erdos657.Geometry.Residues
