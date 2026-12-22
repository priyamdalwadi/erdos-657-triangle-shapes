import BandStrip
import BandSeparate

/-! # A one-sided group cannot coexist with a narrow strip -/

noncomputable section
namespace Erdos657.Geometry.Bands
open Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}

variable {U V : Finset (Plane K)} {h τ : ℝ} {I : ℕ}


theorem strip_incompatible (nz : s.1*s.2 ≠ 0) (dis : Disjoint U V) (hu : U ⊆ P) (hv : V ⊆ P)
    (hh : 0 < h) (box : ∀ x ∈ P, ‖horizontal σ s t x‖ ≤ B)
    (strip : ∀ x ∈ U, ‖transverse σ s t x‖ ≤ ε)
    (side : ∀ y ∈ V, ∀ z ∈ V, ‖transverse σ s t y‖ ≤
      ‖transverse σ s t z+transverse σ s t y‖)
    (high : ∀ y ∈ V, (6+24*B/h)*ε < ‖transverse σ s t y‖)
    (near : ∀ p ∈ twinPairs U V, ‖reverse_coef σ s (revSpin p)-1‖ ≤ 1/4)
    (ret : ∃ p ∈ comparisons U revSpin ((twinPairs U V).image revSpin),
      h ≤ ‖horizontal σ s t p.1.2-horizontal σ s t p.1.1‖) : False := by
  obtain ⟨p,hp,gap⟩ := ret
  obtain ⟨mem,ne,hg⟩ := mem_filter.mp hp
  obtain ⟨q,hq,eq⟩ := mem_image.mp hg
  let X := horizontal σ s t
  let Z := transverse σ s t
  let g := revSpin p
  let c := reverse_coef σ s g
  let D := sites P mirror g
  have good : ‖c-1‖ ≤ 1/4 := by unfold c g; rw [← eq]; exact near _ hq
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp mem).1
  obtain ⟨hx,hy⟩ := mem_product.mp a
  obtain ⟨hw,hz⟩ := mem_product.mp b
  obtain ⟨tx,ty⟩ := revSpin_hits p ne
  have sx : p.1.1 ∈ D := mem_filter.mpr ⟨hu hx,p.2.2,hu hz,tx⟩
  have sy : p.1.2 ∈ D := mem_filter.mpr ⟨hu hy,p.2.1,hu hw,ty⟩
  have unit := revSpin_unit mem ne
  obtain ⟨u,law⟩ := reverse_height σ s t P unit nz
  have l (x) (hx : x ∈ D) (z) (hit : Hit g (mirror x) z) :
      Z z = (c-c⁻¹)*X x + (-c⁻¹)*Z x+u := by
    rw [← target_eq hx hit]
    exact law x hx
  have e := strip_match good (strip _ hx) (strip _ hz) (l _ sx _ tx)
  have e' := strip_match good (strip _ hy) (strip _ hw) (l _ sy _ ty)
  obtain ⟨ha,hb,_,hd,_⟩ := twinPairs_mem hq
  have diff : q.1.1 ≠ q.1.2 := fun eq => disjoint_left.mp dis (eq ▸ ha) hb
  have hit := (revSpin_hits q diff).2
  rw [eq] at hit
  have sq : q.1.2 ∈ D := mem_filter.mpr ⟨hv hb,q.2.1,hv hd,hit⟩
  have v := l _ sq _ hit
  have t := change_sign good (side _ hb _ hd)
  change ‖Z q.1.2‖ ≤ 2*‖Z q.2.1-(-c⁻¹)*Z q.1.2‖ at t
  rw [v,add_right_comm,add_sub_cancel_right] at t
  have z : ‖X q.1.2-X p.1.1‖ ≤ 2*B := (norm_sub_le _ _).trans
    ((add_le_add (box _ (hv hb)) (box _ (hu hx))).trans_eq (two_mul _).symm)
  have vv := transfer_bound hh e e' gap z
  have bad : (6+24*B/h)*ε < ‖Z q.1.2‖ := high _ hb
  exact bad.not_ge (t.trans ((mul_le_mul_of_nonneg_left vv (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)))

#print axioms strip_incompatible
end Erdos657.Geometry.Bands
