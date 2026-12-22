import GridSeparated

/-! # A family of direct motions, each with a separated anchor -/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


def anchors (P : Finset (Plane K)) (X : Plane K → ℂ) (r d : ℝ) (H : ℕ) :=
  ((double (H^2) (aligned P X r)).filter (far X d)).image spin

theorem anchor_data (h : g ∈ anchors P X r d H) :
    ‖(g.1 : ℂ)‖ = 1 ∧ H < (sites P id g).card ∧
    ∃ p ∈ aligned P X r, far X d p ∧ spin p = g := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨a,b⟩ := mem_filter.mp hp
  obtain ⟨e,f,_⟩ := double_spec a
  exact ⟨direct_action.unit (aligned_sub e) (distinct e),
    lt_of_not_ge fun le => f.not_ge ((sites_sq direct_action _).trans (Nat.pow_le_pow_left le _)),
    p,e,b,rfl⟩

theorem anchor_weight :
    ((double (H^2) (aligned P X r)).filter (far X d)).card ≤
      ∑ g ∈ anchors P X r d H, (sites P id g).card^2 := by
  let S := (double (H^2) (aligned P X r)).filter (far X d)
  have maps : Set.MapsTo spin (S : Set (Quad K)) (anchors P X r d H) :=
    fun p hp => mem_image_of_mem _ hp
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_le_sum fun g _ => le_trans (card_le_card ?_) (sites_sq (X := X) (r := r) direct_action g)
  exact filter_subset_filter _ ((filter_subset _ _).trans sdiff_subset)

theorem anchor_control (osc : Osc P (horizontal σ s t) (vertical σ s t) δ)
    (box : ∀ x ∈ P, ‖horizontal σ s t x‖ ≤ B)
    (hd : 0 < d) (hr : 4*r ≤ d)
    (hg : g ∈ anchors P (horizontal σ s t) r d H) :
    ‖σ g.1-1‖ ≤ 1/4 ∧ ∀ u ∈ P, ∀ v ∈ P,
      ‖σ g.1-1‖ * ‖horizontal σ s t v-horizontal σ s t u‖ ≤ (10*B/d)*δ := by
  obtain ⟨p,hp,hf,rfl⟩ := (anchor_data hg).2.2
  exact direct_anchor osc box hd hr (aligned_sub hp) (distinct hp) (mem_filter.mp hp).2 hf.1

theorem anchor_close (osc : Osc P (horizontal σ s t) (vertical σ s t) δ)
    (box : ∀ x ∈ P, ‖horizontal σ s t x‖ ≤ B)
    (hd : 0 < d) (hr : 4*r ≤ d) (thin : (10*B/d)*δ ≤ r)
    (hp : p ∈ comparisons P spin (anchors P (horizontal σ s t) r d H)) :
    p ∈ aligned P (horizontal σ s t) r := by
  obtain ⟨hp,ne,hg⟩ := mem_filter.mp hp
  obtain ⟨e,eq⟩ := mem_filter.mp hp
  obtain ⟨a,b⟩ := mem_product.mp e
  obtain ⟨hx,hy⟩ := mem_product.mp a
  obtain ⟨hz,hw⟩ := mem_product.mp b
  have nt : p.2.1 ≠ p.2.2 := by
    intro h
    have z : len p.2 = 0 := by simp [len,h,Heron.sq]
    exact gap_nonzero (gap_mem hx hy ne) (eq.trans z)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_offDiag.mpr ⟨hx,hy,ne⟩,mem_offDiag.mpr ⟨hz,hw,nt⟩⟩,eq⟩,?_⟩
  have l := (anchor_control osc box hd hr hg).2 _ hx _ hy
  obtain ⟨u,v⟩ := spin_hits p ne
  have one := direct_horizontal σ s t u v
  let X := horizontal σ s t
  rw [← norm_mul] at l
  change ‖(σ (spin p).1 - 1) * (X p.1.2-X p.1.1)‖ ≤ _ at l
  rw [show (σ (spin p).1-1)*(X p.1.2-X p.1.1) =
      -((X p.2.2-X p.1.1)-(X p.2.1-X p.1.2)) by
        unfold X; linear_combination -one,norm_neg] at l
  exact l.trans thin

#print axioms anchor_close
#print axioms anchor_weight
end Erdos657.Geometry.Grid
