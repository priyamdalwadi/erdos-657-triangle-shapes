import BandMotion

/-! # Counting pairs with comparable heights across the whole population -/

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


theorem inverse_bounds {z : ℂ} (h : ‖z-1‖ ≤ 1/4) : 1/2 ≤ ‖z⁻¹‖ ∧ ‖z⁻¹‖ ≤ 2 := by
  have e := norm_sub_le z (z-1)
  rw [show z-(z-1) = 1 by ring,norm_one] at e
  have a := norm_add_le (z-1) 1
  rw [sub_add_cancel,norm_one] at a
  have p : 0 < ‖z‖ := by linarith
  rw [norm_inv,← one_div,le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith

theorem residual_law (σ : complexField K →+* ℂ) (s t : Vec)
    (P : Finset (Plane K)) (unit : ‖(g.1 : ℂ)‖ = 1) (a w : ℂ) :
    ∃ b u, HeightLaw (sites P id g) (horizontal σ s t)
      (fun x => vertical σ s t x-a*horizontal σ s t x-w)
      (target P id g) b (σ g.1)⁻¹ u := by
  obtain ⟨v,law⟩ := direct_height σ s t P unit
  let X := horizontal σ s t
  let f := target P id g
  rcases (sites P id g).eq_empty_or_nonempty with e|⟨x,hx⟩
  · exact ⟨0,0,by simp [e,HeightLaw]⟩
  refine ⟨a*((σ g.1)⁻¹-σ g.1),v+(1-a)*(X (f x)-σ g.1*X x)+((σ g.1)⁻¹-1)*w,?_⟩
  intro y hy
  have l := law y hy
  unfold transverse at l
  have h : X (f y)-X (f x) = σ g.1*(X y-X x) :=
    direct_horizontal σ s t (target_spec hx).2 (target_spec hy).2
  unfold X f at *
  linear_combination l + (1-a)*h

theorem charge_all (hp : Proper P) (hb : 0 < B) (hr : 0 < r) (hd : 0 < d) (gap : 4*r ≤ d)
    (box : ∀ x ∈ P, ‖horizontal σ s t x‖ ≤ B)
    (osc : Osc P (horizontal σ s t) (vertical σ s t) δ)
    (a w : ℂ) :
    let X := horizontal σ s t
    let Z := fun x => vertical σ s t x-a*X x-w
    ∑ g ∈ anchors P X r d 12, (sites P id g).card^2 ≤
      72*(3*(tracePairs P X Z B r).card*P.card) := by
  intro X Z
  let G := anchors P X r d 12
  let E := tracePairs P X Z B r
  let T := charged P E
  let S := T.filter fun p => spin p ∈ G
  have maps : Set.MapsTo spin (S : Set (Quad K)) (G : Set (Turn K)) := fun _ hp => (mem_filter.mp hp).2
  have bill (g) (hg : g ∈ G) : (sites P id g).card^2 ≤
      72*(S.filter fun p => spin p = g).card := by
    obtain ⟨unit,sz,_⟩ := anchor_data hg
    obtain ⟨b,u,law⟩ := residual_law σ s t P unit a w
    obtain ⟨c,c'⟩ := inverse_bounds (anchor_control osc box hd gap hg).1
    refine (one_motion hb hr box unit sz.le law c c').trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro p hp
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,eq.symm ▸ hg⟩,eq⟩
  refine (sum_le_sum bill).trans ?_
  rw [← mul_sum,← card_eq_sum_card_fiberwise maps]
  exact Nat.mul_le_mul_left _ ((card_le_card (filter_subset _ _)).trans (charged_bound hp E))

#print axioms charge_all
end Erdos657.Geometry.Bands
