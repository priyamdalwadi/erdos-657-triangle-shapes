import IslandForceFamily
import IslandForceProjection
import GridSupport

/-! # Rich comparisons across two separated cells give nearly identity rotations -/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {E L : Finset (Plane K × Plane K)}
  {C R H D I : ℕ} {S : Finset (Quad K)} {p : Quad K}
  {α β ι : Type}

variable {σ : complexField K →+* ℂ} {s t : Vec} {d ε : ℝ}

theorem cross_spec (hp : p ∈ cross E) :
    p.1 ∈ E ∧ p.2.swap ∈ E ∧ len p.1 = len p.2 := by
  obtain ⟨p,h,rfl⟩ := mem_image.mp hp
  obtain ⟨mem,eq⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_product.mp mem
  exact ⟨a,b,eq.trans (by
    simp only [rev,len,Prod.fst_swap,Prod.snd_swap,Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring)⟩

theorem cross_sub (he : E ⊆ P ×ˢ P) : cross E ⊆ cycles P P := by
  intro p hp
  obtain ⟨a,b,e⟩ := cross_spec hp
  obtain ⟨hy,hx⟩ := mem_product.mp (he b)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨he a,mem_product.mpr ⟨hx,hy⟩⟩,e⟩

theorem motion_close (σ : complexField K →+* ℂ) (s t : Vec)
    (hp : p ∈ cross (U ×ˢ V)) (ne : p.1.1 ≠ p.1.2)
    (gap : ∀ x ∈ U, ∀ y ∈ V, d ≤ ‖horizontal σ s t y-horizontal σ s t x‖)
    (du : ∀ x ∈ U, ∀ z ∈ U, ‖horizontal σ s t z-horizontal σ s t x‖ ≤ ε)
    (dv : ∀ y ∈ V, ∀ w ∈ V, ‖horizontal σ s t w-horizontal σ s t y‖ ≤ ε) :
    ‖σ (spin p).1-1‖*d ≤ 2*ε := by
  let X := horizontal σ s t
  obtain ⟨a,b,_⟩ := cross_spec hp
  obtain ⟨hx,hy⟩ := mem_product.mp a
  obtain ⟨hz,hw⟩ := mem_product.mp b
  obtain ⟨m,n⟩ := spin_hits p ne
  refine (mul_le_mul_of_nonneg_left (gap _ hx _ hy) (norm_nonneg _)).trans ?_
  rw [← norm_mul,sub_mul,one_mul,← Grid.direct_horizontal σ s t m n]
  change ‖X p.2.1-X p.2.2-(X p.1.2-X p.1.1)‖ ≤ _
  rw [show X p.2.1-X p.2.2-(X p.1.2-X p.1.1) =
    (X p.2.1-X p.1.2)-(X p.2.2-X p.1.1) by ring]
  exact (norm_sub_le _ _).trans
    ((add_le_add (dv _ hy _ hw) (du _ hx _ hz)).trans_eq (two_mul _).symm)

open Grid

set_option maxHeartbeats 900000 in
theorem extract_turns (σ : complexField K →+* ℂ) (s t : Vec)
    (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V)
    (gap : ∀ x ∈ U, ∀ y ∈ V, d ≤ ‖horizontal σ s t y-horizontal σ s t x‖)
    (du : ∀ x ∈ U, ∀ z ∈ U, ‖horizontal σ s t z-horizontal σ s t x‖ ≤ ε)
    (dv : ∀ y ∈ V, ∀ w ∈ V, ‖horizontal σ s t w-horizontal σ s t y‖ ≤ ε)
    (many : P.card^3 ≤ D*(richPart (cross (U ×ˢ V)) (H^2)).card) :
    ∃ G : Finset (Turn K), (∀ g ∈ G,
      ‖(g.1 : ℂ)‖ = 1 ∧ H < (sites P id g).card ∧ ‖σ g.1-1‖*d ≤ 2*ε) ∧
      P.card^3 ≤ D*(∑ g ∈ G, (sites P id g).card^2) := by
  let S := cross (U ×ˢ V)
  let T := richPart S (H^2)
  let G := T.image spin
  have sub : S ⊆ cycles P P := cross_sub (product_subset_product hu hv)
  have ne (p) (hp : p ∈ S) : p.1.1 ≠ p.1.2 := by
    obtain ⟨x,y⟩ := mem_product.mp (cross_spec hp).1
    exact fun e => disjoint_left.mp dis x (e.symm ▸ y)
  have unit (g) (hg : g ∈ G) : ‖(g.1 : ℂ)‖ = 1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    have h := (richPart_spec hp).1
    exact direct_action.unit (sub h) (ne p h)
  refine ⟨G,?_,?_⟩
  · intro g hg
    have u := unit g hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨h,rich⟩ := richPart_spec hp
    refine ⟨u,?_,motion_close σ s t h (ne _ h) gap du dv⟩
    let A := S.filter fun q => spin q = spin p
    have inc : A ⊆ S := filter_subset _ _
    have one : ∀ g ∈ ({spin p} : Finset (Turn K)), ‖(g.1 : ℂ)‖ = 1 := by
      intro g hg
      rw [mem_singleton.mp hg]
      exact u
    have est := count_sub direct_action one (inc.trans sub)
      (fun q hq => ne q (inc hq)) (fun q hq => mem_singleton.mpr (mem_filter.mp hq).2)
    rw [sum_singleton] at est
    have bound : A.card ≤ (sites P id (spin p)).card^2 := by exact_mod_cast est
    exact lt_of_not_ge fun sm => rich.not_ge (bound.trans (Nat.pow_le_pow_left sm _))
  have inc : T ⊆ S := sdiff_subset
  have est := count_sub direct_action unit (inc.trans sub)
    (fun q hq => ne q (inc hq)) (fun _ h => mem_image_of_mem _ h)
  exact many.trans (Nat.mul_le_mul_left _ (by exact_mod_cast est))

#print axioms extract_turns
end Erdos657.Geometry.IslandForce
