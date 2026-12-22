import TensorTail

/-!
# Domains of motions with many equal-length comparisons

Each spin acts on the sites whose images stay in the sample. Its two
source sites determine a comparison uniquely, so a frequent spin has
a large domain. The frequency estimate does not need injective indexing.
-/

noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {ι : Type}

def domain (U : Finset ι) (X : ι → Plane K) (g : Turn K) :=
  U.filter fun x => ∃ z ∈ U, Hit g (X x) (X z)

def dest (U : Finset ι) (X : ι → Plane K) (g : Turn K) (x : ι) : ι :=
  if h : ∃ z ∈ U, Hit g (X x) (X z) then Classical.choose h else x

def family (E : Finset (PairSite K)) (H : ℕ) :=
  ((couples E).filter fun p => H < frequency E p).image spin

variable {U : Finset ι} {X : ι → Plane K} {g : Turn K} {x z : ι}
  {E : Finset (PairSite K)} {H : ℕ}

theorem dest_spec (hx : x ∈ domain U X g) :
    dest U X g x ∈ U ∧ Hit g (X x) (X (dest U X g x)) := by
  have h := (mem_filter.mp hx).2
  rw [dest,dite_eq_left h]
  exact Classical.choose_spec h

theorem dest_mem (hx : x ∈ domain U X g) : dest U X g x ∈ U :=
  (dest_spec hx).1

theorem hit_dest (hx : x ∈ domain U X g) : Hit g (X x) (X (dest U X g x)) :=
  (dest_spec hx).2

theorem mem_domain (hx : x ∈ U) (hz : z ∈ U) (h : Hit g (X x) (X z)) :
    x ∈ domain U X g :=
  mem_filter.mpr ⟨hx,z,hz,h⟩

private theorem hit_target {a b c : Plane K} (h : Hit g a b) (k : Hit g a c) : b = c := by
  unfold Hit at h k
  exact complexCode_injective (h.trans k.symm)

theorem dest_eq (inj : Function.Injective X) (hx : x ∈ U) (hz : z ∈ U)
    (h : Hit g (X x) (X z)) : dest U X g x = z :=
  inj (hit_target (hit_dest (mem_domain hx hz h)) h)

theorem family_unit (sub : E ⊆ U.image X ×ˢ U.image X)
    (ne : ∀ e ∈ E, e.1 ≠ e.2) (hg : g ∈ family E H) : ‖(g.1 : ℂ)‖ = 1 := by
  obtain ⟨p,h,rfl⟩ := mem_image.mp hg
  have hp := (mem_filter.mp h).1
  exact spin_unit (couples_sub sub hp) (ne _ (mem_product.mp (mem_filter.mp hp).1).1)

theorem family_ne_zero (sub : E ⊆ U.image X ×ˢ U.image X)
    (ne : ∀ e ∈ E, e.1 ≠ e.2) (hg : g ∈ family E H) : g.1 ≠ 0 := by
  have u := family_unit sub ne hg
  intro h
  simp [h] at u

theorem family_motions (sub : E ⊆ U.image X ×ˢ U.image X)
    (ne : ∀ e ∈ E, e.1 ≠ e.2) (inj : Function.Injective X) (H : ℕ) :
    Motions U (fun x y => len (X x,X y)) (family E H) (domain U X) (dest U X) := by
  refine ⟨fun _ _ => filter_subset _ _,fun _ _ _ hx => dest_mem hx,?_,?_⟩
  · intro g hg x hx y hy
    exact Hit.preserve (family_unit sub ne hg) (hit_dest hx) (hit_dest hy)
  intro g _ k _ x hx y hy hne hx' hy' ex ey
  have a := hit_dest hx
  have b := hit_dest hy
  rw [ex] at a
  rw [ey] at b
  exact Hit.unique a b (hit_dest hx') (hit_dest hy') (inj.ne hne)

theorem frequency_le (sub : E ⊆ U.image X ×ˢ U.image X)
    (ne : ∀ e ∈ E, e.1 ≠ e.2) (p : Quad K) :
    frequency E p ≤ (domain U X (spin p)).card^2 := by
  let D := (domain U X (spin p)).image X
  have hD : D.card ≤ (domain U X (spin p)).card := card_image_le
  have image {a b : Plane K} (ha : a ∈ U.image X) (hb : b ∈ U.image X)
      (h : Hit (spin p) a b) : a ∈ D := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem X (mem_domain hx hz h)
  let F := (couples E).filter fun q => spin q = spin p
  have hits (q : Quad K) (h : q ∈ F) :
      Hit (spin p) q.1.1 q.2.2 ∧ Hit (spin p) q.1.2 q.2.1 := by
    obtain ⟨hq,e⟩ := mem_filter.mp h
    rw [← e]
    exact spin_hits q (ne _ (mem_product.mp (mem_filter.mp hq).1).1)
  rw [sq]
  refine le_trans ?_ (Nat.mul_le_mul hD hD)
  rw [← card_product]
  apply card_le_card_of_injOn Prod.fst
  · intro q h
    obtain ⟨hq,_⟩ := mem_filter.mp h
    obtain ⟨he,hf⟩ := mem_product.mp (mem_filter.mp hq).1
    obtain ⟨hx,hy⟩ := mem_product.mp (sub he)
    obtain ⟨hw,hz⟩ := mem_product.mp (sub hf)
    exact mem_product.mpr ⟨image hx hz (hits q h).1,image hy hw (hits q h).2⟩
  intro q h r k e
  obtain ⟨a,b⟩ := hits q h
  change q.1 = r.1 at e
  rw [e] at a b
  exact Prod.ext e (Prod.ext (hit_target b (hits r k).2) (hit_target a (hits r k).1))

theorem family_large (sub : E ⊆ U.image X ×ˢ U.image X)
    (ne : ∀ e ∈ E, e.1 ≠ e.2) (hg : g ∈ family E H) :
    H < (domain U X g).card^2 := by
  obtain ⟨p,h,rfl⟩ := mem_image.mp hg
  exact (mem_filter.mp h).2.trans_le (frequency_le sub ne p)

theorem family_size (sub : E ⊆ U.image X ×ˢ U.image X)
    (ne : ∀ e ∈ E, e.1 ≠ e.2) {K₀ : ℕ} (hg : g ∈ family E ((K₀+1)^2)) :
    (K₀ : ℝ) + 1 ≤ (domain U X g).card := by
  have h : K₀ + 1 ≤ (domain U X g).card := by
    by_contra! bad
    exact (family_large sub ne hg).not_ge (Nat.pow_le_pow_left bad.le 2)
  exact_mod_cast h

#print axioms family_motions
#print axioms family_ne_zero
#print axioms family_large
#print axioms family_size

end Erdos657.Geometry
