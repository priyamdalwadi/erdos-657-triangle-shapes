import RichTwo
import Erdos657.LocalSitesBatches
import Erdos657.Circle

/-!
# Transferring the incidence calculation back to the coordinate field

For a discarded pair and a prescribed second source, the second target
of a motion is forced by properness. The total number of discarded motions
is therefore at most the number of discarded pairs times the population.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Nr Nr.Sw Nr.Sw.Mt Nr.Dv Nr.DG Nr.Cr Nr.Cr.Tr
open Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C m : ℕ}

def pop (P : Finset (Plane K)) := P.image embed

@[simp] theorem pop_card (P : Finset (Plane K)) : (pop P).card = P.card :=
  card_image_of_injective _ embed_injective

theorem pop_data (hp : Proper P) (hd : (distances P).card ≤ C * P.card) (hn : 0 < P.card) :
    ∃ D : Finset ℝ, Dt (pop P) D P.card (C+1) := by
  let D := (distances P).image fun (d : K) => Real.sqrt (d : ℝ)
  refine ⟨insert 0 D, pop_card _, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    by_cases h : i = j
    · simp [h]
    have hmem : Heron.sq (i-j) ∈ distances P :=
      mem_erase.mpr ⟨gap_nonzero (gap_mem hj hi (Ne.symm h)),
        mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩⟩
    exact mem_insert_of_mem (mem_image.mpr ⟨_,hmem, by
      rw [← embed_sq,Real.sqrt_sq (norm_nonneg _)]⟩)
  · intro d hd'
    rcases mem_insert.mp hd' with rfl|h
    · exact le_rfl
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    exact Real.sqrt_nonneg _
  · have h : D.card ≤ C*P.card := card_image_le.trans hd
    rw [add_mul,one_mul]
    exact (card_insert_le _ _).trans (Nat.add_le_add h hn)
  intro z hz x hx y hy e
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have h : lengthLabel k i = lengthLabel k j := by
    apply Subtype.ext
    unfold lengthLabel
    rw [← embed_sq,← embed_sq,e]
  exact congrArg embed (proper_label hp k hk hi hj h)

def motion (g : Turn K) : MC := (g.1.val,g.2.val)

theorem motion_injective : Function.Injective (motion (K := K)) := by
  intro g h e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

def lost (P : Finset (Plane K)) (m : ℕ) :=
  (turns P P).filter fun g => UN (motion g) ∧
    ∃ x ∈ P, ∃ z ∈ P, (embed x,embed z) ∈ omitted (pop P) m ∧ Hit g x z ∧
    ∃ y ∈ P, x ≠ y ∧ ∃ w ∈ P, Hit g y w

theorem lost_count (hp : Proper P) (m : ℕ) :
    (lost P m).card ≤ (omitted (pop P) m).card * P.card := by
  have witness : ∀ g ∈ lost P m, ∃ x z y w : Plane K,
      z ∈ P ∧ y ∈ P ∧ w ∈ P ∧ x ≠ y ∧ (embed x,embed z) ∈ omitted (pop P) m ∧
      Hit g x z ∧ Hit g y w := by
    intro g hg
    obtain ⟨x,_,z,hz,e,a,y,hy,n,w,hw,b⟩ := (mem_filter.mp hg).2.2
    exact ⟨x,z,y,w,hz,hy,hw,n,e,a,b⟩
  choose! x z y w hw using witness
  rw [← card_product]
  apply card_le_card_of_injOn (fun g => ((embed (x g),embed (z g)),y g))
  · intro g hg
    obtain ⟨_,hy,_,_,e,_,_⟩ := hw g hg
    exact mem_product.mpr ⟨e,hy⟩
  intro g hg f hf h
  have hx : x g = x f := embed_injective (congrArg Prod.fst (congrArg Prod.fst h))
  have hz : z g = z f := embed_injective (congrArg Prod.snd (congrArg Prod.fst h))
  have hy : y g = y f := congrArg Prod.snd h
  obtain ⟨hz₁,_,hw₁,ne,_,a,b⟩ := hw g hg
  obtain ⟨_,_,hw₂,_,_,c,d⟩ := hw f hf
  rw [← hx,← hz] at c
  rw [← hy] at d
  have e : w g = w f := proper_label hp (z g) hz₁ hw₁ hw₂
    ((Hit.preserve (g := g) (mem_filter.mp hg).2.1 a b).trans
      (Hit.preserve (g := f) (mem_filter.mp hf).2.1 c d).symm)
  rw [← e] at d
  exact Hit.unique a b c d ne

theorem turns_mono (hu : U ⊆ P) (hv : V ⊆ P) : turns U V ⊆ turns P P := by
  apply image_mono
  exact filter_subset_filter _ (product_subset_product (product_subset_product hu hv)
    (product_subset_product hu hv))

theorem at_image {g : Turn K} {x z : Plane K} (h : Hit g x z) :
    At (motion g) (embed x) = embed z :=
  congrArg Subtype.val (Eq.symm h)

end Erdos657.Geometry
