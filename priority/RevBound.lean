import RevTwo
import RevDelete

/-!
# A common incidence count for direct and reversing motions

The label test is on the two ordered matches. We count the motions of
each color separately after deleting exceptional ordered matches once
for the entire population.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Nr Nr.Sw Nr.Sw.Mt Nr.Dv Nr.DG Nr.Cr Nr.Cr.Tr
open Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P : Finset (Plane K)} {C m : ℕ}
  {L : Finset (Plane K × Plane K)} {S : Finset (Quad K)} {D : Finset ℝ}
  {rot : Quad K → Turn K}

def MotionChart (P : Finset (Plane K)) (rot : Quad K → Turn K) : Prop :=
  ∃ τ : ℂ → ℂ, Sl.Tw τ ∧ ∃ f : Turn K → MC, Function.Injective f ∧
    ∀ p ∈ cycles P P, p.1.1 ≠ p.1.2 →
      UN (f (rot p)) ∧
      At (f (rot p)) (embed p.1.1) = τ (embed p.2.2) ∧
      At (f (rot p)) (embed p.1.2) = τ (embed p.2.1)

theorem direct_chart (P : Finset (Plane K)) : MotionChart P spin := by
  refine ⟨id, Sl.ti, motion, motion_injective, ?_⟩
  intro p hp ne
  obtain ⟨h,j⟩ := spin_hits p ne
  exact ⟨spin_unit hp ne, at_image h, at_image j⟩

theorem reverse_chart (P : Finset (Plane K)) : MotionChart P revSpin := by
  refine ⟨conj, Sl.tw, revMotion, revMotion_injective, ?_⟩
  intro p hp ne
  obtain ⟨h,j⟩ := revSpin_hits p ne
  refine ⟨?_, rev_at_image h, rev_at_image j⟩
  change ‖conj ((revSpin p).1 : ℂ)‖ = 1
  rw [Complex.norm_conj]
  exact revSpin_unit hp ne

theorem MotionChart.clean (chart : MotionChart P rot)
    (data : Dt (pop P) D P.card C)
    (hr : RB (pop P) m) (ht : Th (pop P) m) (hm : 3 ≤ m)
    (sub : L ⊆ P ×ˢ P) (size : L.card ≤ (2*m)^2)
    (hs : S ⊆ surviving (cycles P P) (omitted (pop P) m)) (h : Matches S L) :
    (S.image rot).card ≤ 2*1016868*L.card*(2*m) := by
  obtain ⟨τ,twist,f,inj,g⟩ := chart
  let A := (L.image fun p => (embed p.1,embed p.2)) \ omitted (pop P) m
  have hl : A.card ≤ L.card := (card_le_card sdiff_subset).trans card_image_le
  have incl : A ⊆ pop P ×ˢ pop P := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_sdiff.mp hz).1
    obtain ⟨hx,hy⟩ := mem_product.mp (sub hp)
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  have unit : ∀ u ∈ (S.image rot).image f, UN u := by
    intro u hu
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (g p (mem_filter.mp (hs hp)).1 (h p hp).1).1
  have rich : ∀ u ∈ (S.image rot).image f, 2 ≤ (Sl.Ht τ A u).card := by
    intro u hu
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨ne,h₁,h₂⟩ := h p hp
    obtain ⟨hc,l₁,l₂⟩ := mem_filter.mp (hs hp)
    obtain ⟨_,e₁,e₂⟩ := g p hc ne
    have a : (embed p.1.1,embed p.2.2) ∈ A :=
      mem_sdiff.mpr ⟨mem_image.mpr ⟨_,h₁,rfl⟩,l₁⟩
    have b : (embed p.1.2,embed p.2.1) ∈ A :=
      mem_sdiff.mpr ⟨mem_image.mpr ⟨_,h₂,rfl⟩,l₂⟩
    exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨a,e₁⟩,_,mem_filter.mpr ⟨b,e₂⟩,
      fun e => ne (embed_injective (congrArg Prod.fst e))⟩
  have count := twisted_two_rich twist data hr ht hm incl (fun _ hz => (mem_sdiff.mp hz).2)
    (hl.trans size) unit rich
  rw [card_image_of_injective _ inj] at count
  exact count.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl))

theorem MotionChart.by_color (chart : MotionChart P rot)
    (data : Dt (pop P) D P.card C)
    (hr : RB (pop P) m) (ht : Th (pop P) m) (hm : 3 ≤ m)
    (sub : L ⊆ P ×ˢ P) {F : Type} (c : Plane K × Plane K → F)
    (small : ∀ r, (L.filter fun p => c p = r).card ≤ (2*m)^2)
    (hs : S ⊆ surviving (cycles P P) (omitted (pop P) m))
    (h : Matches S L) (same : ∀ p ∈ S, c (p.1.1,p.2.2) = c (p.1.2,p.2.1)) :
    (S.image rot).card ≤ 2*1016868*L.card*(2*m) := by
  let T (r : F) := S.filter fun p => c (p.1.1,p.2.2) = r
  have cover : S.image rot ⊆ (L.image c).biUnion fun r => (T r).image rot := by
    intro g hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem c (h p hp).2.1,
      mem_image_of_mem _ (mem_filter.mpr ⟨hp,rfl⟩)⟩
  have count (r : F) (_hr : r ∈ L.image c) :
      ((T r).image rot).card ≤ 2*1016868*(L.filter fun z => c z = r).card*(2*m) := by
    refine chart.clean data hr ht hm ((filter_subset _ _).trans sub)
      (small r) ((filter_subset _ _).trans hs) ?_
    intro p hp
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    obtain ⟨ne,a,b⟩ := h p hp
    exact ⟨ne,mem_filter.mpr ⟨a,eq⟩,mem_filter.mpr ⟨b,(same p hp).symm.trans eq⟩⟩
  have map : Set.MapsTo c (L : Set (Plane K × Plane K)) (L.image c) :=
    fun _ hp => mem_image_of_mem _ hp
  refine ((card_le_card cover).trans card_biUnion_le).trans ((sum_le_sum count).trans_eq ?_)
  rw [← sum_mul,← mul_sum,← card_eq_sum_card_fiberwise map]

end Erdos657.Geometry
