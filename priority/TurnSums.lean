import RichDomains

/-!
# Summing over repeated comparisons
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {ι : Type} {U : Finset ι} {X : ι → Plane K}
  {E : Finset (PairSite K)} {H : ℕ} {B : Plane K → ι}

abbrev freqSet (E : Finset (PairSite K)) (H : ℕ) :=
  (couples E).filter fun p => H < frequency E p

theorem slot (inv : Function.LeftInverse B X) {z : Plane K} (hz : z ∈ U.image X) :
    B z ∈ U ∧ X (B z) = z := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  rw [inv i]
  exact ⟨hi,rfl⟩

theorem roots (sub : E ⊆ U.image X ×ˢ U.image X) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (inv : Function.LeftInverse B X) {p : Quad K} (hp : p ∈ couples E) :
    B p.1.1 ∈ domain U X (spin p) ∧ B p.1.2 ∈ domain U X (spin p) ∧
      dest U X (spin p) (B p.1.1) = B p.2.2 ∧ dest U X (spin p) (B p.1.2) = B p.2.1 ∧
      X (B p.1.1) = p.1.1 ∧ X (B p.1.2) = p.1.2 ∧
      X (B p.2.1) = p.2.1 ∧ X (B p.2.2) = p.2.2 := by
  obtain ⟨h,h'⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hx,ex⟩ := slot inv (mem_product.mp (sub h)).1
  obtain ⟨hy,ey⟩ := slot inv (mem_product.mp (sub h)).2
  obtain ⟨hw,ew⟩ := slot inv (mem_product.mp (sub h')).1
  obtain ⟨hz,ez⟩ := slot inv (mem_product.mp (sub h')).2
  have l : Hit (spin p) (X (B p.1.1)) (X (B p.2.2)) := by
    rw [ex,ez]; exact (spin_hits p (ne _ h)).1
  have r : Hit (spin p) (X (B p.1.2)) (X (B p.2.1)) := by
    rw [ey,ew]; exact (spin_hits p (ne _ h)).2
  exact ⟨mem_domain hx hz l,mem_domain hy hw r,dest_eq inv.injective hx hz l,
    dest_eq inv.injective hy hw r,ex,ey,ew,ez⟩

def tally (B : Plane K → ι) (f : Turn K → ι → ℝ) (p : Quad K) :=
  f (spin p) (B p.1.1) + f (spin p) (B p.1.2)


theorem freq_sum (sub : E ⊆ U.image X ×ˢ U.image X) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (inv : Function.LeftInverse B X) (H : ℕ) {f : Turn K → ι → ℝ} (nn : ∀ g x, 0 ≤ f g x) :
    (∑ p ∈ freqSet E H, tally B f p) ≤
      2 * ∑ g ∈ family E H, (domain U X g).card * ∑ x ∈ domain U X g, f g x := by
  have maps : Set.MapsTo spin (freqSet E H : Set (Quad K)) (family E H) :=
    fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to maps,mul_sum]
  refine sum_le_sum fun g _ => ?_
  let S := (freqSet E H).filter fun p => spin p = g
  let T := domain U X g
  let r (p : Quad K) := (B p.1.1,B p.1.2)
  have rep (p : Quad K) (hp : p ∈ S) : r p ∈ T ×ˢ T ∧
      p = ((X (r p).1,X (r p).2),(X (dest U X g (r p).2),X (dest U X g (r p).1))) := by
    obtain ⟨h,e⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,eq,eq',ex,ey,ew,ez⟩ := roots sub ne inv (mem_filter.mp h).1
    unfold T r
    dsimp only
    rw [← e,eq,eq',ex,ey,ew,ez]
    exact ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩
  have inj : Set.InjOn r S := by
    intro p hp q hq e
    exact (rep p hp).2.trans ((congrArg
      (fun z : ι × ι => ((X z.1,X z.2),(X (dest U X g z.2),X (dest U X g z.1)))) e).trans
        (rep q hq).2.symm)
  have incl : S.image r ⊆ T ×ˢ T := image_subset_iff.mpr fun p h => (rep p h).1
  calc
    _ = ∑ z ∈ S.image r, (f g z.1 + f g z.2) := by
      rw [sum_image inj]
      exact sum_congr rfl fun p hp => by rw [tally,(mem_filter.mp hp).2]
    _ ≤ ∑ z ∈ T ×ˢ T, (f g z.1 + f g z.2) :=
      sum_le_sum_of_subset_of_nonneg incl fun _ _ _ => add_nonneg (nn _ _) (nn _ _)
    _ = _ := by
      simp only [sum_product,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      unfold T
      ring


theorem twice_sum (sub : E ⊆ U.image X ×ˢ U.image X) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (symm : ∀ e ∈ E, e.swap ∈ E) (inv : Function.LeftInverse B X)
    (H : ℕ) {f : Turn K → ι → ℝ} (nn : ∀ g x, 0 ≤ f g x) :
    (∑ p ∈ twice E H, (tally B f p + tally B f (rev p))) ≤
      4 * ∑ g ∈ family E H, (domain U X g).card * ∑ x ∈ domain U X g, f g x := by
  have a : twice E H ⊆ freqSet E H := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  have b : (twice E H).image rev ⊆ freqSet E H := by
    refine image_subset_iff.mpr fun p hp => ?_
    exact mem_filter.mpr ⟨couples_rev symm (mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
  have c (p : Quad K) : 0 ≤ tally B f p := add_nonneg (nn _ _) (nn _ _)
  have inj : Function.Injective (rev (K := K)) := Function.LeftInverse.injective rev_rev
  have e := freq_sum sub ne inv H nn
  rw [sum_add_distrib,← sum_image inj.injOn]
  exact (add_le_add ((sum_le_sum_of_subset_of_nonneg a (fun p _ _ => c p)).trans e)
    ((sum_le_sum_of_subset_of_nonneg b (fun p _ _ => c p)).trans e)).trans_eq (by ring)

theorem source_sum (sub : E ⊆ U.image X ×ˢ U.image X) (pr : Proper (U.image X))
    (inv : Function.LeftInverse B X) (H : ℕ) {f : ι → ι → ℝ} (nn : ∀ x y, 0 ≤ f x y) :
    (∑ p ∈ twice E H, f (B p.1.1) (B p.1.2)) ≤
      U.card * (∑ x ∈ U, ∑ y ∈ U, f x y) := by
  let A := U.image X
  have incl : twice E H ⊆ cycles A A := (filter_subset _ _).trans (couples_sub sub)
  have maps : Set.MapsTo Prod.fst (twice E H : Set (Quad K)) ↑(A ×ˢ A) :=
    fun _ h => (mem_product.mp (mem_filter.mp (incl h)).1).1
  have h (e : PairSite K) :
      ((twice E H).filter fun p => p.1 = e).card ≤ U.card := by
    have u := cycles_source pr {e}
    simp only [mem_singleton,card_singleton,one_mul] at u
    exact (card_le_card (filter_subset_filter _ incl)).trans (u.trans card_image_le)
  rw [← sum_fiberwise_of_maps_to maps]
  have per (e : PairSite K) (_ : e ∈ A ×ˢ A) :
      (∑ p ∈ (twice E H).filter (fun p => p.1 = e), f (B p.1.1) (B p.1.2)) ≤
        U.card * f (B e.1) (B e.2) := by
    refine (sum_le_sum (g := fun _ => f (B e.1) (B e.2)) fun p hp => ?_).trans ?_
    · rw [(mem_filter.mp hp).2]
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h e)) (nn _ _)
  refine (sum_le_sum per).trans_eq ?_
  rw [← mul_sum,sum_product]
  unfold A
  rw [sum_image inv.injective.injOn]
  simp_rw [sum_image inv.injective.injOn,inv _]

end Erdos657.Geometry
