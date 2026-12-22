import Erdos657.Places

/-!
# Recovering an individual finite valuation from two site labels

The radii below use multiplicative valuations. Within each of the two label
classes we compare the displacements from its marked endpoint to the given
edge. A strict bound in either coordinate suffices. Weak bounds in both
coordinates also suffice because the product is determined by the length.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites

open Finset NumberField IsDedekindDomain
open scoped WithZero

variable {K : Subfield ℝ} {P : Finset (Plane K)} {M : ℕ}

def mirror (x : Plane K) : Plane K := (x.1, -x.2)

theorem mirror_sub (x y : Plane K) : mirror (x - y) = mirror x - mirror y := by
  ext <;> simp [mirror]
  ring

theorem norm_product (x : Plane K) : cmul x (mirror x) = (Heron.sq x, 0) := by
  apply Prod.ext <;> simp only [mirror, cmul, Heron.sq] <;> ring

variable [NumberField (complexField K)]

abbrev Prime (K : Subfield ℝ) [NumberField (complexField K)] :=
  HeightOneSpectrum (𝓞 (complexField K))

def radius (p : Prime K) (x : Plane K) : ℤᵐ⁰ :=
  p.valuation (complexField K) (complexCode x)

theorem radius_ne (p : Prime K) {x} (hx : x ∈ firstGaps P) : radius p x ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr (complexCode_gap hx)

theorem mirror_ne (p : Prime K) {x} (hx : x ∈ firstGaps P) : radius p (mirror x) ≠ 0 := by
  apply (Valuation.ne_zero_iff _).mpr
  apply complexCode_ne_zero
  intro he
  have hz : x = 0 := by simpa [mirror] using! congrArg mirror he
  exact (complexCode_gap hx) (by rw [hz, complexCode_zero])

theorem same_product (p : Prime K) {x y : Plane K} (h : Heron.sq x = Heron.sq y) :
    radius p x * radius p (mirror x) = radius p y * radius p (mirror y) := by
  unfold radius
  rw [← map_mul, ← map_mul, ← complexCode_cmul, ← complexCode_cmul,
    norm_product, norm_product, h]

omit [NumberField (complexField K)] in
/-- The endpoint cells each lie in the indicated ball around their endpoint. -/
def cells (P : Finset (Plane K)) (mark : Plane K → Fin M) (a : Plane K → ℤᵐ⁰)
    (R : ℤᵐ⁰ → ℤᵐ⁰ → Prop) (x z : Plane K) : Prop :=
  (∀ u ∈ P, mark u = mark x → R (a (x-u)) (a (z-x))) ∧
  (∀ v ∈ P, mark v = mark z → R (a (z-v)) (a (z-x)))

/-- A purely local test on a marked partition. -/
def covered (P : Finset (Plane K)) (mark : Plane K → Fin M) (p : Prime K)
    (x z : Plane K) : Prop :=
  cells P mark (radius p) (· < ·) x z ∨
  cells P mark (radius p ∘ mirror) (· < ·) x z ∨
  (cells P mark (radius p) (· ≤ ·) x z ∧ cells P mark (radius p ∘ mirror) (· ≤ ·) x z)

variable {mark : Plane K → Fin M} {p : Prime K} {x z u v : Plane K}

private theorem strict {g : Plane K → Plane K} (hg : ∀ s t, g (s-t) = g s - g t)
    (hu : u ∈ P) (hv : v ∈ P) (hu' : mark u = mark x) (hv' : mark v = mark z)
    (h : cells P mark (radius p ∘ g) (· < ·) x z) :
    radius p (g (v-u)) = radius p (g (z-x)) := by
  have lt : radius p (g ((z-x) - (v-u))) < radius p (g (z-x)) := by
    rw [sub_sub_sub_comm, hg (z-v), radius, complexCode_sub]
    exact (p.valuation _).map_sub_lt (h.2 v hv hv') (h.1 u hu hu')
  rw [hg (z-x), radius, complexCode_sub] at lt
  simpa only [sub_sub_cancel] using! (p.valuation _).map_sub_eq_of_lt_left lt

private theorem weak {g : Plane K → Plane K} (hg : ∀ s t, g (s-t) = g s - g t)
    (hu : u ∈ P) (hv : v ∈ P) (hu' : mark u = mark x) (hv' : mark v = mark z)
    (h : cells P mark (radius p ∘ g) (· ≤ ·) x z) :
    radius p (g (v-u)) ≤ radius p (g (z-x)) := by
  have le : radius p (g ((z-x) - (v-u))) ≤ radius p (g (z-x)) := by
    rw [sub_sub_sub_comm, hg (z-v), radius, complexCode_sub]
    exact (p.valuation _).map_sub_le (h.2 v hv hv') (h.1 u hu hu')
  rw [hg (z-x), radius, complexCode_sub] at le
  simpa only [sub_sub_cancel] using! (p.valuation _).map_sub_le
    (show radius p (g (z-x)) ≤ radius p (g (z-x)) from le_rfl) le

/-- On a covered edge, the labels and squared length force one valuation.
The comparison edge can be arbitrary, even uncovered. -/
theorem determined (hx : x ∈ P) (hz : z ∈ P) (hxz : x ≠ z)
    (hu : u ∈ P) (hv : v ∈ P) (hu' : mark u = mark x) (hv' : mark v = mark z)
    (hs : Heron.sq (v-u) = Heron.sq (z-x)) (hc : covered P mark p x z) :
    radius p (v-u) = radius p (z-x) := by
  have hb := mirror_ne p (gap_mem hx hz hxz)
  have eq := same_product p hs
  rcases hc with h | h | ⟨h₁,h₂⟩
  · exact strict (g := id) (fun _ _ => rfl) hu hv hu' hv' h
  · rw [strict mirror_sub hu hv hu' hv' h] at eq
    exact mul_right_cancel₀ hb eq
  · have ha : radius p (v-u) ≤ radius p (z-x) :=
      weak (g := id) (fun _ _ => rfl) hu hv hu' hv' h₁
    have hbb := weak mirror_sub hu hv hu' hv' h₂
    refine ha.eq_or_lt.resolve_right ?_
    intro hlt
    exact (ne_of_lt ((mul_le_mul_of_nonneg_left hbb zero_le).trans_lt
      (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr hb)))) eq

/-- Shift an integer valuation by one offset valid for the whole sample. -/
def offset (P : Finset (Plane K)) (p : Prime K) : ℤ :=
  ∑ x ∈ firstGaps P, |WithZero.log (radius p x)|

def test (P : Finset (Plane K)) (p : Prime K) (x : Plane K) : ℕ :=
  (offset P p - WithZero.log (radius p x)).toNat

theorem test_eq (p : Prime K) {x} (hx : x ∈ firstGaps P) :
    (test P p x : ℤ) = offset P p - WithZero.log (radius p x) := by
  apply Int.toNat_of_nonneg
  exact sub_nonneg.mpr ((le_abs_self _).trans
    (single_le_sum (fun i _ => abs_nonneg (WithZero.log (radius p i))) hx))

theorem test_products (P : Finset (Plane K)) (p : Prime K) : OnProducts P (test P p) :=
  products_of_valuation p _ (offset P p) fun _ hx => test_eq p hx

theorem radius_of_test (p : Prime K) {x y} (hx : x ∈ firstGaps P) (hy : y ∈ firstGaps P)
    (he : test P p x = test P p y) : radius p x = radius p y := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) he
  rw [test_eq p hx, test_eq p hy, sub_right_inj] at h
  simpa only [WithZero.exp_log (radius_ne p hx), WithZero.exp_log (radius_ne p hy)]
    using congrArg WithZero.exp h

section Compression

/-- A finite sample needs only one distinguishing test per separable pair,
even if the family of possible places is infinite. -/
private theorem finite_tests {α ι : Type} (S : Finset α) (f : ι → α → ℕ) :
    ∃ fs : List (α → ℕ), (∀ g ∈ fs, ∃ i, g = f i) ∧
      ∀ x ∈ S, ∀ y ∈ S, (∀ g ∈ fs, g x = g y) → ∀ i, f i x = f i y := by
  classical
  let D := (S ×ˢ S).filter fun a => ∃ i, f i a.1 ≠ f i a.2
  have witness (a : D) : ∃ i, f i a.val.1 ≠ f i a.val.2 := (mem_filter.mp a.property).2
  choose k hk using witness
  refine ⟨D.attach.toList.map (fun a => f (k a)), ?_, ?_⟩
  · intro g hg
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨k a, rfl⟩
  intro x hx y hy equal i
  by_contra ne
  let a : D := ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, i, ne⟩⟩
  exact hk a (equal _ (List.mem_map.mpr ⟨a, by simp, rfl⟩))

private def agrees (P : Finset (Plane K)) (mark : Plane K → Fin M)
    (i j : Fin M) (r : K) (f : Plane K → ℕ) (a : ℕ) :=
  ∀ x ∈ P, ∀ z ∈ P, x ≠ z → mark x = i → mark z = j → Heron.sq (z-x) = r → f (z-x) = a

open scoped Classical in
private def answer (P : Finset (Plane K)) (mark : Plane K → Fin M)
    (i j : Fin M) (r : K) (f : Plane K → ℕ) : Option ℕ :=
  if h : ∃ a, agrees P mark i j r f a then some h.choose else none

omit [NumberField (complexField K)] in
private theorem answer_correct (hx : x ∈ P) (hz : z ∈ P) (hne : x ≠ z)
    {f : Plane K → ℕ} {a : ℕ}
    (h : answer P mark (mark x) (mark z) (Heron.sq (z-x)) f = some a) : f (z-x) = a := by
  unfold answer at h
  split at h
  · rename_i h'
    rw [← Option.some.inj h]
    exact h'.choose_spec x hx z hz hne rfl rfl rfl
  · contradiction

private theorem answered (hx : x ∈ P) (hz : z ∈ P)
    (h : covered P mark p x z) :
    (answer P mark (mark x) (mark z) (Heron.sq (z-x)) (test P p)).isNone = false := by
  have ok : ∃ a, agrees P mark (mark x) (mark z) (Heron.sq (z-x)) (test P p) a := by
    refine ⟨test P p (z-x), ?_⟩
    intro u hu v hv huv hu' hv' hs
    by_cases hne : x = z
    · have hbad := gap_nonzero (gap_mem hu hv huv)
      exact (hbad (by rw [hs, hne]; simp [Heron.sq])).elim
    unfold test
    rw [determined hx hz hne hu hv hu' hv' hs h]
  simp [answer, ok]

end Compression

open scoped Classical in
/-- A common partition and an exceptional set. The local requirement concerns
balls only. No decoder or choice of a finite list of tests is part of it. -/
structure Cover (P : Finset (Plane K)) (M : ℕ) where
  mark : Plane K → Fin M
  exc : Finset (Plane K)
  sub : exc ⊆ P
  small : exc.card * 10000 ≤ P.card
  omitted : Finset (Prime K)
  sparse : ∀ x ∈ P, x ∉ exc → ∀ p ∉ omitted,
    (P.filter fun z => ¬ covered P mark p x z).card * 4000 ≤ P.card

theorem Cover.decoder (A : Cover P M) :
    ∃ D : SiteTests P M, ∀ x ∈ firstGaps P, ∀ y ∈ firstGaps P,
      (∀ f ∈ D.tests, f x = f y) → ∀ p ∉ A.omitted, radius p x = radius p y := by
  classical
  obtain ⟨fs, hfs, sep⟩ := finite_tests (firstGaps P)
    (fun p : {p : Prime K // p ∉ A.omitted} => test P p.val)
  refine ⟨{mark := A.mark, exc := A.exc, sub := A.sub, small := A.small,
           tests := fs, products := ?_, read := answer P A.mark, honest := ?_, failures := ?_},
    ?_⟩
  · intro f hf
    obtain ⟨p, rfl⟩ := hfs _ hf
    exact test_products P p.val
  · intro x hx z hz hne f _ j hj
    exact answer_correct hx hz hne hj
  · intro x hx he f hf
    obtain ⟨p, rfl⟩ := hfs _ hf
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (A.sparse x hx he _ p.property)
    intro z hz
    obtain ⟨hz, fail⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hz, fun h => ?_⟩
    exact Bool.false_ne_true ((answered hx hz h).symm.trans fail)
  · intro x hx y hy he p hp
    exact radius_of_test p hx hy (sep x hx y hy he ⟨p,hp⟩)

end Erdos657.Lower.LocalSites
