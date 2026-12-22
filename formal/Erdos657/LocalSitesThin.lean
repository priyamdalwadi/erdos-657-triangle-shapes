import Erdos657.LocalSitesLabels

/-!
# Local balls when one coordinate has small first-digit fibers

Assume one coordinate is in a ball and its open subballs are small. For
the other coordinate suppose at each radius, in the presence of a large
closed ball, all the other closed balls are small. Every large ball is
then recognized by a threshold on the squared length. A single bounded
record works simultaneously at all depths and primes with these properties.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P S : Finset (Plane K)} {C H M : ℕ}
variable {f g : Plane K → ℤᵐ⁰} {mark : Plane K → Fin M}

private theorem change_decision {α : Type*} {p : α → Prop} {a b : DecidablePred p}
    {U V : Finset α} (h : @Finset.filter α p a U ⊆ V) : @Finset.filter α p b U ⊆ V := by
  rwa [Subsingleton.elim b a]

structure Ultra (g : Plane K → ℤᵐ⁰) : Prop where
  zero : g 0 = 0
  sub : ∀ a b r, g a ≤ r → g b ≤ r → g (a-b) ≤ r

def ball (S : Finset (Plane K)) (g : Plane K → ℤᵐ⁰) (x : Plane K) (r : ℤᵐ⁰) :=
  S.filter fun y => g (y-x) ≤ r

theorem Ultra.diameter (h : Ultra g) {x y z : Plane K} {r : ℤᵐ⁰}
    (hy : y ∈ ball S g x r) (hz : z ∈ ball S g x r) : g (y-z) ≤ r := by
  simpa only [sub_sub_sub_cancel_right] using h.sub (y-x) (z-x) r
    (mem_filter.mp hy).2 (mem_filter.mp hz).2

/-- The thresholds are relative to the population S. -/
def Thin (S : Finset (Plane K)) (f g : Plane K → ℤᵐ⁰) (C H : ℕ) : Prop :=
  ∃ R : ℤᵐ⁰, 0 < R ∧ (∀ x ∈ S, ∀ y ∈ S, f (y-x) ≤ R) ∧
    (∀ x ∈ S, (S.filter fun y => f (y-x) < R).card *
      (2 * errorFactor (C*H+1) H) ≤ S.card) ∧
    ∀ x ∈ S, ∀ r, S.card ≤ H*(ball S g x r).card →
      ∀ y ∈ S, y ∉ ball S g x r →
        (ball S g y r).card * (2 * errorFactor (C*H+1) H) ≤ S.card

private theorem recognize_ball (sub : S ⊆ P) (hg : Ultra g)
    {q : K → ℤᵐ⁰} (hq : ∀ v, q (Heron.sq v) = f v * g v)
    {R : ℤᵐ⁰} (pos : 0 < R) (top : ∀ x ∈ S, ∀ y ∈ S, f (y-x) ≤ R)
    (small : ∀ x ∈ S, (S.filter fun y => f (y-x) < R).card *
      (2 * errorFactor (C*H+1) H) ≤ S.card)
    {x : Plane K} {r : ℤᵐ⁰} (big : S.card ≤ H*(ball S g x r).card)
    (far : ∀ y ∈ S, y ∉ ball S g x r →
      (ball S g y r).card * (2 * errorFactor (C*H+1) H) ≤ S.card) :
    Recognized S (allLabels P) lengthLabel (C*H+1) H (ball S g x r) := by
  let T := (allLabels P).filter fun d => q d ≤ R*r
  refine ⟨filter_subset _ _,big,T,filter_subset _ _,?_,?_⟩
  · intro y hy z hz
    have h₁ := (mem_filter.mp hy).1
    have h₂ := (mem_filter.mp hz).1
    refine mem_filter.mpr ⟨label_mem (sub h₁) (sub h₂),?_⟩
    rw [lengthLabel,hq]
    exact mul_le_mul (top y h₁ z h₂) (hg.diameter hz hy) zero_le zero_le
  intro y hy hn
  let U := S.filter fun z => f (z-y) < R
  have cov : (S.filter fun z => lengthLabel y z ∈ T) ⊆ U ∪ ball S g y r := by
    intro z hz
    obtain ⟨hz,ht⟩ := mem_filter.mp hz
    by_cases h : f (z-y) < R
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    have hle := (mem_filter.mp ht).2
    rw [lengthLabel,hq,le_antisymm (top y hy z hz) (le_of_not_gt h)] at hle
    exact mem_union_right _ (mem_filter.mpr ⟨hz,le_of_mul_le_mul_left hle pos⟩)
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card (t := U ∪ ball S g y r) ?_)) ?_
  · exact change_decision cov
  refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
  have h₁ : U.card * (2*errorFactor (C*H+1) H) ≤ S.card := small y hy
  linarith only [h₁,far y hy hn]

/-- The union of all small balls about one pin has size bounded by the
largest one, even when there are arbitrarily many levels. -/
theorem few_small_balls (S : Finset (Plane K)) (g : Plane K → ℤᵐ⁰) (x : Plane K) (H : ℕ) :
    (S.filter fun z => H*(ball S g x (g (z-x))).card < S.card).card * H ≤ S.card := by
  let A := S.filter fun z => H*(ball S g x (g (z-x))).card < S.card
  change A.card * H ≤ _
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨z,hz,hmax⟩ := exists_max_image A (fun y => g (y-x)) h
  have sub : A ⊆ ball S g x (g (z-x)) := by
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hmax y hy⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (mem_filter.mp hz).2.le

theorem Thin.weak_cells (thin : Thin S f g C H) (sub : S ⊆ P) (hg : Ultra g)
    {q : K → ℤᵐ⁰} (hq : ∀ v, q (Heron.sq v) = f v * g v)
    (known : Known mark S) (read : Reads P S C H mark)
    {x : Plane K} (hx : x ∈ S) :
    (S.filter fun z => ¬ (cells P mark f (· ≤ ·) x z ∧
      cells P mark g (· ≤ ·) x z)).card * H ≤ 2*S.card := by
  obtain ⟨R,pos,top,small,far⟩ := thin
  let A := S.filter fun z => f (z-x) < R
  let B := S.filter fun z => H*(ball S g x (g (z-x))).card < S.card
  have cov : (S.filter fun z => ¬ (cells P mark f (· ≤ ·) x z ∧
      cells P mark g (· ≤ ·) x z)) ⊆ A ∪ B := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    by_contra bad
    have ha : ¬ f (z-x) < R := fun h => bad (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩))
    have hb : S.card ≤ H*(ball S g x (g (z-x))).card := le_of_not_gt
      fun h => bad (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
    have recognized := recognize_ball sub hg hq pos top small hb (far x hx _ hb)
    have xmem : x ∈ ball S g x (g (z-x)) :=
      mem_filter.mpr ⟨hx,by rw [sub_self,hg.zero]; exact zero_le⟩
    have zmem : z ∈ ball S g x (g (z-x)) := mem_filter.mpr ⟨hz,le_rfl⟩
    apply hn
    refine ⟨?_,?_⟩
    · unfold cells
      rw [le_antisymm (top x hx z hz) (le_of_not_gt ha)]
      exact ⟨fun u _ he => top u (known x hx u he) x hx,
        fun v _ he => top v (known z hz v he) z hz⟩
    · exact ⟨fun u _ he => hg.diameter xmem (read _ recognized x xmem u he),
        fun v _ he => hg.diameter zmem (read _ recognized z zmem v he)⟩
  have h₀ : H ≤ 2*errorFactor (C*H+1) H := by
    unfold errorFactor
    have h := Nat.mul_le_mul_right (H^2) (show 1 ≤ 16*(C*H+1) by omega)
    nlinarith
  have h₁ : A.card * H ≤ S.card := (Nat.mul_le_mul_left _ h₀).trans (small x hx)
  have h₂ : B.card * H ≤ S.card := few_small_balls S g x H
  refine (Nat.mul_le_mul_right _ ((card_le_card cov).trans (card_union_le _ _))).trans ?_
  rw [add_mul,two_mul]
  exact Nat.add_le_add h₁ h₂

end Erdos657.Lower.LocalSites
