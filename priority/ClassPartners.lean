import DigitChild

/-!
# Large partner classes for each coordinate

The spread condition supplies many partners of one representative.
One joint digit class receives many of these partners. The ultrametric
inequality then gives the same radius for the entire rectangle of sites.
The chosen class may differ between the two coordinates.
-/
noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} [NumberField (complexField K)]
  {S A : Finset (Plane K)} {p : Prime K} {r s : ℤᵐ⁰} {M C : ℕ}

private theorem partner_at {B : ℕ} {f : Plane K → ℤᵐ⁰} {t : ℤᵐ⁰}
    (a : Active S p r s C M) (ha : A ∈ digits S p r s)
    (count : (digits S p r s).card ≤ B) (pos : 0 < A.card)
    (h : Ultra f) (spread : SpreadAt S f t M)
    (inside : ∀ U ∈ digits S p r s, ∀ x ∈ U, ∀ y ∈ U, f (x-y) < t) :
    ∃ U ∈ digits S p r s, S.card ≤ U.card*(M*B) ∧ ∀ x ∈ A, ∀ z ∈ U, f (z-x) = t := by
  obtain ⟨o,ho⟩ := card_pos.mp pos
  have hs := digit_subset ha ho
  have hn := pos.trans_le (card_le_card (digit_subset ha))
  let Q := S.filter fun y => f (y-o) = t
  have many : S.card ≤ Q.card * M := spread.2.2 _ hs
  choose! sel hsel hin using digit_cover a
  obtain ⟨U,hU,large⟩ := branch_fibre Q _ sel many hn count
    (fun y hy => hsel y (mem_filter.mp hy).1)
  let _ : DecidablePred (fun y => sel y = U) := fun _ => Classical.propDecidable _
  refine ⟨U,hU,large.trans (Nat.mul_le_mul_right _ (card_le_card ?_)),?_⟩
  · intro y hy
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    rw [← ey]
    exact hin y (mem_filter.mp hy).1
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (hn.trans_le large))
  obtain ⟨hw,ew⟩ := mem_filter.mp hw
  obtain ⟨hw,level⟩ := mem_filter.mp hw
  have hwU : w ∈ U := ew ▸ hin w hw
  intro x hx z hz
  have e : f (x-w) = t := (h.swap x w).trans
    ((h.long_side ((inside A ha x hx o ho).trans_eq level.symm)).trans level)
  exact (h.swap z x).trans ((h.long_side ((inside U hU z hz w hwU).trans_eq e.symm)).trans e)

theorem class_partners {B : ℕ} (a : Active S p r s C M) (ha : A ∈ digits S p r s)
    (count : (digits S p r s).card ≤ B) (pos : 0 < A.card) :
    (∃ U ∈ digits S p r s, S.card ≤ U.card*(M*B) ∧
      ∀ x ∈ A, ∀ z ∈ U, radius p (z-x) = r) ∧
    (∃ U ∈ digits S p r s, S.card ≤ U.card*(M*B) ∧
      ∀ x ∈ A, ∀ z ∈ U, (radius p ∘ mirror) (z-x) = s) := by
  exact ⟨partner_at a ha count pos (ultra_radius p) a.1
    (fun _ ht _ hx _ hy => (digit_inside ht hx hy).1),
    partner_at a ha count pos (ultra_mirror p) a.2.1
    (fun _ ht _ hx _ hy => (digit_inside ht hx hy).2)⟩

#print axioms class_partners

end Erdos657.Lower.LocalSites
