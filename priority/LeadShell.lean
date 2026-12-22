import LeadBall

/-!
# Exterior shells between two frequent radii

Choose the annulus between the two balls centered at a pin of a majority
population. A higher quantile controls the outer loss. The intermediate
quantile leaves enough sites outside the smaller ball. Every remaining
site sees a single radius against the entire inner population.
-/
noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {f : Plane K → ℤᵐ⁰}
  {o : Plane K} {r s t : ℤᵐ⁰} {m k l : ℕ}

private theorem shell_size {α : Type*} [DecidableEq α] {A B X : Finset α} (h₁ : A ⊆ B) (h₂ : B ⊆ X)
    (ha : X.card < (X \ A).card * k) (hb : (X \ B).card * l ≤ X.card)
    (hkl : 2*k ≤ l) : X.card < (B \ A).card * (2*k) := by
  have e : (X \ A).card = (B \ A).card + (X \ B).card := by
    have h3 := card_sdiff_add_card_eq_card h₁
    have h4 := card_sdiff_add_card_eq_card h₂
    have h5 := card_sdiff_add_card_eq_card (h₁.trans h₂)
    omega
  rw [e,add_mul] at ha
  linarith only [ha,(Nat.mul_le_mul_left (X \ B).card hkl).trans hb]

private theorem majority_loss (h : Ultra f) (sub : T ⊆ P)
    (big : P.card < 2*T.card) (small : ∀ x ∈ T, f (x-o) ≤ t)
    (outer : ∃ z ∈ P, (P.card - (ball P f z t).card) * l ≤ P.card)
    (hl : 2 ≤ l) :
    (P \ ball P f o t).card * l ≤ P.card := by
  obtain ⟨z,_,hz⟩ := outer
  have meet : ∃ x ∈ T, x ∈ ball P f z t := by
    by_contra! bad
    have hsub : T ⊆ P \ ball P f z t := fun x hx => mem_sdiff.mpr ⟨sub hx,bad x hx⟩
    have hcount := Nat.mul_le_mul (card_le_card hsub) hl
    rw [card_sdiff_of_subset (show ball P f z t ⊆ P from filter_subset _ _)] at hcount
    exact big.not_ge ((Nat.mul_comm _ _).le.trans (hcount.trans hz))
  obtain ⟨x,hx,hxz⟩ := meet
  have cover : ball P f z t ⊆ ball P f o t := by
    intro y hy
    have ha := h.diameter hy hxz
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(h.tri y o x).trans
      (max_le ha ((h.swap o x).le.trans (small x hx)))⟩
  rw [card_sdiff_of_subset (show ball P f o t ⊆ P from filter_subset _ _)]
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (card_le_card cover) P.card)).trans hz

private theorem shell_by_loss (h : Ultra f)
    (small : ∀ x ∈ T, f (x-o) ≤ r) (hrt : r ≤ t)
    (ha : P.card < (P.card - (ball P f o r).card) * k)
    (hb : (P \ ball P f o t).card * l ≤ P.card) (hkl : 2*k ≤ l) :
    ∃ A ⊆ P, P.card < A.card * (2*k) ∧
      (∀ x ∈ A, ∀ y ∈ T, f (x-y) = f (x-o)) ∧
      (∀ x ∈ A, r < f (x-o) ∧ f (x-o) ≤ t) := by
  let A := ball P f o t \ ball P f o r
  have sub : ball P f o t ⊆ P := filter_subset _ _
  have inc : ball P f o r ⊆ ball P f o t := by
    intro x hx
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,e.trans hrt⟩
  have bounds : ∀ x ∈ A, r < f (x-o) ∧ f (x-o) ≤ t := by
    intro x hx
    obtain ⟨ht,hr⟩ := mem_sdiff.mp hx
    exact ⟨lt_of_not_ge fun e => hr (mem_filter.mpr ⟨sub ht,e⟩),(mem_filter.mp ht).2⟩
  rw [← card_sdiff_of_subset (inc.trans sub)] at ha
  refine ⟨A,sdiff_subset.trans sub,shell_size inc sub ha hb hkl,?_,bounds⟩
  intro x hx y hy
  exact h.long_side ((small y hy).trans_lt (bounds x hx).1)

/-- Only the losses at the two upper quantiles enter the annulus count. -/
theorem lead_shell (h : Ultra f) (_hn : 0 < P.card) (sub : T ⊆ P)
    (big : P.card < 2*T.card) (ho : o ∈ T) (small : ∀ x ∈ T, f (x-o) ≤ r)
    (_a : Quantile P f m r) (b : Quantile P f k s) (c : Quantile P f l t)
    (hrs : r < s) (hst : s ≤ t) (hkl : 2*k ≤ l) (hk : 3 ≤ k) :
    ∃ A ⊆ P, P.card < A.card * (2*k) ∧
      (∀ x ∈ A, ∀ y ∈ T, f (x-y) = f (x-o)) ∧
      (∀ x ∈ A, r < f (x-o) ∧ f (x-o) ≤ t) := by
  have hrt := hrs.le.trans hst
  exact shell_by_loss h small hrt (b.2 r hrs o (sub ho))
    (majority_loss h sub big (fun x hx => (small x hx).trans hrt) c.1 (by omega)) hkl

#print axioms lead_shell

end Erdos657.Lower.LocalSites
