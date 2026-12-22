import LeadRising

/-!
# Finitely many increases of the leading radius at prescribed masses
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

private theorem forgetUpChoice {α : Type} {U : Finset α} {f : α → Prop}
    {a b : DecidablePred f} (x : α) (h : x ∈ @Finset.filter α f a U) : x ∈ @Finset.filter α f b U := by
  rwa [Subsingleton.elim b a]

private theorem forgetUpCard {α : Type} {U : Finset α} {f : α → Prop}
    {a b : DecidablePred f} {n : ℕ} (h : (@Finset.filter α f a U).card ≤ n) :
    (@Finset.filter α f b U).card ≤ n := by
  rwa [Subsingleton.elim b a]

theorem rising_depth (C J : ℕ) (d : ℕ → ℕ) :
    ∃ L : ℕ, ∀ K : Subfield ℝ, ∀ [NumberField (complexField K)] (P : Finset (Plane K)),
    0 < P.card → Proper P → (distances P).card ≤ C * P.card →
    ∀ p : Prime K, ∀ T ⊆ P, ∀ o ∈ T, ∀ b : ℤᵐ⁰, 0 < b →
    (∀ x ∈ P, P.card ≤ (T.filter fun y =>
        (radius p ∘ mirror) (x-y) = capped p o b x).card * J) →
    ∀ r : ℕ → ℤᵐ⁰, (∀ i < L, Layer P T p (d i) (r i)) →
    (∀ i j, i < j → j < L → r i < r j) → False := by
  let B := (C+1)*J
  let D (i : ℕ) := d i * B
  obtain ⟨L,stop⟩ := branch_colors B (fun i => (C+1)*D i)
  refine ⟨L,?_⟩
  intro K _ P hn hp hd p T sub o ho b hb hanchor r layer lt
  obtain ⟨S,hs,mem⟩ := branch_products p J hn hp hd
  have pick (i : ℕ) (hi : i < L) :
      ∃ t ∈ S, P.card ≤ (tagSet P p o b (r i) t).card * D i := by
    let A := P.filter fun x => ∀ y ∈ T, radius p (x-y) = r i
    have labels (x) (hx : x ∈ A) : tag p o b x ∈ S := by
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      apply mem _ hx
      refine (hanchor x hx).trans (Nat.mul_le_mul_right _ (card_le_card ?_))
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨sub hy,?_⟩
      rw [product_eq,tag,hx' y hy,hx' o ho,he]
    obtain ⟨t,ht,h⟩ := branch_fibre A S _ (layer i hi).2.2 hn hs labels
    refine ⟨t,ht,h.trans (Nat.mul_le_mul_right _ (card_le_card ?_))⟩
    intro x hx
    have hx' : x ∈ A.filter (fun y => tag p o b y = t) := forgetUpChoice x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx'
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hr o ho,hx'⟩
  choose! f hf he using pick
  exact stop S hs f hf (fun i hi => forgetUpCard (rising_bound hn hp hd hb (fun k hk => (layer k hk).1) lt he i hi))

#print axioms rising_depth


theorem rising_limit (C b : ℕ) (d : ℕ → ℕ) :
    ∃ L n₀ : ℕ, ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b,
    ∀ P : Finset (Plane K), n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ p : Prime K, ∀ T ⊆ P, P.card ≤ 20000*T.card → ∀ r : ℕ → ℤᵐ⁰,
    (∀ i < L, Layer P T p (d i) (r i)) →
    (∀ i j, i < j → j < L → r i < r j) → False := by
  obtain ⟨J,n,_,anchor⟩ := branch_anchor C b
  obtain ⟨L,hL⟩ := rising_depth C J d
  refine ⟨L,n+1,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ p T sub hT
  obtain ⟨o,ho,r,hr,h⟩ := anchor K hK P (by omega) hp hd p T sub hT
  exact hL K P (by omega) hp hd p T sub o ho r hr h

#print axioms rising_limit

end Erdos657.Lower.LocalSites
