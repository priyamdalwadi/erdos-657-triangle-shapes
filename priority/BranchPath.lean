import BranchColors
import BranchRepeat

/-!
# Bounding the depth of a branch with variable mass guarantees
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

variable [NumberField (complexField K)]
  {p : Prime K} {b : ℤᵐ⁰} {o : Plane K} {r : ℕ → ℤᵐ⁰}
  {d : ℕ → ℕ}

private theorem forgetChoice {α : Type} {U : Finset α} {f : α → Prop}
    {a b : DecidablePred f} (x : α) (h : x ∈ @Finset.filter α f a U) : x ∈ @Finset.filter α f b U := by
  rwa [Subsingleton.elim b a]

private theorem forgetCard {α : Type} {U : Finset α} {f : α → Prop}
    {a b : DecidablePred f} {n : ℕ} (h : (@Finset.filter α f a U).card ≤ n) :
    (@Finset.filter α f b U).card ≤ n := by
  rwa [Subsingleton.elim b a]

theorem branch_depth (C J : ℕ) (d : ℕ → ℕ) :
    ∃ L : ℕ, ∀ K : Subfield ℝ, ∀ [NumberField (complexField K)] (P : Finset (Plane K)),
    0 < P.card → Proper P → (distances P).card ≤ C * P.card →
    ∀ p : Prime K, ∀ T ⊆ P, ∀ o ∈ T, ∀ b : ℤᵐ⁰, 0 < b →
    (∀ x ∈ P, P.card ≤ (T.filter fun y =>
        (radius p ∘ mirror) (x-y) = capped p o b x).card * J) →
    ¬ Trace P T p d L := by
  let B := (C+1)*J
  let D (i : ℕ) := d i * B
  obtain ⟨L,stop⟩ := branch_colors B (fun i => (C+1)*D i)
  refine ⟨L,?_⟩
  intro K _ P hn hp hd p T sub o ho b hb hanchor tr
  obtain ⟨r,layer,lt⟩ := tr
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
    have hx' : x ∈ A.filter (fun y => tag p o b y = t) := forgetChoice x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx'
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hr o ho,hx'⟩
  choose! f hf he using pick
  exact stop S hs f hf (fun i hi => forgetCard (tag_bound hn hp hd hb (fun k hk => (layer k hk).1) lt he i hi))

#print axioms branch_depth

end Erdos657.Lower.LocalSites
