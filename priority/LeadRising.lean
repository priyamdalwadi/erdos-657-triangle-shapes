import BranchLimit

/-!
# The exterior argument when the first radii increase
A fixed earlier class now contributes its common second radius. Each
later class sharing the product contributes its own first radius.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

variable [NumberField (complexField K)]
  {p : Prime K} {b : ℤᵐ⁰} {o : Plane K} {r : ℕ → ℤᵐ⁰}
  {d : ℕ → ℕ}

theorem rising_bound (hn : 0 < P.card) (hp : Proper P)
    (hd : (distances P).card ≤ C * P.card) (hb : 0 < b)
    {f : ℕ → ℤᵐ⁰} (hr : ∀ i < L, 0 < r i)
    (lt : ∀ i j, i < j → j < L → r i < r j)
    (h : ∀ i < L, P.card ≤ (tagSet P p o b (r i) (f i)).card * d i)
    (i : ℕ) (hi : i < L) :
    ((Ico (i+1) L).filter fun j => f j = f i).card ≤ (C+1)*d i := by
  let A (k : ℕ) := tagSet P p o b (r k) (f k)
  have rich (k) (hk : k < L) : (A k).Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_right (hn.trans_le (h k hk)))
  choose! y hy using rich
  have level (k) (hk : k < L) : radius p (y k-o) = r k ∧ tag p o b (y k) = f k :=
    (mem_filter.mp (hy k hk)).2
  let U := (Ico (i+1) L).filter fun j => f j = f i
  have facts (j) (hj : j ∈ U) : i < j ∧ j < L ∧ f j = f i := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    exact ⟨(mem_Ico.mp h₁).1,(mem_Ico.mp h₁).2,h₂⟩
  obtain ⟨S,hs,close⟩ := branch_products p (d i) hn hp hd
  let g (j : ℕ) := r j * capped p o b (y i)
  apply le_trans _ hs
  apply card_le_card_of_injOn g
  · intro j hj
    obtain ⟨hij,hj',eq⟩ := facts j hj
    apply close _ (mem_filter.mp (hy j hj')).1
    refine (h i hi).trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    intro x hx
    obtain ⟨hx,ex,hx'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    unfold g
    have cap : capped p o b x = capped p o b (y i) := by
      apply mul_left_cancel₀ (hr i hi).ne'
      have e := hx'.trans (level i hi).2.symm
      unfold tag at e
      rwa [ex,(level i hi).1] at e
    have cross := cross_product (x := y j) (y := x) (o := o) (p := p) hb
      (by rw [ex,(level j hj').1]; exact lt i j hij hj')
      ((level j hj').2.trans (eq.trans hx'.symm))
    rw [product_eq,(level j hj').1,cap] at cross
    rw [product_eq,(ultra_radius p).exchange (y j) x,(ultra_mirror p).exchange (y j) x]
    exact cross
  · have mono (j) (hj : j ∈ U) (k) (hk : k ∈ U) (le : j < k) : g j < g k := by
      have hpos : 0 < capped p o b (y i) := hb.trans_le (le_max_left _ _)
      exact mul_lt_mul_of_pos_right (lt j k le (facts k hk).2.1) hpos
    intro j hj k hk eq
    rcases lt_trichotomy j k with h₀|h₀|h₀
    · exact ((mono j hj k hk h₀).ne eq).elim
    · exact h₀
    · exact ((mono k hk j hj h₀).ne eq.symm).elim

#print axioms rising_bound

end Erdos657.Lower.LocalSites
