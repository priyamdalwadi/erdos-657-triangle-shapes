import BranchLabels
import BranchSeparation
import BranchStep

/-!
# Repeated products force disjoint lists of distances
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

variable [NumberField (complexField K)]
  {p : Prime K} {b : ℤᵐ⁰} {o : Plane K} {r : ℕ → ℤᵐ⁰}
  {d : ℕ → ℕ}

theorem branch_products (p : Prime K) (J : ℕ) (hn : 0 < P.card) (hp : Proper P)
    (hd : (distances P).card ≤ C * P.card) :
    ∃ S : Finset ℤᵐ⁰, S.card ≤ (C+1)*J ∧ ∀ x ∈ P, ∀ t,
      P.card ≤ (P.filter fun y => productLevel p (lengthLabel x y) = t).card * J →
        t ∈ S := by
  have h : (allLabels P).card ≤ (C+1) * P.card := by
    rw [allLabels,add_mul,one_mul]
    exact (card_insert_le _ _).trans (Nat.add_le_add hd hn)
  exact branch_rich P (allLabels P) lengthLabel (productLevel p) hn h
    (fun _ hx _ hy => label_mem hx hy) (proper_label hp)

def tag (p : Prime K) (o : Plane K) (b : ℤᵐ⁰) (x : Plane K) :=
  radius p (x-o) * capped p o b x

def tagSet (P : Finset (Plane K)) (p : Prime K) (o : Plane K) (b s t : ℤᵐ⁰) :=
  P.filter fun x => radius p (x-o) = s ∧ tag p o b x = t

theorem tag_bound (hn : 0 < P.card) (hp : Proper P)
    (hd : (distances P).card ≤ C * P.card) (hb : 0 < b)
    {f : ℕ → ℤᵐ⁰} (hr : ∀ i < L, 0 < r i)
    (lt : ∀ i j, i < j → j < L → r j < r i)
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
  let g (j : ℕ) := r i * capped p o b (y j)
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
    rw [← ex]
    exact cross_product hb (by rw [ex,(level j hj').1]; exact lt i j hij hj')
      (hx'.trans (eq.symm.trans (level j hj').2.symm))
  · have mono (j) (hj : j ∈ U) (k) (hk : k ∈ U) (le : j < k) : g j < g k := by
      obtain ⟨_,hj',ej⟩ := facts j hj
      obtain ⟨_,hk',ek⟩ := facts k hk
      exact mul_lt_mul_of_pos_left
        (reverse_levels (by rw [(level j hj').1,(level k hk').1]; exact lt j k le hk')
          (hb.trans_le (le_max_left _ _))
          ((level j hj').2.trans (ej.trans (ek.symm.trans (level k hk').2.symm)))) (hr i hi)
    intro j hj k hk eq
    rcases lt_trichotomy j k with h₀|h₀|h₀
    · exact ((mono j hj k hk h₀).ne eq).elim
    · exact h₀
    · exact ((mono k hk j hj h₀).ne eq.symm).elim

#print axioms tag_bound

end Erdos657.Lower.LocalSites
