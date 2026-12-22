import HyperRatio
import AlphaTypes
import TensorPairs

/-!
# Comparisons marked by a product on the hyperbola

Among edges with distinct first-coordinate squares, at least half
of all equal-length comparisons have equal product marks on their
two direct matches. These comparisons use at most two joint source
values in each motion.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {c : F} {g : Turn K} {x y z w u v : Plane K}


def hyperEdges (P : Finset (Plane K)) (X : Plane K → F) :=
  (P ×ˢ P).filter fun e => X e.1 ^ 2 ≠ X e.2 ^ 2

theorem hyperEdges_size {D : ℕ} (hd : 4 ≤ D) (light : ¬ Heavy P X Y D)
    (hc : c ≠ 0) (level : ∀ i ∈ P, X i * Y i = c) :
    P.card ^ 2 ≤ 2 * (hyperEdges P X).card := by
  have small (t : F) : 4 * (P.filter fun y => X y = t).card ≤ P.card := by
    by_cases h : (P.filter fun y => X y = t).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hx,et⟩ := mem_filter.mp hx
      have sub : (P.filter fun y => X y = t) ⊆
          P.filter fun y => X y = X x ∧ Y y = Y x := by
        intro y hy
        obtain ⟨hy,ey⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hy,Prod.mk.inj (level_joint hc level hy hx (ey.trans et.symm))⟩
      exact (Nat.mul_le_mul hd (card_le_card sub)).trans
        (le_of_not_ge fun e => light ⟨x,hx,e⟩)
    · simp [not_nonempty_iff_eq_empty.mp h]
  have row (x : Plane K) :
      P.card ≤ 2 * (P.filter fun y => X x ^ 2 ≠ X y ^ 2).card := by
    have sub : (P.filter fun y => X x ^ 2 = X y ^ 2) ⊆
        (P.filter fun y => X y = X x) ∪ (P.filter fun y => X y = -X x) := by
      intro y hy
      obtain ⟨hy,eq⟩ := mem_filter.mp hy
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq.symm with e | e
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,e⟩)
    have bd := (card_le_card sub).trans (card_union_le _ _)
    have add : (P.filter fun y => X x ^ 2 = X y ^ 2).card +
        (P.filter fun y => X x ^ 2 ≠ X y ^ 2).card = P.card :=
      card_filter_add_card_filter_not (fun y => X x ^ 2 = X y ^ 2)
    have a := small (X x)
    have b := small (-X x)
    omega
  calc
    P.card ^ 2 = ∑ _x ∈ P, P.card := by simp [sq]
    _ ≤ ∑ x ∈ P, 2 * (P.filter fun y => X x ^ 2 ≠ X y ^ 2).card :=
      sum_le_sum fun x _ => row x
    _ = _ := by rw [← mul_sum,hyperEdges,Finset.card_filter,sum_product]; simp only [Finset.card_filter]

def hyperMark (X : Plane K → F) (e : Plane K × Plane K) := X e.1 * X e.2

def hyperPairs (P : Finset (Plane K)) (X : Plane K → F) :=
  (couples (hyperEdges P X)).filter fun p =>
    hyperMark X (p.1.1,p.2.2) = hyperMark X (p.1.2,p.2.1)

theorem hyperEdges_sub : hyperEdges P X ⊆ P ×ˢ P := filter_subset _ _

theorem hyperEdges_ne (e : Plane K × Plane K) (h : e ∈ hyperEdges P X) :
    e.1 ≠ e.2 := fun a => (mem_filter.mp h).2 (by rw [a])

theorem hyperPairs_sub : hyperPairs P X ⊆ cycles P P :=
  (filter_subset _ _).trans (couples_sub hyperEdges_sub)

theorem hyperPairs_matches : Matches (hyperPairs P X) (P ×ˢ P) := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨hx,hy⟩ := mem_product.mp (hyperEdges_sub h₁)
  obtain ⟨hw,hz⟩ := mem_product.mp (hyperEdges_sub h₂)
  exact ⟨hyperEdges_ne _ h₁,mem_product.mpr ⟨hx,hz⟩,mem_product.mpr ⟨hy,hw⟩⟩

theorem hyperPairs_half (hc : c ≠ 0) (level : ∀ i ∈ P, X i * Y i = c)
    (rules : Rules P X Y) :
    (couples (hyperEdges P X)).card ≤ 2 * (hyperPairs P X).card := by
  have swap (e : Plane K × Plane K) (he : e ∈ hyperEdges P X) :
      e.swap ∈ hyperEdges P X := by
    obtain ⟨hm,ne⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,Ne.symm ne⟩
  have empty : ((couples (hyperEdges P X)).filter
      fun p => p ∉ hyperPairs P X ∧ rev p ∉ hyperPairs P X) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm,a,b⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hm).1
    obtain ⟨hx,hy⟩ := mem_product.mp (hyperEdges_sub h₁)
    obtain ⟨hw,hz⟩ := mem_product.mp (hyperEdges_sub h₂)
    have e := rules.prod _ hx _ hy _ hw _ hz (mem_filter.mp hm).2
    rcases ratio_cases hc level hx hy hw hz e with h | h
    · exact b (mem_filter.mpr ⟨couples_rev swap hm,h⟩)
    · exact a (mem_filter.mpr ⟨hm,h⟩)
  simpa only [empty,card_empty,add_zero] using couples_split (hyperEdges P X) (hyperPairs P X)

theorem hyperPairs_two (hc : c ≠ 0) (level : ∀ i ∈ P, X i * Y i = c)
    (rules : Rules P X Y) (g : Turn K) :
    ∃ a b : F × F, ∀ p ∈ hyperPairs P X, spin p = g →
      ((X p.1.1,Y p.1.1) = a ∨ (X p.1.1,Y p.1.1) = b) ∧
      ((X p.1.2,Y p.1.2) = a ∨ (X p.1.2,Y p.1.2) = b) := by
  by_cases exists_pair : ∃ p ∈ hyperPairs P X, spin p = g
  · obtain ⟨p,hp,rfl⟩ := exists_pair
    refine ⟨(X p.1.1,Y p.1.1),(X p.1.2,Y p.1.2),?_⟩
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨hx,hy⟩ := mem_product.mp (hyperEdges_sub h₁)
    obtain ⟨hw,hz⟩ := mem_product.mp (hyperEdges_sub h₂)
    obtain ⟨h,j⟩ := spin_hits p (hyperEdges_ne _ h₁)
    have nw : X p.2.2 ≠ X p.2.1 := fun e =>
      (mem_filter.mp h₂).2 (congrArg (· ^ 2) e.symm)
    have bound {u v : Plane K} (hu : u ∈ P) (hv : v ∈ P) (k : Hit (spin p) u v) :=
      level_two hc level rules hx hy hz hw hu hv h j k (mem_filter.mp h₁).2 nw
        (mem_filter.mp hp).2
    intro q hq eq
    obtain ⟨nq,hq₁,hq₂⟩ := hyperPairs_matches q hq
    obtain ⟨hu,hv⟩ := mem_product.mp hq₁
    obtain ⟨hu',hv'⟩ := mem_product.mp hq₂
    have hit := spin_hits q nq
    rw [eq] at hit
    exact ⟨bound hu hv hit.1,bound hu' hv' hit.2⟩
  · exact ⟨0,0,fun p hp h => (exists_pair ⟨p,hp,h⟩).elim⟩

#print axioms hyperEdges_size
#print axioms hyperPairs_half
#print axioms hyperPairs_two

end Erdos657.Geometry.Residues
