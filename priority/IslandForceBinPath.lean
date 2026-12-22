import IslandForceRank

/-!
# Candidate source cells from bins of pinned values

The same true length acts as the key at every level. Membership in
a candidate source cell uses the bins along the path to a target cell.
The ordering test implies that a source cannot belong to two distinct
target cells at one level.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I : ℕ} {ε : ℝ}

namespace Bin

variable {U : Finset ι} {L i j : ℕ}
    {q : ℕ → ι → α} {f : ℕ → ι → ℝ}
    {B : ℕ → α → ι → ℤ} {D : ℕ → α → γ → ℤ} {v : ℕ → α → ι → ℝ}
    {x z y w : ι} {g : γ}

structure Plan (P V : Finset ι) (q : ℕ → ι → α) (f : ℕ → ι → ℝ) (L : ℕ) : Prop where
  sub : V ⊆ P
  root : ∀ y ∈ V, ∀ w ∈ V, q 0 y = q 0 w
  ord : ∀ i < L, Ordered P (q i) (q (i+1)) (f i)
  sep : ∀ i < L, ∀ y ∈ V, ∀ w ∈ V, q i y = q i w →
    f i y = f i w → q (i+1) y = q (i+1) w

def Pre (U : Finset ι) (q : ℕ → ι → α) (B : ℕ → α → ι → ℤ)
    (D : ℕ → α → γ → ℤ) (i : ℕ) (g : γ) (y x : ι) : Prop :=
  x ∈ U ∧ ∀ j ≤ i, B j (q j y) x = D j (q j y) g

def Strict (U V : Finset ι) (q : ℕ → ι → α) (f : ℕ → ι → ℝ)
    (B : ℕ → α → ι → ℤ) (D : ℕ → α → γ → ℤ) (v : ℕ → α → ι → ℝ)
    (L : ℕ) (g : γ) :=
  ∀ i < L, ∀ y ∈ V, ∀ w ∈ V, q i y = q i w → f i y < f i w →
    ∀ x z, Pre U q B D (i+1) g y x → Pre U q B D (i+1) g w z →
      v i (q i y) x < v i (q i y) z

theorem Pre.down (h : Pre U q B D i g y x) (le : j ≤ i) : Pre U q B D j g y x :=
  ⟨h.1,fun k hk => h.2 k (hk.trans le)⟩

theorem Plan.ancestor (p : Plan P V q f L) (hy : y ∈ V) (hw : w ∈ V)
    (hi : i ≤ L) (eq : q i y = q i w) (hj : j ≤ i) : q j y = q j w := by
  induction i with
  | zero => rw [Nat.eq_zero_of_le_zero hj]; exact eq
  | succ i ih =>
    rcases hj.eq_or_lt with e|h
    · rw [e]; exact eq
    exact ih (by omega) ((p.ord i hi).1 _ (p.sub hy) _ (p.sub hw) eq) (by omega)

theorem Pre.change (h : Pre U q B D i g y x) (p : Plan P V q f L)
    (hy : y ∈ V) (hw : w ∈ V) (hi : i ≤ L) (eq : q i y = q i w) :
    Pre U q B D i g w x := by
  refine ⟨h.1,?_⟩
  intro j hj
  rw [← p.ancestor hy hw hi eq hj]
  exact h.2 j hj

theorem Strict.unique (h : Strict U V q f B D v L g) (p : Plan P V q f L)
    (hi : i ≤ L) (hy : y ∈ V) (hw : w ∈ V)
    (a : Pre U q B D i g y x) (b : Pre U q B D i g w x) :
    q i y = q i w := by
  induction i with
  | zero => exact p.root _ hy _ hw
  | succ i ih =>
    have eq := ih (by omega) (a.down (Nat.le_succ _)) (b.down (Nat.le_succ _))
    apply p.sep i hi _ hy _ hw eq
    rcases lt_trichotomy (f i y) (f i w) with l|l|l
    · exact (lt_irrefl _ (h i hi y hy w hw eq l x x a b)).elim
    · exact l
    · exact (lt_irrefl _ (h i hi w hw y hy eq.symm l x x b a)).elim

def preLabel (U V : Finset ι) (q : ℕ → ι → α) (B : ℕ → α → ι → ℤ)
    (D : ℕ → α → γ → ℤ) (i : ℕ) (g : γ) (x : ι) : α ⊕ ι :=
  if h : ∃ y ∈ V, Pre U q B D i g y x then Sum.inl (q i h.choose) else Sum.inr x

theorem Strict.label (h : Strict U V q f B D v L g) (p : Plan P V q f L)
    (hi : i ≤ L) (hy : y ∈ V) (a : Pre U q B D i g y x) :
    preLabel U V q B D i g x = Sum.inl (q i y) := by
  have yes : ∃ y ∈ V, Pre U q B D i g y x := ⟨_,hy,a⟩
  rw [preLabel,dite_eq_left yes]
  exact congrArg Sum.inl (h.unique p hi yes.choose_spec.1 hy yes.choose_spec.2 a)

theorem Strict.cell_iff (h : Strict U V q f B D v L g) (p : Plan P V q f L)
    (hi : i ≤ L) (hy : y ∈ V) (a : Pre U q B D i g y x) :
    preLabel U V q B D i g z = preLabel U V q B D i g x ↔ Pre U q B D i g y z := by
  rw [h.label p hi hy a]
  refine ⟨?_,h.label p hi hy⟩
  intro e
  unfold preLabel at e
  split at e
  · rename_i yes
    exact yes.choose_spec.2.change p yes.choose_spec.1 hy hi (Sum.inl.inj e)
  contradiction

#print axioms Strict.cell_iff
end Bin
end Erdos657.Geometry.IslandForce
