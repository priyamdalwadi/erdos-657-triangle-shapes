import ShellGuard

/-! # Simultaneous annuli at a finite set of prescribed centers -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


def Banded (X Y : Plane K → ℂ) (S T : Finset (Plane K)) : Prop :=
  ∀ o ∈ T, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, r ≤ gap X Y x o ∧ gap X Y x o ≤ 3*r

theorem many_shells (C I H : ℕ) :
    ∃ J n : ℕ, ∀ K : Subfield ℝ, ∀ P U T : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → P.card ≤ I*U.card → T ⊆ P → T.card ≤ H →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1 ≠ 0 → s.2 ≠ 0 →
    ∃ S ⊆ U, P.card ≤ J*S.card ∧ Banded (horizontal σ s t) (vertical σ s t) S T := by
  induction H generalizing I with
  | zero =>
    refine ⟨I,0,?_⟩
    intro K P U T _ _ _ _ size _ bound σ s t _ _
    have h : T = ∅ := card_eq_zero.mp (by omega)
    exact ⟨U,Subset.refl _,size,by simp [h,Banded]⟩
  | succ H ih =>
    obtain ⟨L,m,one⟩ := shell C (I*2)
    obtain ⟨J,n,rest⟩ := ih L
    refine ⟨J+I,n+m+I+1,?_⟩
    intro K P U T hn hp hd hu size ht bound σ s t h₁ h₂
    rcases T.eq_empty_or_nonempty with h|⟨o,ho⟩
    · exact ⟨U,Subset.refl _,size.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),
        by simp [h,Banded]⟩
    have su : 2 ≤ U.card := by
      by_contra! h
      have h' := size.trans (Nat.mul_le_mul_left I (show U.card ≤ 1 by omega))
      omega
    have cut : P.card ≤ I*2*(U.erase o).card := by
      have d : U.card - 1 ≤ (U.erase o).card := by
        by_cases h : o ∈ U
        · rw [card_erase_of_mem h]
        rw [erase_eq_of_notMem h]
        omega
      rw [mul_assoc]
      exact size.trans (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨V,vs,vm,r,hr,vr⟩ := one K P (U.erase o) (by omega) hp hd
      ((erase_subset _ _).trans hu) cut o (ht ho) (notMem_erase _ _) σ s t h₁ h₂
    have sub := vs.trans (erase_subset _ _)
    obtain ⟨S,ss,sm,shells⟩ := rest K P V (T.erase o) (by omega) hp hd (sub.trans hu) vm
      ((erase_subset _ _).trans ht) (by rw [card_erase_of_mem ho]; omega) σ s t h₁ h₂
    refine ⟨S,ss.trans sub,sm.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),?_⟩
    intro x hx
    by_cases e : x = o
    · subst x
      exact ⟨r,hr,fun y hy => vr y (ss hy)⟩
    exact shells x (mem_erase.mpr ⟨e,hx⟩)

#print axioms many_shells
end Erdos657.Geometry.Shells
