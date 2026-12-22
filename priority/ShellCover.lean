import ShellBudget

/-! # Greedy covering with a bound on the total lost population -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}
  {T : Finset (Plane K)} {A : Finset (Plane K × ℝ)} {p q : Plane K × ℝ}


def inside (X Y : Plane K → ℂ) (U : Finset (Plane K)) (p : Plane K × ℝ) :=
  ball X Y U p.1 p.2

def ringSet (X Y : Plane K → ℂ) (U : Finset (Plane K)) (B : ℝ) (p : Plane K × ℝ) :=
  ball X Y U p.1 (B*p.2) \ inside X Y U p

def piece (X Y : Plane K → ℂ) (U : Finset (Plane K)) (H : ℕ) (p : Plane K × ℝ) : Prop :=
  p.1 ∈ U ∧ 0 < p.2 ∧ H*(inside X Y U p).card ≤ U.card

def Supply (X Y : Plane K → ℂ) (P U : Finset (Plane K)) (B : ℝ) (I H D N : ℕ) : Prop :=
  ∀ S ⊆ U, P.card ≤ I*S.card →
    ∃ p, piece X Y U H p ∧ P.card ≤ N*(inside X Y S p).card ∧
      D*(ringSet X Y U B p).card ≤ (inside X Y S p).card

theorem cover_pieces (hp : 0 < P.card) (h : Supply X Y P U B I H D N) (ss : S ⊆ U) :
    ∃ A : Finset (Plane K × ℝ), ∃ T ⊆ S, I*T.card < P.card ∧
      A.card*P.card ≤ N*S.card ∧ D*(A.biUnion (ringSet X Y U B)).card ≤ S.card ∧
      (∀ p ∈ A, piece X Y U H p) ∧
      ∀ x ∈ S, x ∉ T → ∃ p ∈ A, x ∈ inside X Y U p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases big : P.card ≤ I*S.card
    · obtain ⟨p,ok,hm,cost⟩ := h S ss big
      let E := inside X Y S p
      have es : E ⊆ S := ball_subset
      have pos : 0 < E.card := by
        change P.card ≤ N*E.card at hm
        by_contra! l
        rw [show E.card = 0 by omega,mul_zero] at hm
        omega
      have diff : S \ E ⊆ S := sdiff_subset
      have eq : (S \ E).card + E.card = S.card := by
        rw [card_sdiff_of_subset es]
        have le := card_le_card es
        omega
      obtain ⟨A,T,ts,tm,cap,total,pieces,cov⟩ :=
        ih (S \ E) ⟨diff,fun le => by have := card_le_card le; omega⟩ (diff.trans ss)
      refine ⟨insert p A,T,ts.trans diff,tm,?_,?_,?_,?_⟩
      · refine (Nat.mul_le_mul_right _ (card_insert_le _ _)).trans ?_
        rw [Nat.succ_mul,← eq,mul_add]
        exact Nat.add_le_add cap hm
      · have split (F : Plane K × ℝ → Finset (Plane K)) :
            (insert p A).biUnion F = F p ∪ A.biUnion F := by
          ext z
          simp only [mem_biUnion,mem_insert,mem_union]
          grind
        rw [split]
        refine (Nat.mul_le_mul_left D (card_union_le _ _)).trans ?_
        rw [mul_add,add_comm]
        exact (Nat.add_le_add total cost).trans_eq eq
      · intro q hq
        rcases mem_insert.mp hq with rfl|hy
        · exact ok
        exact pieces q hy
      intro x hx nx
      by_cases ex : x ∈ E
      · exact ⟨p,mem_insert_self _ _,mem_filter.mpr ⟨ss hx,(mem_filter.mp ex).2⟩⟩
      obtain ⟨q,hq,hit⟩ := cov x (mem_sdiff.mpr ⟨hx,ex⟩) nx
      exact ⟨q,mem_insert_of_mem hq,hit⟩
    exact ⟨∅,S,Subset.refl _,lt_of_not_ge big,by simp,by simp,by simp,
      fun _ hx n => (n hx).elim⟩

#print axioms cover_pieces
end Erdos657.Geometry.Shells
