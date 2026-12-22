import RichJoined

/-!
# A union bound for outlying sites

Each uncovered site supplies a small exceptional population and a large
set of labels. Until the desired budget is reached, at most half the
required label count can already occur in the previously selected sets.
-/
namespace Erdos657.Lower.LocalSites
open Finset
open scoped Classical

private theorem combine_loss {α : Type} [DecidableEq α] {A B : Finset α} {k n h : ℕ}
    (ha : A.card * h ≤ k * n) (hb : B.card * h ≤ n) :
    (A ∪ B).card * h ≤ (k+1) * n := by
  refine (Nat.mul_le_mul_right _ (card_union_le A B)).trans ?_
  rw [add_mul, Nat.succ_mul]
  exact Nat.add_le_add ha hb

theorem lead_union {α β : Type} [DecidableEq β] (P : Finset α) (D : Finset β) (L : α → Finset β)
    (bad : α → Prop) [DecidablePred bad] {C M h : ℕ}
    (hn : 0 < P.card) (hc : D.card ≤ C*P.card) (hm : 0 < M) (hh : 4*C*M^2 ≤ h)
    (w : ∀ x ∈ P, bad x → ∃ B ⊆ P, x ∈ B ∧ B.card*h ≤ P.card ∧
      ∃ A ⊆ L x, A ⊆ D ∧ P.card ≤ A.card*M ∧
        ∀ y ∈ P, y ∉ B → (A ∩ L y).card*h ≤ P.card) :
    (P.filter bad).card*h ≤ 2*C*M*P.card := by
  by_contra! fail
  have hp : 0 < h := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt fail)
  have build (k : ℕ) (hk : k ≤ 2*C*M+1) :
      ∃ E : Finset α, E.card*h ≤ k*P.card ∧
      ∃ F ⊆ D, k*P.card ≤ F.card*(2*M) ∧
        ∀ y ∈ P, y ∉ E → (F ∩ L y).card*h ≤ k*P.card := by
    induction k with
    | zero => exact ⟨∅, by simp, ∅, empty_subset _, by simp, by simp⟩
    | succ k prev =>
      have hk' : k ≤ 2*C*M := Nat.le_of_succ_le_succ hk
      obtain ⟨E,hE,F,hF,hgain,hloss⟩ := prev (Nat.le_succ k |>.trans hk)
      have miss : ¬ P.filter bad ⊆ E := by
        intro sub
        exact fail.not_ge ((Nat.mul_le_mul_right h (card_le_card sub)).trans
          (hE.trans (Nat.mul_le_mul_right P.card hk')))
      obtain ⟨x,hx,hout⟩ := not_subset.mp miss
      obtain ⟨hx,hbad⟩ := mem_filter.mp hx
      obtain ⟨B,_,_,hB,A,hA,hD,large,loss⟩ := w x hx hbad
      have overlap : (F ∩ A).card * (2*M) ≤ P.card := by
        have sub : F ∩ A ⊆ F ∩ L x := fun _ hz => mem_inter.mpr
          ⟨(mem_inter.mp hz).1,hA (mem_inter.mp hz).2⟩
        have small := (Nat.mul_le_mul_right h (card_le_card sub)).trans (hloss x hx hout)
        have scale : k*(2*M) ≤ h := (Nat.mul_le_mul_right _ hk').trans
          ((show 2*C*M*(2*M) = 4*C*M^2 by ring).le.trans hh)
        apply Nat.le_of_mul_le_mul_right _ hp
        calc
          _ = (F ∩ A).card * h * (2*M) := by ring
          _ ≤ k * P.card * (2*M) := Nat.mul_le_mul_right _ small
          _ = P.card * (k*(2*M)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ scale
      refine ⟨E ∪ B, combine_loss hE hB, F ∪ A, union_subset hF hD, ?_, ?_⟩
      · have eq := congrArg (fun j : ℕ => j * (2*M)) (card_union_add_card_inter F A)
        linarith only [eq,hgain,overlap,large]
      intro y hy hnot
      have he : y ∉ E := fun hy => hnot (mem_union_left _ hy)
      have hb : y ∉ B := fun hy => hnot (mem_union_right _ hy)
      have eq : (F ∪ A) ∩ L y = (F ∩ L y) ∪ (A ∩ L y) := by
        ext
        simp only [mem_inter,mem_union,or_and_right]
      rw [eq]
      exact combine_loss (hloss y hy he) (loss y hy hb)
  obtain ⟨_,_,F,hF,hgain,_⟩ := build (2*C*M+1) le_rfl
  have upper : F.card * (2*M) ≤ C * P.card * (2*M) :=
    (mul_le_mul_iff_of_pos_right (by positivity : 0 < 2*M)).mpr ((card_le_card hF).trans hc)
  linarith only [hgain, upper, hn]

#print axioms lead_union

end Erdos657.Lower.LocalSites
