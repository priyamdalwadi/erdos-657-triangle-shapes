import Erdos657.Derivative

/-!
# From a finite obstruction to a uniform packing code

If no B normalized arrays are separated by δ/4 in mean squared distance,
a greedy selection produces a bin function into Fin B on the entire type
of arrays, including arrays outside the prescribed admissible family.
-/
namespace Erdos657.Packing
open Finset Derivative
open scoped Classical
noncomputable section

variable {ι : Type*}

theorem gap_symm (U : Finset ι) (X Y : ι → Vec) : Core.gap U X Y = Core.gap U Y X := by
  unfold Core.gap
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [norm_sub_rev, norm_sub_rev (X i).2]

theorem gap_via (U : Finset ι) (X Y Z : ι → Vec) :
    Core.gap U X Y ≤ 2 * (Core.gap U X Z + Core.gap U Y Z) := by
  rw [gap_eq, gap_eq, gap_eq, ← add_div, ← mul_div_assoc, ← sum_add_distrib, mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun x _ => ?_
  simpa only [sub_sub_sub_cancel_right] using energy_sub (X x - Z x) (Y x - Z x)

def Spread (U : Finset ι) (t : ℝ) (S : Finset (ι → Vec)) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → t ≤ Core.gap U X Y

theorem bins_of_cover {U : Finset ι} {A : (ι → Vec) → Prop} {δ : ℝ} {B : ℕ}
    (hB : 0 < B) (S : Finset (ι → Vec)) (hc : S.card ≤ B)
    (h : ∀ X, A X → ∃ Z ∈ S, Core.gap U X Z < δ/4) :
    ∃ b : (ι → Vec) → Fin B, ∀ X Y, A X → A Y → b X = b Y → Core.gap U X Y < δ := by
  have pick : ∀ X : ι → Vec, A X → ∃ Z : S, Core.gap U X Z < δ/4 := by
    intro X hx
    obtain ⟨Z,hz,he⟩ := h X hx
    exact ⟨⟨Z,hz⟩,he⟩
  choose c hc' using pick
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin B) by simpa using hc)
  refine ⟨fun X => if hx : A X then f (c X hx) else ⟨0,hB⟩,?_⟩
  intro X Y hx hy hxy
  simp only [dif_pos hx, dif_pos hy, f.injective.eq_iff] at hxy
  have h₁ := hc' X hx
  rw [hxy] at h₁
  exact (gap_via U X Y (c Y hy)).trans_lt (by linarith only [h₁,hc' Y hy])

theorem bins_of_no_spread {U : Finset ι} {A : (ι → Vec) → Prop} {δ : ℝ}
    (hd : 0 < δ) {B : ℕ} (hB : 0 < B)
    (h : ∀ S : Finset (ι → Vec), S.card = B → (∀ X ∈ S, A X) → ¬ Spread U (δ/4) S) :
    ∃ b : (ι → Vec) → Fin B, ∀ X Y, A X → A Y → b X = b Y → Core.gap U X Y < δ := by
  by_contra bad
  have aux (k : ℕ) (hk : k ≤ B) :
      ∃ S : Finset (ι → Vec), S.card = k ∧ (∀ X ∈ S, A X) ∧ Spread U (δ/4) S := by
    induction k with
    | zero => exact ⟨∅,by simp,by simp,by simp [Spread]⟩
    | succ k ih =>
      obtain ⟨S,hs,ha,hg⟩ := ih (by omega)
      have hn : ¬ ∀ X, A X → ∃ Z ∈ S, Core.gap U X Z < δ/4 :=
        fun hh => bad (bins_of_cover hB S (by omega) hh)
      push Not at hn
      obtain ⟨X,hx,he⟩ := hn
      have hxs : X ∉ S := by
        intro hmem
        have ht := he X hmem
        simp [Core.gap] at ht
        linarith
      refine ⟨insert X S,by rw [card_insert_of_notMem hxs, hs],?_,?_⟩
      · intro Y hy
        rcases mem_insert.mp hy with rfl|h
        · exact hx
        exact ha Y h
      intro Y hy Z hz hne
      rcases mem_insert.mp hy with rfl|hyS
      · exact he Z ((mem_insert.mp hz).resolve_left (Ne.symm hne))
      rcases mem_insert.mp hz with rfl|hz
      · rw [gap_symm]
        exact he Y hyS
      exact hg Y hyS Z hz hne
  obtain ⟨S,hs,ha,hg⟩ := aux B le_rfl
  exact h S hs ha hg


theorem Spread.cost {U : Finset ι} {t : ℝ} {S : Finset (ι → Vec)}
    (h : Spread U t S) (ht : 0 < t) (hs : 2 ≤ S.card) (Z : ι → Vec) :
    t * S.card ≤ 8 * ∑ X ∈ S, Core.gap U X Z := by
  obtain ⟨X,hx,hx'⟩ := exists_min_image S (fun X => Core.gap U X Z) (card_pos.mp (by omega))
  have hp : 0 ≤ Core.gap U X Z := by unfold Core.gap; positivity
  have he : ∑ _Y ∈ S.erase X, t ≤ ∑ Y ∈ S.erase X, 4 * Core.gap U Y Z := by
    refine sum_le_sum fun Y hy => ?_
    obtain ⟨hne,hys⟩ := mem_erase.mp hy
    linarith only [h X hx Y hys (Ne.symm hne), gap_via U X Y Z, hx' Y hys]
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_erase_eq_sub hx] at he
  have hc : 2 ≤ (S.card : ℝ) := by exact_mod_cast hs
  have e : ((S.erase X).card : ℝ) + 1 = S.card := by
    exact_mod_cast card_erase_add_one hx
  linarith only [he,hp,mul_le_mul_of_nonneg_left hc ht.le,congrArg (fun y => y * t) e]

end
end Erdos657.Packing
