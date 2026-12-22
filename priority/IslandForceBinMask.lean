import IslandForceBinEntropy

/-!
# Charging hidden children to displaced pairs

Each test is assigned to a child. A failed test hides that child.
Multiple failures involving the same child are only paid once in the
entropy bound, so the total failed test weight always suffices.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V U : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I L : ℕ}

variable {T : Finset ι} {A : ι → ι} {i : ℕ} {q : ℕ → ι → α}
  {F : ℕ → α → ℝ} {bad : ℕ → α → Prop} {v : ℕ → α → ι → ℝ}
  {B : ℕ → α → ι → ℤ} {D : ℕ → α → γ → ℤ} {g : γ}
  {x y w z : ι}

def childWeight (V : Finset ι) (q : ℕ → ι → α) (L : ℕ) (c : ℕ × α) : ℝ :=
  hiddenEntropy V q (fun i j => (i,j) = c) L

def mask (B : Finset β) (child : β → ℕ × α) (i : ℕ) (j : α) : Prop :=
  ∃ k ∈ B, (i,j) = child k

theorem Cuts.weight_nn (p : Cuts V q F L) (c : ℕ × α) :
    0 ≤ childWeight V q L c := by
  unfold childWeight hiddenEntropy
  apply sum_nonneg
  intro i hi
  rw [sum_filter]
  apply sum_nonneg
  intro y hy
  split
  · exact le_trans (by norm_num) (p.info_min (mem_range.mp hi) hy)
  exact le_rfl

theorem Cuts.mask_le (p : Cuts V q F L) (B : Finset β) (child : β → ℕ × α) :
    hiddenEntropy V q (mask B child) L ≤ ∑ k ∈ B, childWeight V q L (child k) := by
  unfold childWeight hiddenEntropy
  rw [sum_comm (s := B)]
  refine sum_le_sum fun i hi => ?_
  simp only [sum_filter]
  rw [sum_comm (s := B)]
  refine sum_le_sum fun y hy => ?_
  have nn := (show (0:ℝ) ≤ 1/2 by norm_num).trans (p.info_min (mem_range.mp hi) hy)
  split
  · rename_i h
    obtain ⟨k,hk,e⟩ := h
    refine le_trans ?_ (single_le_sum (fun _ _ => ?_) hk)
    · rw [ite_eq_left e]
    split <;> first | exact nn | exact le_rfl
  exact sum_nonneg fun k _ => by split <;> first | exact nn | exact le_rfl

#print axioms Cuts.mask_le
end Erdos657.Geometry.IslandForce.Bin
