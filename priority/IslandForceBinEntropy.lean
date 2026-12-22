import IslandForceBinAccount

/-!
# Hidden children are charged at their own information content

Each point contributes the logarithm of the ratio between the
population of its parent and that of its child. Summing only over
hidden children gives the exceptional part of the conditional entropy.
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

def information (V : Finset ι) (q : ℕ → ι → α) (i : ℕ) (y : ι) :=
  Real.log (((cell V (q i) (q i y)).card:ℝ) / (cell V (q (i+1)) (q (i+1) y)).card)

def hiddenEntropy (V : Finset ι) (q : ℕ → ι → α) (bad : ℕ → α → Prop) (L : ℕ) :=
  ∑ i ∈ range L, ∑ y ∈ V.filter (fun y => bad i (q (i+1) y)), information V q i y

theorem Cuts.info_min (p : Cuts V q F L) (hi : i < L) (hy : y ∈ V) :
    (1:ℝ)/2 ≤ information V q i y := by
  let t : ℝ := (cell V (q i) (q i y)).card
  let s : ℝ := (cell V (q (i+1)) (q (i+1) y)).card
  have ht : 0 < t := Nat.cast_pos.mpr (cell_pos hy)
  have hs : 0 < s := Nat.cast_pos.mpr (cell_pos hy)
  have drop : 2*s ≤ t := by unfold t s; exact_mod_cast p.drop _ hi _ hy
  have a := Real.log_le_sub_one_of_pos (show 0 < s/t by positivity)
  have b : s/t ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith only [drop])
  change 1/2 ≤ Real.log (t/s)
  rw [Real.log_div ht.ne' hs.ne']
  rw [Real.log_div hs.ne' ht.ne'] at a
  linarith only [a,b]

theorem Cuts.budget_le (p : Cuts V q F L) (bad : ℕ → α → Prop) :
    budget V q bad L ≤ 19 * hiddenEntropy V q bad L := by
  unfold budget hiddenEntropy
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sum_filter,mul_sum]
  refine sum_le_sum fun y hy => ?_
  have a := p.info_min (mem_range.mp hi) hy
  have e : information V q i y = Real.log (cell V (q i) (q i y)).card -
      Real.log (cell V (q (i+1)) (q (i+1) y)).card :=
    Real.log_div (Nat.cast_ne_zero.mpr (cell_pos hy).ne')
      (Nat.cast_ne_zero.mpr (cell_pos hy).ne')
  unfold harm fee toll
  split_ifs <;> linarith only [a,e]

#print axioms Cuts.budget_le
end Erdos657.Geometry.IslandForce.Bin
