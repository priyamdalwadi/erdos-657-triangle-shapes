import IslandForceBinEnds

/-!
# Total profit along all retained paths for one true length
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

def profit (U V : Finset ι) (q : ℕ → ι → α) (F : ℕ → α → ℝ)
    (B : ℕ → α → ι → ℤ) (v : ℕ → α → ι → ℝ) (bad : ℕ → α → Prop)
    (L : ℕ) (x y : ι) : ℝ :=
  ∑ i ∈ range L, (gain U V q F B v i x y / 64 - harm V q bad i y - 1/32768)

theorem Run.total (h : Run U V T A q F B D v bad L g) (p : Cuts V q F L)
    (hu : U ⊆ P) (hv : V ⊆ P) (inj : Set.InjOn A (T : Set ι)) :
    ∑ x ∈ T, profit U V q F B v bad L x (A x) ≤ 2*(P.card:ℝ) := by
  let N (i : ℕ) := ∑ x ∈ T, bank U V T A q B D g i x
  have step (i) (hi : i ∈ range L) :
      (∑ x ∈ T, (gain U V q F B v i x (A x) / 64 - harm V q bad i (A x) - 1/32768))
      ≤ N i - N (i+1) := by
    have a := h.layer p (mem_range.mp hi)
    unfold N
    simp only [sum_add_distrib,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul] at a ⊢
    linarith only [a]
  unfold profit
  rw [sum_comm]
  refine (sum_le_sum step).trans ?_
  simp_rw [← neg_sub (N (_+1))]
  rw [sum_neg_distrib,sum_range_sub,neg_sub]
  exact (sub_le_self _ (sum_nonneg (h.nonneg p inj))).trans (h.initial p hu hv)

theorem Cuts.no_harm (p : Cuts V q F L) (bad : ℕ → α → Prop) (hi : i < L) (hy : y ∈ V) :
    0 ≤ harm V q bad i y := by
  unfold harm fee
  refine add_nonneg (toll_nonneg (Nat.cast_pos.mpr (cell_pos hy))
    (Nat.cast_pos.mpr (cell_pos hy)) ?_ _) ?_
  · exact_mod_cast p.drop _ hi _ hy
  split <;> norm_num

theorem Cuts.profit_le (p : Cuts V q F L) (hy : y ∈ V) :
    profit U V q F B v bad L x y ≤ (L:ℝ)/64 := by
  have a (i) (hi : i ∈ range L) :
      gain U V q F B v i x y / 64 - harm V q bad i y - 1/32768 ≤ 1/64 := by
    have h := p.no_harm bad (mem_range.mp hi) hy
    unfold gain cutValue
    split <;> linarith only [h]
  exact (sum_le_sum a).trans_eq (by rw [sum_const,nsmul_eq_mul,card_range]; ring)

#print axioms Run.total
end Erdos657.Geometry.IslandForce.Bin
