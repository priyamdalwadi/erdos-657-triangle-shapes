import IslandForceBinSplit

/-!
# Telescoping inequality at one parent cell
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V U : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I L : ℕ}

variable {M : Finset ι} {A : ι → ι} {q : ι → α}
  {D : α → Finset ι} {F : α → ℝ} {W : ι → ℝ} {bad : α → Prop}

theorem sum_by_label (M : Finset ι) (q : ι → α) (f : α → ℝ) :
    ∑ x ∈ M, f (q x) = ∑ j ∈ M.image q, ((cell M q j).card:ℝ)*f j := by
  have maps : Set.MapsTo q (M : Set ι) (M.image q) := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun j _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hx => congrArg f (mem_filter.mp hx).2

def localCredit (U V M : Finset ι) := credit U.card V.card M.card

set_option maxHeartbeats 850000 in
theorem Split.node (h : Split U V M A q D F W bad) :
    (∑ x ∈ M, (localCredit (D (q (A x))) (cell V q (q (A x))) (cell M (q ∘ A) (q (A x))) -
      localCredit U V M - fee V.card (cell V q (q (A x))).card (bad (q (A x))) +
      cutValue U V W (F ∘ q) x (A x)/64)) ≤ M.card / (32768:ℝ) := by
  rcases M.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨early,z,hz,lo,hi,mk⟩ := h.find_cut
  let R := Matched M A q
  let c (j : α) := ((D j).card:ℝ)
  let s (j : α) := ((cell V q j).card:ℝ)
  let m (j : α) := ((cell M (q ∘ A) j).card:ℝ)
  have n : 0 < (M.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  obtain ⟨x,hx⟩ := ne
  have b : 0 < (U.card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,h.sub _ (mem_image_of_mem (q ∘ A) hx) (h.hits _ hx).2⟩)
  have t : 0 < (V.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨A x,(h.hits _ hx).1⟩)
  have pos (j : α) (hj : j ∈ R) : 0 < c j ∧ 0 < s j ∧ 0 < m j := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨a',d'⟩ := h.hits y hy
    exact ⟨Nat.cast_pos.mpr (card_pos.mpr ⟨y,d'⟩),Nat.cast_pos.mpr (cell_pos a'),
      Nat.cast_pos.mpr (cell_pos hy)⟩
  have ch (j : α) (hj : j ∈ R) : c j ≤ U.card ∧ 2*s j ≤ V.card := by
    refine ⟨Nat.cast_le.mpr (card_le_card (h.sub j hj)),?_⟩
    unfold s
    exact_mod_cast h.drop j hj
  have tot : ∑ j ∈ R, m j = M.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one,R,m,Matched] using
      (sum_by_label M (q ∘ A) (fun _ => 1)).symm
  have tg : ∑ j ∈ R, s j ≤ V.card := target_count V q V (fun _ _ => filter_subset _ _)
  have a := bill R c s m bad early b t n hz pos ch tot tg h.source_count lo hi
  let J (j : α) := credit (c j) (s j) (m j) - localCredit U V M - toll V.card (s j) (bad j)
  calc
    _ ≤ ∑ y ∈ M, (J ((q ∘ A) y)+z/64) := by
      apply sum_le_sum
      intro y hy
      have e := mk y hy
      simp only [J,localCredit,fee,c,s,m,Function.comp_apply]
      split_ifs at e ⊢ <;> linarith only [e]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_by_label M (q ∘ A) J]
      change (∑ j ∈ R, m j * J j) + _ ≤ _
      change (∑ j ∈ R, m j * J j) ≤ _ at a
      linarith only [a]

#print axioms Split.node
end Erdos657.Geometry.IslandForce.Bin
