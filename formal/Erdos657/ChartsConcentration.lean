import Erdos657.Charts

/-!
# Concentration formulation of the marginal input

It suffices to exhibit two rescalings with a common bound on escaping
sites and on the mass of small disks. No row or moment is specified.
-/

namespace Erdos657.Charts
open Derivative Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Spread (x : ι → ℂ) (d : ℕ) : Prop :=
  ∀ c : ℂ, ∃ S : Finset ι, Fintype.card ι ≤ d * S.card ∧ ∀ i ∈ S, 1 ≤ ‖x i - c‖

theorem Spread.moment {x : ι → ℂ} {d A : ℕ} {W : Finset ι}
    (h : Spread x d) (ha : d ≤ A) (hw : 2*d*Wᶜ.card ≤ Fintype.card ι) (c : ℂ) :
    (W.card : ℝ) ≤ 2 * A * ∑ i ∈ W, ‖x i - c‖ ^ 2 := by
  obtain ⟨S,hs,hr⟩ := h c
  have hcover : S ⊆ S ∩ W ∪ Wᶜ := by
    intro i hi
    by_cases hi' : i ∈ W
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hi,hi'⟩))
    · exact mem_union.mpr (.inr (mem_compl.mpr hi'))
  have ht := Nat.mul_le_mul_left d ((card_le_card hcover).trans (card_union_le _ _))
  rw [mul_add] at ht
  rw [mul_assoc] at hw
  have hsize : W.card ≤ 2 * A * (S ∩ W).card := by
    rw [mul_assoc]
    have h₁ := Nat.mul_le_mul_right (S ∩ W).card ha
    have h₂ := card_le_univ W
    omega
  have hsum : ((S ∩ W).card : ℝ) ≤ ∑ i ∈ W, ‖x i - c‖ ^ 2 := by
    calc
      _ = ∑ _i ∈ S ∩ W, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ S ∩ W, ‖x i - c‖ ^ 2 := sum_le_sum fun i hi =>
        one_le_pow₀ (hr i (mem_inter.mp hi).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)
  exact (show (W.card : ℝ) ≤ 2 * A * ((S ∩ W).card : ℝ) by exact_mod_cast hsize).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))

def Concentration : Prop :=
  ∀ C : ℕ, ∃ A n₀ : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ P : Finset Core.Point,
    n₀ ≤ P.card → Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    let Q := Core.array o e
    ∀ f : Core.Image Q, ∃ (d : ℕ) (s t : Vec) (H : Finset G),
      0 < d ∧ d ≤ A ∧ s.1 * s.2 ≠ 0 ∧ 2 * Hᶜ.card < G.card / budget C d ∧
      InBox H (Core.row Q f s t) B ∧
      Spread (fun i => (Core.row Q f s t i).1) d ∧
      Spread (fun i => (Core.row Q f s t i).2) d

theorem marginal_of_concentration (tight : Concentration) : MarginalScales := by
  intro C
  obtain ⟨A,n₀,B,hB,ht⟩ := tight C
  refine ⟨A,n₀,max B (2*A),lt_of_lt_of_le hB (le_max_left _ _),?_⟩
  intro P hn hp hd G hG hl o e he Q f
  obtain ⟨d,s,t,H,hp',ha,hs,hh,hbox,h₁,h₂⟩ := ht P hn hp hd G hG hl o e he f
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp'.ne'
  refine ⟨⟨k,ha⟩,s,t,H,hs,hh,?_,?_⟩
  · intro i hi
    exact ⟨(hbox i hi).1.trans (le_max_left _ _),(hbox i hi).2.trans (le_max_left _ _)⟩
  intro W _ hw c
  rw [← Fintype.card_coe G] at hw
  exact ⟨(h₁.moment ha hw c).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sum_nonneg fun _ _ => sq_nonneg _)),
    (h₂.moment ha hw c).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sum_nonneg fun _ _ => sq_nonneg _))⟩

theorem regular_of_concentration (h : Concentration) (g : GraphExclusion) :
    RegularCharts := regular_of_scales_graph (marginal_of_concentration h) g

end Erdos657.Charts
