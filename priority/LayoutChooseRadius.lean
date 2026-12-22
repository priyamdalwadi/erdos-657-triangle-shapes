import GeoTreeData
import GuardMergeScale

/-!
# Monotone selection of simultaneous empty gaps

For a positive lower scale, choose the least larger radius which
separates all pair distances in the rounded image. The least-radius
choice is monotone in that lower scale. A finite annulus count bounds
the enlargement in terms of the number of distinct centers.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Geometry.Grid
open scoped Classical

variable {ι : Type} {P V : Finset ι} {Z : ι → ℂ} {E : ι → ℝ}
  {t : ℕ → ι → ℝ} {L B : ℕ} {ε η H : ℝ}


def layoutGap (B : ℕ) : ℝ := (16*distortion B+2)^(B^2+1)

theorem layoutGap_base (B : ℕ) : 4 < 16*distortion B+2 := by
  unfold distortion
  have e : 2 ≤ (B:ℝ)^2 + 2 := by linarith only [sq_nonneg (B:ℝ)]
  nlinarith only [e]

theorem layoutGap_one (B : ℕ) : 1 ≤ layoutGap B :=
  one_le_pow₀ (by linarith only [layoutGap_base B])

def clearRadius (P : Finset ι) (Z : ι → ℂ) (B : ℕ) (r : ℝ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, 4*‖Z y-Z x‖ ≤ r ∨ 4*distortion B*r ≤ ‖Z y-Z x‖

theorem clearRadius_exists (count : (P.image Z).card ≤ B) {s : ℝ} (hs : 0 < s) :
    ∃ r : ℝ, 4*s ≤ r ∧ r < layoutGap B*s ∧ clearRadius P Z B r := by
  let G := P.image Z
  let c := 16*distortion B+2
  have hc : 4 < c := layoutGap_base B
  have hc1 : 1 ≤ c := by linarith only [hc]
  have cnt : (G ×ˢ G).card ≤ B^2 := by
    rw [card_product,sq]
    exact Nat.mul_le_mul count count
  obtain ⟨a,lo,up,clear⟩ := Shells.empty_annulus (G ×ˢ G) cnt
    (fun z => ‖z.2-z.1‖) hc1 hs.le
  refine ⟨4*(a*s),?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right lo hs.le]
  · have cp : 0 < c := by linarith only [hc]
    have l := mul_lt_mul_of_pos_right hc (show 0 < c^(B^2) from by positivity)
    change 4*(a*s) < c^(B^2+1)*s
    rw [pow_succ']
    linarith only [mul_lt_mul_of_pos_right l hs,mul_le_mul_of_nonneg_right up hs.le]
  intro x hx y hy
  rcases clear (Z x,Z y) (mem_product.mpr
    ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩) with e|e
  · exact Or.inl (mul_le_mul_of_nonneg_left e (by norm_num))
  right
  change (16*distortion B+2)*(a*s) < ‖Z y-Z x‖ at e
  linarith only [e,mul_le_mul_of_nonneg_right lo hs.le,hs]

def expanded (P : Finset ι) (Z : ι → ℂ) (B : ℕ) (s : ℝ) :=
  sInf {r : ℝ | 4*s ≤ r ∧ clearRadius P Z B r}

theorem expanded_spec (count : (P.image Z).card ≤ B) {s : ℝ} (hs : 0 < s) :
    4*s ≤ expanded P Z B s ∧ expanded P Z B s < layoutGap B*s ∧
    clearRadius P Z B (expanded P Z B s) := by
  let A : Set ℝ := {r | 4*s ≤ r ∧ clearRadius P Z B r}
  obtain ⟨r,lo,up,ok⟩ := clearRadius_exists count hs
  have hr : r ∈ A := ⟨lo,ok⟩
  have nn : A.Nonempty := ⟨r,hr⟩
  have bd : BddBelow A := ⟨4*s,fun _ e => e.1⟩
  refine ⟨le_csInf nn (fun _ e => e.1),(csInf_le bd hr).trans_lt up,?_⟩
  intro x hx y hy
  by_cases l : 4*‖Z y-Z x‖ ≤ sInf A
  · exact Or.inl l
  obtain ⟨z,hz,small⟩ := exists_lt_of_csInf_lt nn (not_le.mp l)
  have v := (hz.2 x hx y hy).resolve_left small.not_ge
  exact Or.inr ((mul_le_mul_of_nonneg_left (csInf_le bd hz)
    (mul_nonneg (by norm_num) (distortion_pos B).le)).trans v)

theorem expanded_mono (count : (P.image Z).card ≤ B) {s u : ℝ}
    (hs : 0 < s) (le : s ≤ u) : expanded P Z B s ≤ expanded P Z B u := by
  obtain ⟨lo,_,ok⟩ := expanded_spec count (hs.trans_le le)
  exact csInf_le ⟨4*s,fun _ e => e.1⟩ ⟨(mul_le_mul_of_nonneg_left le
    (by norm_num : (0:ℝ) ≤ 4)).trans lo,ok⟩

#print axioms expanded_mono
end Erdos657.Geometry.Tree
