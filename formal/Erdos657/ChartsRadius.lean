import Erdos657.ChartsConcentration
import Erdos657.ChartsPigeonhole

/-!
# Rescaling by the last occupied boxes

A bounded reference population with spread prevents concentration at a
bounded scale. For a large scale use its most distant retained box and
the reference population, which are separated by a definite proportion
of the new scale. We carry this out for the two coordinates separately.
-/

namespace Erdos657.Charts
open Derivative Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Reference (x : ι → ℂ) (k : ℕ) : Prop :=
  ∀ c : ℂ, ∃ S : Finset ι, Fintype.card ι ≤ k * S.card ∧
    ∀ i ∈ S, ‖x i‖ ≤ k ∧ 1 ≤ ‖x i - c‖

def Comparable (x : ι → ℂ) (k : ℕ) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ‖x i‖ ≤ k * max 1 ‖x j‖

theorem rescale {k d : ℕ} {T : Finset (Finset ι)} {x : ι → ℂ}
    (hk : 1 ≤ k) (hd : k ≤ d) (hr : Reference x k)
    (ht : ∀ t ∈ T, Comparable x k t ∧ Fintype.card ι ≤ d * t.card) :
    ∃ a : ℂ, a ≠ 0 ∧ (∀ i ∈ T.biUnion id, ‖a * x i‖ ≤ 4 * (k : ℝ)^2) ∧
      Spread (fun i => a * x i) d := by
  let H := T.biUnion id
  by_cases h : ∀ i ∈ H, ‖x i‖ ≤ 4 * (k : ℝ)^2
  · refine ⟨1,one_ne_zero,by simpa only [one_mul] using h,?_⟩
    intro c
    obtain ⟨S,hs,hsc⟩ := hr c
    exact ⟨S,hs.trans (Nat.mul_le_mul_right _ hd),fun i hi => by simpa using (hsc i hi).2⟩
  push Not at h
  obtain ⟨u,hu,hfar⟩ := h
  obtain ⟨i,hi,hmax⟩ := exists_max_image H (fun j => ‖x j‖) ⟨u,hu⟩
  let r := ‖x i‖
  let K := (k : ℝ)
  have hK : 1 ≤ K := by unfold K; exact_mod_cast hk
  have hK' : 0 < K := by linarith
  have hR : 4 * K ^ 2 < r := hfar.trans_le (hmax _ hu)
  have hr' : 0 < r := lt_trans (by positivity) hR
  have hrK : K < r := by nlinarith only [hK,hR]
  obtain ⟨t,ht',hit⟩ := mem_biUnion.mp hi
  have hnear (j : ι) (hj : j ∈ t) : r ≤ K * ‖x j‖ := by
    have hcmp : r ≤ K * max 1 ‖x j‖ := (ht t ht').1 i hit j hj
    rw [mul_max_of_nonneg _ _ hK'.le,mul_one] at hcmp
    exact (le_max_iff.mp hcmp).resolve_left hrK.not_ge
  let a : ℂ := ((4*K/r : ℝ) : ℂ)
  have ha : ‖a‖ = 4*K/r := by
    unfold a
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; positivity)
  have hx (j) (hj : j ∈ H) : ‖a * x j‖ ≤ 4*K := by
    rw [norm_mul,ha,div_mul_eq_mul_div,div_le_iff₀ hr']
    exact mul_le_mul_of_nonneg_left (hmax j hj) (by positivity)
  refine ⟨a,hn,fun j hj => (hx j hj).trans ?_,?_⟩
  · change 4*K ≤ 4*K^2
    nlinarith
  intro c
  by_cases hc : ‖c‖ ≤ 2
  · refine ⟨t,(ht t ht').2,?_⟩
    intro j hj
    have hbig : 4 ≤ ‖a * x j‖ := by
      rw [norm_mul,ha,div_mul_eq_mul_div,le_div_iff₀ hr',mul_assoc]
      exact mul_le_mul_of_nonneg_left (hnear j hj) (by norm_num)
    linarith only [hbig,hc,norm_sub_norm_le (a * x j) c]
  obtain ⟨S,hS,hs⟩ := hr 0
  refine ⟨S,hS.trans (Nat.mul_le_mul_right _ hd),?_⟩
  intro j hj
  have hsmall : ‖a * x j‖ ≤ 1 := by
    rw [norm_mul,ha,div_mul_eq_mul_div,div_le_iff₀ hr',one_mul]
    have hle : ‖x j‖ ≤ K := (hs j hj).1
    linarith only [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4*K),hR]
  rw [norm_sub_rev]
  linarith only [hc,hsmall,norm_sub_norm_le c (a * x j)]

def BoxCover : Prop :=
  ∀ C : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∃ (F : ℕ → ℕ) (n₀ : ℕ), ∀ P : Finset Core.Point,
    n₀ ≤ P.card → Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    let Q := Core.array o e
    ∀ f : Core.Image Q, ∃ s t : Vec, s.1 * s.2 ≠ 0 ∧
      let x := fun i => (Core.row Q f s t i).1
      let y := fun i => (Core.row Q f s t i).2
      Reference x k ∧ Reference y k ∧
      Cover C k F (fun S => Comparable x k S ∧ Comparable y k S)

theorem concentration_of_boxes (boxes : BoxCover) : Concentration := by
  intro C
  obtain ⟨k,hk,F,n₀,h⟩ := boxes C
  let A := denominator C k F
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨A,n₀+2*budget C A,4*(k : ℝ)^2,by positivity,?_⟩
  intro P hn hp hd G hG hl o e he Q f
  obtain ⟨s,t,hs,h₁,h₂,cover⟩ := h P (by omega) hp hd G hG hl o e he f
  obtain ⟨d,T,hd',ha,ht,hsmall⟩ := cover.trim
  obtain ⟨a,ha',hbound,hspread⟩ := rescale hk (Nat.le_of_succ_le hd') h₁
    (T := T) (fun V hV => ⟨(ht V hV).1.1,(ht V hV).2⟩)
  obtain ⟨b,hb',hbound',hspread'⟩ := rescale hk (Nat.le_of_succ_le hd') h₂
    (T := T) (fun V hV => ⟨(ht V hV).1.2,(ht V hV).2⟩)
  let p : Vec := (a,b)
  have heq : Core.row Q f (p*s) (p*t) = fun i => p * Core.row Q f s t i := by
    funext i
    ext1 <;> simp only [Core.row,Function.comp_apply,Rigidity.normalize,Prod.fst_mul,
      Prod.snd_mul,mul_add,mul_assoc]
  have hdpos : 0 < d := by omega
  refine ⟨d,p*s,p*t,T.biUnion id,hdpos,ha,?_,?_,?_,?_,?_⟩
  · change a * s.1 * (b * s.2) ≠ 0
    rw [mul_mul_mul_comm]
    exact mul_ne_zero (mul_ne_zero ha' hb') hs
  · have hle : budget C d ≤ G.card :=
      (budget_mono C ha).trans (by unfold A at hn; omega)
    have hp' := budget_pos C hdpos
    rw [Fintype.card_coe] at hsmall
    have hm : 4 * (T.biUnion id)ᶜ.card ≤ G.card / budget C d := by
      rw [Nat.le_div_iff_mul_le hp',mul_right_comm]
      exact hsmall
    have := (Nat.le_div_iff_mul_le hp').mpr (show 1 * budget C d ≤ G.card by simpa)
    omega
  · rw [heq]
    exact fun i hi => ⟨hbound i hi,hbound' i hi⟩
  · rw [heq]
    exact hspread
  · rw [heq]
    exact hspread'

theorem regular_of_boxes (h : BoxCover) (g : GraphExclusion) : RegularCharts :=
  regular_of_concentration (concentration_of_boxes h) g

end Erdos657.Charts
