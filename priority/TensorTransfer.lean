import TensorShift
import TensorApprox
import TensorDiscard
import SelectedReject

/-!
# A uniform estimate for mismatched comparisons
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Core Erdos657.Derivative
open Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

def modelCost (L R δ : ℝ) := 2 * loss L R (8*R^2*δ) + 2 * (16*R^2*δ)

theorem choose_cost (L R : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ modelCost L R δ ≤ b := by
  have h : Continuous (modelCost L R) := by unfold modelCost loss; fun_prop
  obtain ⟨r,hr,he⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := 0)) b hb
  have hsmall := he (x := r/2) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith)
  rw [Real.dist_eq,show modelCost L R 0 = 0 by simp [modelCost,loss],sub_zero] at hsmall
  exact ⟨r/2,by positivity,le_trans (le_abs_self _) hsmall.le⟩

variable {P G : Finset Point} {o e : G} {U : Finset G} {I : Finset (G → Vec)}
  {R δ : ℝ} {C : ℕ}

def interactionEdge (I : Finset (G → Vec)) (i : G → Vec) :=
  tensor (noise I first i) (noise I second i)

theorem discrepancy_cost (hp : Proper P) (hd : (distances P).card ≤ C * P.card)
    (hg : G ⊆ P) (hg' : 7 * P.card ≤ 8 * G.card) (ho : e ≠ o) (hu : 8 * Uᶜ.card < G.card)
    (hi : I.Nonempty) (hr : 1 ≤ R) (he : 0 < δ)
    (ha : ∀ X ∈ I, Admits (array o e) U R X) (hs : Selected U I δ)
    (ma : mass U I (noise I first) ≤ δ * I.card * (U.card : ℝ)^2)
    (mb : mass U I (noise I second) ≤ δ * I.card * (U.card : ℝ)^2) :
    (∑ x ∈ U, ∑ y ∈ U, edgeCost I (interactionEdge I) (errorEdge I first second) x y) ≤
      modelCost (2*C+1 : ℕ) R δ * I.card * (U.card : ℝ)^2 := by
  obtain ⟨_,D,d,hc,hmem,pin,lab⟩ := labels hp hd hg hg' ho hu
  have hn : ∀ X ∈ I, Normalized U R X := fun X hx => (ha X hx).1
  have u (X) (hx : X ∈ I) (x) (h : x ∈ U) : ‖noise I first X x‖ ≤ 2*R :=
    noise_norm (zero_le_one.trans hr) (fun Y hy => ((hn Y hy).2.2.2.2 x h).1) X hx
  have v (X) (hx : X ∈ I) (x) (h : x ∈ U) : ‖noise I second X x‖ ≤ 2*R :=
    noise_norm (zero_le_one.trans hr) (fun Y hy => ((hn Y hy).2.2.2.2 x h).2) X hx
  have hd' : (D.card : ℝ) ≤ (↑(2*C+1 : ℕ) : ℝ)*U.card := by exact_mod_cast hc
  have hw : ∀ X ∈ I, ∃ w : ℝ → ℂ, (∀ r ∈ D, ‖w r‖ ≤ 4*R^2) ∧
      ∀ x ∈ U, ∀ y ∈ U, prodGap (first X) (second X) x y = w (d x y) := by
    intro X hx
    obtain ⟨h,f,s,t,rfl⟩ := ha X hx
    exact lab f s t h
  exact edgeCost_total hi (approx_error hr (by positivity) he hs hn hmem pin hd' hw)
    (tensor_mean he.le u v ma mb)

theorem equal_gap (ho : e ≠ o) {x y z w : G}
    (h : len (sites (array o e) x, sites (array o e) y) =
      len (sites (array o e) w, sites (array o e) z))
    {X : G → Vec} (hx : Admits (array o e) U R X) :
    prodGap (first X) (second X) x y = prodGap (first X) (second X) z w := by
  obtain ⟨_,f,s,t,rfl⟩ := hx
  have e' : Core.d y x = Core.d z w := by
    rw [← Core.scale ho y x,← Core.scale ho z w]
    exact congrArg (fun d : realField (array o e) => (d : ℝ) * Core.d e o) h
  rw [Core.d_symm] at e'
  have eq := (Core.split_eq ho x y z w).mpr e'
  change Rigidity.distSq (row (array o e) f s t x) (row (array o e) f s t y) =
    Rigidity.distSq (row (array o e) f s t z) (row (array o e) f s t w)
  simp only [row,Function.comp_apply,Rigidity.distSq_normalize,eq]


theorem mismatch_bound (hp : Proper P) (hd : (distances P).card ≤ C * P.card)
    (hg : G ⊆ P) (hg' : 7 * P.card ≤ 8 * G.card) (ho : e ≠ o) (hu : 8 * Uᶜ.card < G.card)
    (hi : I.Nonempty) (hr : 1 ≤ R) (he : 0 < δ)
    (ha : ∀ X ∈ I, Admits (array o e) U R X) (hs : Selected U I δ)
    (ma : mass U I (noise I first) ≤ δ * I.card * (U.card : ℝ)^2)
    (mb : mass U I (noise I second) ≤ δ * I.card * (U.card : ℝ)^2)
    {t c β : ℝ} (ht : 0 < t) (hc : 0 < c) (hb : 0 < β)
    (cost : modelCost (2*C+1 : ℕ) R δ ≤ c*β/4)
    {E : Finset (PairSite (realField (array o e)))}
    (sub : E ⊆ (univ.image (sites (array o e))) ×ˢ (univ.image (sites (array o e)))) :
    ((mismatches U (sites (array o e)) I (stretch t (noise I first))
      (stretch t⁻¹ (noise I second)) c E).card : ℝ) ≤ β * G.card^3 := by
  have h₁ := discrepancy_cost hp hd hg hg' ho hu hi hr he ha hs ma mb
  let T := interactionEdge I
  let f := errorEdge I first second
  let W := edgeCost I T f
  obtain ⟨_,proper,card,_⟩ := Charts.sites_data hg hp ho
  obtain ⟨k,hk⟩ := tensor_decompose I (first (ι := G)) second
  have h₂ : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
      len (sites (array o e) x,sites (array o e) y) =
      len (sites (array o e) w,sites (array o e) z) →
      discrepancy I (stretch t (noise I first)) (stretch t⁻¹ (noise I second)) x y z w ≤
        W x y + W z w := by
    intro x _ y _ z _ w _ eq
    simp only [discrepancy,stretch_tensor ht]
    refine edgeCost_controls hi T f x y z w (k x y - k z w) ?_
    intro X hX
    unfold T interactionEdge f
    rw [hk,hk,equal_gap ho eq (ha X hX)]
    ring
  have h₃ := mismatches_le proper sub hc (fun x _ y _ => edgeCost_nonneg I T f x y) h₁ h₂
  rw [card] at h₃
  have le : (U.card : ℝ) ≤ G.card := by
    exact_mod_cast (show U.card ≤ G.card by simpa only [Fintype.card_coe] using card_le_univ U)
  have h₄ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost
    (Nat.cast_nonneg I.card)) (sq_nonneg (U.card : ℝ))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2) (by positivity))
  have hm : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hi)
  apply le_of_mul_le_mul_left _ (mul_pos hc hm)
  exact h₃.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄
    (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg _)).trans_eq (by ring))

#print axioms mismatch_bound

end Erdos657.Geometry
