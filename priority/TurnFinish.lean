import TurnEstimate

/-!
# Closing the packing estimate
The repeated motions are controlled at a fixed cutoff, uniformly in the
number of sites. Stretching the two coordinates reciprocally preserves
the interaction tensor.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Core Erdos657.Derivative
open scoped Classical

theorem choose_tail (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ N : ℕ, 1 ≤ (N : ℝ) ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧
      2*R^2*((2*R)^2/N+ε) ≤ ρ^2 ∧ tailLoss R ε ρ ≤ b := by
  let f (t : ℝ) := tailLoss R t (Real.sqrt (2*R^2*(t+t)))
  have h : Continuous f := by unfold f tailLoss; fun_prop
  obtain ⟨r,hr,he⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := 0)) b hb
  let ε := r/2
  have hε : 0 < ε := by unfold ε; positivity
  have hs := he (x := ε) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos hε]
    unfold ε
    linarith)
  rw [Real.dist_eq,show f 0 = 0 by simp [f,tailLoss],sub_zero] at hs
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 ((2*R)^2/ε))
  obtain ⟨hn,hk⟩ := max_lt_iff.mp hN
  refine ⟨N,hn.le,ε,hε,Real.sqrt (2*R^2*(ε+ε)),Real.sqrt_nonneg _,?_,
    le_trans (le_abs_self _) hs.le⟩
  rw [Real.sq_sqrt (by positivity)]
  have h' := (div_lt_iff₀ hε).mp hk
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left ((div_le_iff₀ (by linarith : 0 < (N : ℝ))).mpr
      (by rw [mul_comm ε]; exact h'.le)) _) (by positivity)

set_option maxHeartbeats 900000 in
theorem double_rich : DoubleRich := by
  intro C R η β hR he hb
  have hc : 0 < tol η := by unfold tol; positivity
  obtain ⟨N,hn,ε,hε,ρ,hr,hr',hs⟩ := choose_tail R (mul_pos hc hb)
  refine ⟨(N+1)^2,ε,hε,0,?_⟩
  intro P _ hp _ G hg _ o e ho U _ I hi ha _ ma mb t ht _ _ u v D X E hm symm
  obtain ⟨inj,proper,_,_⟩ := Charts.sites_data hg hp ho
  let _ : Nonempty G := ⟨o⟩
  let B := Function.invFun X
  have inv : Function.LeftInverse B X := Function.leftInverse_invFun inj
  have pr : Proper (U.image X) := by
    have s := image_mono X (subset_univ U)
    intro x hx y hy z hz
    exact proper _ (s hx) _ (s hy) _ (s hz)
  have sub := hm.sub (P := U.image X) (fun _ hx => mem_image_of_mem X hx)
  have total := tail_energy hR hε.le ha ma mb sub pr inv (hm.ne inj) symm hn hr hr'
  have hd (x : G) : 0 ≤ D x := by
    have h := allowance_pos (height R η) he
    unfold D adjusted Geometry.weight intensity
    positivity
  have im : 0 < (I.card : ℝ) := by exact_mod_cast card_pos.mpr hi
  let S := twice E ((N+1)^2)
  have low (p) (h : p ∈ S) : tol η * I.card ≤
      tensorSq I (noise I first) (noise I second) (B p.1.1) (B p.1.2) := by
    have h₁ : p.1 ∈ E := (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    obtain ⟨x,_,y,_,_,ex,ey,strong⟩ := hm _ h₁
    rw [← ex,← ey,inv x,inv y]
    apply le_of_mul_le_mul_left _ im
    have htensor : tensorSq I u v x y = tensorSq I (noise I first) (noise I second) x y := by
      simp only [tensorSq,u,v,stretch_tensor ht]
    rw [Strong,htensor] at strong
    exact le_trans (by ring_nf; exact le_rfl : (I.card : ℝ) * (tol η * I.card) ≤
      tol η * I.card^2) ((le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (mul_nonneg (hd x) (hd y)))).trans strong)
  have lo := sum_le_sum low
  rw [sum_const,nsmul_eq_mul] at lo
  have hU : (U.card : ℝ) ≤ G.card := by
    exact_mod_cast (show U.card ≤ G.card by simpa using card_le_univ U)
  apply le_of_mul_le_mul_right _ (mul_pos hc im)
  exact (lo.trans total).trans (calc
    _ ≤ tol η * β * I.card * (U.card : ℝ)^3 := by gcongr
    _ ≤ tol η * β * I.card * (G.card : ℝ)^3 := by gcongr
    _ = _ := by ring)

theorem packing : Core.Packing := packing_of_tail double_rich

#print axioms double_rich
#print axioms packing

end Erdos657.Geometry
