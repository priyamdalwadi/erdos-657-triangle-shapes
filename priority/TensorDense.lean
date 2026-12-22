import TensorScale

/-!
# Dense edges with a tensor energy gap

Cauchy gives a lower bound for the total squared tensor norm. The product
bound for the diagonal weights leaves a positive gap after subtracting
47 percent of the diagonal product. Removing the diagonal uses the same
pointwise bound as counting the remaining large entries.
-/
namespace Erdos657.Packing
open Finset
open scoped Classical
noncomputable section
variable {ι J : Type*} {U : Finset ι} {I : Finset J}
  {u v : J → ι → ℂ} {D : ι → ℝ} {η τ R : ℝ}

theorem interaction_cauchy (U : Finset ι) (I : Finset J) (u v : J → ι → ℂ) :
    (∑ i ∈ I, interaction U (u i) (v i))^2 ≤
      (I.card * (U.card : ℝ)^2) * ∑ x ∈ U, ∑ y ∈ U, tensorSq I u v x y := by
  have cs := sum_mul_sq_le_sq_mul_sq (I ×ˢ (U ×ˢ U)) (fun _ => (1:ℝ))
    (fun p => ‖tensor (u p.1) (v p.1) p.2.1 p.2.2‖)
  simp only [sum_product,card_product,Nat.cast_mul,Nat.cast_pow,one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← sq] at cs
  refine cs.trans_eq ?_
  congr 1
  unfold tensorSq
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem tensorSq_total (hn : U.Nonempty) (he : 0 < η)
    (hmix : η * I.card * (U.card : ℝ)^2 ≤ ∑ i ∈ I, interaction U (u i) (v i)) :
    η^2 * ((I.card : ℝ)*U.card)^2 ≤
      (I.card : ℝ) * ∑ x ∈ U, ∑ y ∈ U, tensorSq I u v x y := by
  have hn' : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn')
  have hcs := (pow_le_pow_left₀ (by positivity) hmix 2).trans (interaction_cauchy U I u v)
  linarith only [hcs]

theorem tensorSq_upper (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    (hv : ∀ i ∈ I, ∀ x ∈ U, ‖v i x‖ ≤ R) {x y : ι} (hx : x ∈ U) (hy : y ∈ U) :
    tensorSq I u v x y ≤ I.card * (4*R^4) := by
  unfold tensorSq
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  have hR := (norm_nonneg _).trans (hu i hi x hx)
  have h : ‖tensor (u i) (v i) x y‖ ≤ R*R + R*R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (hu i hi x hx) (hv i hi y hy) (norm_nonneg _) hR)
      (mul_le_mul (hv i hi x hx) (hu i hi y hy) (norm_nonneg _) hR)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

private theorem threshold_sum (U : Finset ι) (H F : ι → ι → ℝ) (B : ℝ)
    (hf : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ F x y)
    (hm : ∀ x ∈ U, ∀ y ∈ U, H x y ≤ B) :
    (∑ x ∈ U, ∑ y ∈ U, H x y) ≤ (∑ x ∈ U, ∑ y ∈ U, F x y) +
      ((U ×ˢ U).filter (fun p => p.1 ≠ p.2 ∧ F p.1 p.2 ≤ H p.1 p.2)).card * B +
      U.card * B := by
  rw [← sum_product',← sum_product',← nsmul_eq_mul,← sum_const,sum_filter,
    ← diag_card U,diag_eq_filter,← nsmul_eq_mul,← sum_const,sum_filter,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have h := hf _ hx _ hy
  have up := hm _ hx _ hy
  by_cases e : p.1 = p.2
  · simp only [e,ne_eq,not_true_eq_false,false_and,↓reduceIte,add_zero]
    rw [e] at up h
    exact up.trans (le_add_of_nonneg_left h)
  by_cases g : F p.1 p.2 ≤ H p.1 p.2
  · simp only [e,ne_eq,not_false_eq_true,g,true_and,↓reduceIte,add_zero]
    exact up.trans (le_add_of_nonneg_left h)
  simp only [e,ne_eq,not_false_eq_true,g,true_and,↓reduceIte,add_zero]
  exact (lt_of_not_ge g).le

def densePairs (U : Finset ι) (I : Finset J) (u v : J → ι → ℂ) (D : ι → ℝ) (η : ℝ) :=
  (U ×ˢ U).filter fun p => p.1 ≠ p.2 ∧
    0.47 * D p.1 * D p.2 + 0.01 * η^2 * (I.card : ℝ)^2 ≤
      (I.card : ℝ) * tensorSq I u v p.1 p.2

theorem densePairs_swap {x y : ι} (h : (x,y) ∈ densePairs U I u v D η) :
    (y,x) ∈ densePairs U I u v D η := by
  obtain ⟨hxy,ne,e⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have flip : tensorSq I u v x y = tensorSq I u v y x := by
    refine sum_congr rfl fun i _ => ?_
    have h' : tensor (u i) (v i) x y = tensor (u i) (v i) y x := by unfold tensor; ring
    rw [h']
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,Ne.symm ne,?_⟩
  dsimp at e ⊢
  rw [← flip,mul_right_comm 0.47]
  exact e

private theorem count_gap {n m H E T : ℝ} (hm : 0 < m) (hn : 0 < n) (hR : 1 ≤ R)
    (hsize : 400*R^4 ≤ η^2*n) (hτ : 4*τ ≤ 0.01*η^2*(m*n)^2)
    (hmix : η^2*(m*n)^2 ≤ H) (hprod : E ≤ 2*H + 4*τ)
    (hsum : H ≤ 0.47*E + n^2*(0.01*η^2*m^2) + T*(4*m^2*R^4) + n*(4*m^2*R^4)) :
    η^2/(200*R^4)*n^2 ≤ T := by
  have hR' : 0 < R := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
  linarith only [hmix,hprod,hsum,hτ,mul_le_mul_of_nonneg_right hsize
    (by positivity : 0 ≤ n*m^2),sq_nonneg (η*m*n)]

theorem tensor_dense (hn : U.Nonempty) (hm : I.Nonempty) (hR : 1 ≤ R) (he : 0 < η)
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    (hv : ∀ i ∈ I, ∀ x ∈ U, ‖v i x‖ ≤ R)
    (hd : ∀ x ∈ U, 0 ≤ D x)
    (hsize : 400*R^4 ≤ η^2*U.card)
    (hτ : 4*τ ≤ 0.01*η^2*((I.card : ℝ)*U.card)^2)
    (hmix : η * I.card * (U.card : ℝ)^2 ≤ ∑ i ∈ I, interaction U (u i) (v i))
    (hprod : (∑ x ∈ U, ∑ y ∈ U, D x * D y) ≤
      2 * (I.card : ℝ) * (∑ x ∈ U, ∑ y ∈ U, tensorSq I u v x y) + 4*τ) :
    η^2/(200*R^4)*(U.card : ℝ)^2 ≤ (densePairs U I u v D η).card := by
  rw [mul_assoc 2] at hprod
  refine count_gap (Nat.cast_pos.mpr (card_pos.mpr hm)) (Nat.cast_pos.mpr (card_pos.mpr hn))
    hR hsize hτ (tensorSq_total hn he hmix) hprod ?_
  have h := threshold_sum U (fun x y => (I.card : ℝ) * tensorSq I u v x y)
    (fun x y => 0.47 * D x * D y + 0.01 * η^2 * (I.card : ℝ)^2)
    (4*(I.card : ℝ)^2*R^4)
    (fun x hx y hy => by
      have h₁ := hd x hx
      have h₂ := hd y hy
      positivity)
    (fun x hx y hy => (mul_le_mul_of_nonneg_left (tensorSq_upper hu hv hx hy)
      (Nat.cast_nonneg _)).trans_eq (by ring))
  have hdiag : (∑ x ∈ U, ∑ y ∈ U, (0.47 * D x * D y + 0.01 * η^2 * (I.card : ℝ)^2)) =
      0.47 * (∑ x ∈ U, ∑ y ∈ U, D x * D y) +
      (U.card : ℝ)^2 * (0.01 * η^2 * (I.card : ℝ)^2) := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_assoc (0.47 : ℝ),← mul_sum]
    ring
  rw [hdiag] at h
  simpa only [← mul_sum,densePairs] using h

#print axioms interaction_cauchy
#print axioms densePairs_swap
#print axioms tensor_dense

end
end Erdos657.Packing
