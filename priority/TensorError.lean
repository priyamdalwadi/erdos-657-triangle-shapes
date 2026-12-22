import Erdos657.Packing

/-!
# Testing one-slot errors against the length product and residual tensor

The error on an edge is a sum of two terms related by transposition.
It has zero column sum, so the column-independent part of the tensor
decomposition drops out of the pairing with the error. Symmetry reduces
each remaining pairing to three tests.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing
open scoped Classical ComplexConjugate

variable {ι J : Type}

def errorCol (I : Finset J) (a b : J → ι → ℂ) (i : J) (x y : ι) :=
  noise I (fun j z => a j z * b j z) i x -
    noise I a i x * center I b y - noise I b i x * center I a y

def errorEdge (I : Finset J) (a b : J → ι → ℂ) (i : J) (x y : ι) :=
  errorCol I a b i x y + errorCol I a b i y x

def errorCost (U : Finset ι) (I : Finset J) (a b : J → ι → ℂ) :=
  ∑ i ∈ I, ∑ x ∈ U, ∑ y ∈ U, ‖errorEdge I a b i x y‖^2

theorem tensor_decompose (I : Finset J) (a b : J → ι → ℂ) :
    ∃ k : ι → ι → ℂ, ∀ i x y, tensor (noise I a i) (noise I b i) x y =
      errorEdge I a b i x y - prodGap (a i) (b i) x y + k x y := by
  let s := center I (fun j z => a j z * b j z)
  refine ⟨fun x y => s x + s y - center I a x * center I b y -
    center I b x * center I a y,?_⟩
  intro i x y
  unfold tensor errorEdge errorCol noise prodGap s
  ring

theorem errorEdge_sum (I : Finset J) (a b : J → ι → ℂ) (x y : ι) :
    ∑ i ∈ I, errorEdge I a b i x y = 0 := by
  simp only [errorEdge,errorCol,sum_add_distrib,sum_sub_distrib,← sum_mul,noise_sum,zero_mul,
    sub_zero,add_zero]

private def pairing (U : Finset ι) (I : Finset J) (a b : J → ι → ℂ)
    (K : J → ι → ι → ℂ) :=
  ∑ i ∈ I, ∑ x ∈ U, ∑ y ∈ U, (errorEdge I a b i x y * conj (K i x y)).re

private theorem energy_split (U : Finset ι) (I : Finset J) (a b : J → ι → ℂ) :
    errorCost U I a b =
      pairing U I a b (fun i => prodGap (a i) (b i)) +
      pairing U I a b (fun i => tensor (noise I a i) (noise I b i)) := by
  obtain ⟨k,hk⟩ := tensor_decompose I a b
  have e (i : J) (x y : ι) : ‖errorEdge I a b i x y‖^2 =
      (errorEdge I a b i x y * conj (prodGap (a i) (b i) x y)).re +
      (errorEdge I a b i x y * conj (tensor (noise I a i) (noise I b i) x y)).re -
      (errorEdge I a b i x y * conj (k x y)).re := by
    rw [hk i x y,map_add,map_sub,mul_add,mul_sub,Complex.add_re,Complex.sub_re,
      Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
    ring
  have hz : (∑ i ∈ I, ∑ x ∈ U, ∑ y ∈ U, (errorEdge I a b i x y * conj (k x y)).re) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    rw [← Complex.re_sum,← sum_mul,errorEdge_sum,zero_mul,Complex.zero_re]
  simp only [errorCost,e,sum_add_distrib,sum_sub_distrib,hz,sub_zero,pairing]

private theorem pairing_le (U : Finset ι) (I : Finset J) (a b : J → ι → ℂ)
    (K : J → ι → ι → ℂ) (hs : ∀ i x y, K i x y = K i y x) :
    pairing U I a b K ≤
      2 * ((∑ i ∈ I, ‖bil U (noise I (fun j z => a j z * b j z) i) (fun _ => 1) (K i)‖) +
        (∑ i ∈ I, ‖bil U (noise I a i) (center I b) (K i)‖) +
        (∑ i ∈ I, ‖bil U (noise I b i) (center I a) (K i)‖)) := by
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have fold_col :
      (∑ x ∈ U, ∑ y ∈ U, (errorCol I a b i y x * conj (K i x y)).re) =
      ∑ x ∈ U, ∑ y ∈ U, (errorCol I a b i x y * conj (K i x y)).re := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hs i y x]
  have fold_bil :
      (∑ x ∈ U, ∑ y ∈ U, (errorCol I a b i x y * conj (K i x y)).re) =
      (bil U (noise I (fun j z => a j z * b j z) i) (fun _ => 1) (K i) -
        bil U (noise I a i) (center I b) (K i) -
        bil U (noise I b i) (center I a) (K i)).re := by
    simp only [bil,errorCol,mul_one,sub_mul,sum_sub_distrib,Complex.sub_re,Complex.re_sum]
  simp only [errorEdge,add_mul,Complex.add_re,sum_add_distrib,fold_col,fold_bil]
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))) (by norm_num)

theorem error_cost (U : Finset ι) (I : Finset J) (a b : J → ι → ℂ) :
    errorCost U I a b ≤ 2 * (
      (∑ i ∈ I, ‖bil U (noise I (fun j z => a j z * b j z) i) (fun _ => 1)
        (prodGap (a i) (b i))‖) +
      (∑ i ∈ I, ‖bil U (noise I a i) (center I b) (prodGap (a i) (b i))‖) +
      (∑ i ∈ I, ‖bil U (noise I b i) (center I a) (prodGap (a i) (b i))‖) +
      (∑ i ∈ I, ‖bil U (noise I (fun j z => a j z * b j z) i) (fun _ => 1)
        (tensor (noise I a i) (noise I b i))‖) +
      (∑ i ∈ I, ‖bil U (noise I a i) (center I b) (tensor (noise I a i) (noise I b i))‖) +
      (∑ i ∈ I, ‖bil U (noise I b i) (center I a) (tensor (noise I a i) (noise I b i))‖)) := by
  rw [energy_split]
  have h₁ := pairing_le U I a b (fun i => prodGap (a i) (b i))
    (fun i x y => by unfold prodGap; ring)
  have h₂ := pairing_le U I a b (fun i => tensor (noise I a i) (noise I b i))
    (fun i x y => by unfold tensor; ring)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

#print axioms tensor_decompose
#print axioms errorEdge_sum
#print axioms error_cost

end Erdos657.Geometry
