import Erdos657.Euclidean
import Mathlib.Tactic.Linarith

/-!
# Passing from a multiplier to the minimum over configurations

This file uses only the basic point and distance definitions in the
Euclidean module. The source of the multiplier is kept separate.
-/
namespace Minimum657

open Finset Filter Erdos657.Euclidean

noncomputable def site (i : ℕ) : Plane := WithLp.toLp 2 ![(3 : ℝ)^i, 0]

lemma site_sq (i j : ℕ) : dist (site i) (site j) ^ 2 = ((3 : ℝ)^i - 3^j)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [site]

lemma mono : StrictMono (fun i : ℕ => (3 : ℝ)^i) :=
  pow_right_strictMono₀ (by norm_num)

lemma site_injective : Function.Injective site := by
  intro i j h
  apply mono.injective
  exact congrArg (fun a : Plane => a 0) h

private lemma le_center {i j k : ℕ} (h : (3 : ℝ)^i + 3^j = 2*3^k) : i ≤ k := by
  by_contra! he
  have hu : (3 : ℝ)^(k+1) ≤ 3^i := mono.monotone he
  rw [pow_succ] at hu
  linarith [show (0 : ℝ) < 3^k by positivity, show (0 : ℝ) < 3^j by positivity]

lemma proper_sites (n : ℕ) : Proper ((range n).image site) := by
  intro x hx y hy z hz h
  obtain ⟨k, _, rfl⟩ := mem_image.mp hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  obtain ⟨j, _, rfl⟩ := mem_image.mp hz
  have hsq := congrArg (fun u : ℝ => u ^ 2) h
  change dist (site k) (site i) ^ 2 = dist (site k) (site j) ^ 2 at hsq
  rw [site_sq, site_sq] at hsq
  apply congrArg site
  apply mono.injective
  change (3 : ℝ)^i = 3^j
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · linarith
  · have hi : (3 : ℝ)^i ≤ 3^k := mono.monotone (le_center (j := j) (by linarith))
    have hj : (3 : ℝ)^j ≤ 3^k := mono.monotone (le_center (j := i) (by linarith))
    linarith

def counts (n : ℕ) : Set ℕ :=
  {m | ∃ P : Finset Plane, P.card = n ∧ Proper P ∧ (distances P).card = m}

theorem feasible (n : ℕ) : (counts n).Nonempty :=
  ⟨_, (range n).image site, (card_image_of_injective _ site_injective).trans (card_range n),
    proper_sites n, rfl⟩

noncomputable def D (n : ℕ) : ℕ := sInf (counts n)

theorem attained (n : ℕ) : ∃ P : Finset Plane, P.card = n ∧ Proper P ∧ (distances P).card = D n :=
  Nat.sInf_mem (feasible n)


/-- Direct formulation on three distinct vertices. No area condition. -/
def Scalene (P : Finset Plane) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
    dist x y ≠ dist y z ∧ dist y z ≠ dist z x ∧ dist z x ≠ dist x y

theorem proper_iff_scalene (P : Finset Plane) : Proper P ↔ Scalene P := by
  constructor
  · intro hp x hx y hy z hz hxy hyz hxz
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
    · exact hxz (hp y hy hx hz ((dist_comm y x).trans he))
    · exact hxy (hp z hz hx hy (he.symm.trans (dist_comm y z)))
    · exact hyz (hp x hx hy hz (he.symm.trans (dist_comm z x)))
  · intro hs x hx y hy z hz he
    change dist x y = dist x z at he
    by_contra h
    have hxy : x ≠ y := by
      rintro rfl
      exact h (dist_eq_zero.mp (he.symm.trans (dist_self _)))
    have hxz : x ≠ z := by
      rintro rfl
      exact h (dist_eq_zero.mp (he.trans (dist_self _))).symm
    exact (hs y hy x hx z hz hxy.symm hxz h).1 ((dist_comm y x).trans he)

theorem D_scalene (n : ℕ) : D n =
    sInf {m : ℕ | ∃ P : Finset Plane, P.card = n ∧ Scalene P ∧ (distances P).card = m} := by
  simp only [D, counts, proper_iff_scalene]

theorem D_le {n : ℕ} {P : Finset Plane} (hn : P.card = n) (hp : Scalene P) :
    D n ≤ (distances P).card :=
  Nat.sInf_le (s := counts n) ⟨P, hn, (proper_iff_scalene P).mpr hp, rfl⟩

theorem minimum_limit
    (h : ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
      ∀ n : ℕ, ∀ A : Finset Plane, A.card = n → Proper A →
        f n * (n : ℝ) ≤ ((distances A).card : ℝ)) :
    Tendsto (fun n : ℕ => (D n : ℝ) / (n : ℝ)) atTop atTop := by
  obtain ⟨f, hf, hu⟩ := h
  refine tendsto_atTop_mono' _ ?_ hf
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply (le_div_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn)).mpr
  obtain ⟨A, hc, hp, hD⟩ := attained n
  rw [← hD]
  exact hu n A hc hp

end Minimum657
