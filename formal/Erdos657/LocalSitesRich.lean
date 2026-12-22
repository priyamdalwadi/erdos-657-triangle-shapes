import Erdos657.PackingEnergy
import Mathlib.Data.Int.Interval

/-!
# Crossed motion counts with concentrated source bins

Write p and q for the numbers of matches in the two directions. When
q is nonzero, all p sources lie within a bounded range of integer bins.
Counting ordered pairs of sources first gives the extra saving in p(p−1).
Cauchy–Schwarz then controls pq when p and q are both at least two.
If one of them is one, the other must be large on the tail.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Packing
open scoped Classical

variable {α β γ Λ : Type*} {G : Finset γ} {U : Finset α} {V : Finset β}
  {S : γ → Finset α} {T : γ → Finset β} {K L m n : ℕ} {a : α → ℤ}

/-- Two matched sources determine the motion. After fixing one target,
the other is forced by the edge label. -/
theorem cross_overlap {f : γ → α → β} {d : α → α → Λ} {e : β → β → Λ}
    (target : ∀ g ∈ G, ∀ x ∈ S g, f g x ∈ V)
    (preserve : ∀ g ∈ G, ∀ x ∈ S g, ∀ y ∈ S g, e (f g x) (f g y) = d x y)
    (pin : ∀ x ∈ V, Set.InjOn (e x) V)
    (unique : ∀ g ∈ G, ∀ k ∈ G, ∀ x ∈ S g, ∀ y ∈ S g, x ≠ y →
      x ∈ S k → y ∈ S k → f g x = f k x → f g y = f k y → g = k)
    (x y : α) (hxy : x ≠ y) : (hits G S x y).card ≤ V.card := by
  apply card_le_card_of_injOn (fun g => f g x)
  · intro g hg
    obtain ⟨hg,hgx,_⟩ := mem_filter.mp hg
    exact target g hg x hgx
  intro g hg k hk he
  obtain ⟨hg,hgx,hgy⟩ := mem_filter.mp hg
  obtain ⟨hk,hkx,hky⟩ := mem_filter.mp hk
  apply unique g hg k hk x hgx y hgy hxy hkx hky he
  apply pin _ (target g hg x hgx) (target g hg y hgy) (target k hk y hky)
  change f g x = f k x at he
  rw [preserve g hg x hgx y hgy, he, preserve k hk x hkx y hky]

/-- Ordered pairs of different matches, counted in ℝ. -/
def distinctPairs (p : ℕ) : ℝ := p * ((p : ℝ) - 1)

theorem distinctPairs_nonneg (p : ℕ) : 0 ≤ distinctPairs p := by
  rcases p.eq_zero_or_pos with h | h
  · simp [h, distinctPairs]
  exact mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ p by omega)))

private theorem distinct_sum (A : Finset α) (f : α → α → ℝ)
    (hf : ∀ x ∈ A, ∀ y ∈ A, f x y = 1) :
    distinctPairs A.card = ∑ x ∈ A, ∑ y ∈ A, off f x y := by
  have h₁ : (∑ x ∈ A, ∑ y ∈ A, f x y) = ∑ _x ∈ A, ∑ _y ∈ A, (1 : ℝ) :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => hf x hx y hy
  have h₂ : (∑ x ∈ A, f x x) = ∑ _x ∈ A, (1 : ℝ) :=
    sum_congr rfl fun x hx => hf x hx x hx
  have h := diagonal_split A f
  rw [h₁, h₂] at h
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  unfold distinctPairs
  linarith only [h]

theorem total_pairs (hu : U.card ≤ n) (hs : ∀ g ∈ G, S g ⊆ U)
    (ho : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (hits G S x y).card ≤ n) :
    (∑ g ∈ G, distinctPairs (S g).card) ≤ (n : ℝ) ^ 3 := by
  let f (_ _ : α) := (1 : ℝ)
  simp_rw [fun g => distinct_sum (S g) f (fun _ _ _ _ => rfl)]
  refine (off_overlap hs ho f (fun _ _ _ _ => zero_le_one)).trans ?_
  simp only [f, sum_const, nsmul_eq_mul, mul_one]
  calc
    _ ≤ (n : ℝ) * (n * n) := by gcongr
    _ = _ := by ring

private theorem band_count (ha : ∀ z, (U.filter fun x => a x = z).card ≤ m)
    (c : ℤ) (L : ℕ) :
    (U.filter fun y => |c - a y| ≤ L).card ≤ (2 * L + 1) * m := by
  let I := Finset.Icc (c - L) (c + L)
  have hI : I.card = 2 * L + 1 := by unfold I; rw [Int.card_Icc]; omega
  have he : (U.filter fun y => |c - a y| ≤ L) = U.filter fun y => a y ∈ I := by
    ext y
    simp only [I, mem_filter, mem_Icc, abs_le]
    apply and_congr_right
    intro _
    omega
  rw [he, ← sum_card_fiberwise_eq_card_filter]
  exact (sum_le_sum (fun z (_ : z ∈ I) => ha z)).trans (by rw [sum_const, smul_eq_mul, hI])

/-- The ordered pair count gains a factor (2L+1)m/n over the trivial
overlap bound. At radius two the constant is five. -/
theorem close_pairs (hu : U.card ≤ n) (hs : ∀ g ∈ G, S g ⊆ U)
    (ho : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (hits G S x y).card ≤ n)
    (ha : ∀ z, (U.filter fun x => a x = z).card ≤ m)
    (hclose : ∀ g ∈ G, 0 < (T g).card → ∀ x ∈ S g, ∀ y ∈ S g, |a x - a y| ≤ L) :
    (∑ g ∈ G.filter (fun g => 0 < (T g).card), distinctPairs (S g).card) ≤
      (2 * (L : ℝ) + 1) * m * (n : ℝ) ^ 2 := by
  let H := G.filter (fun g => 0 < (T g).card)
  let f (x y : α) : ℝ := if |a x - a y| ≤ L then 1 else 0
  have hf (g : γ) (hg : g ∈ H) (x : α) (hx : x ∈ S g) (y : α) (hy : y ∈ S g) :
      f x y = 1 := if_pos (hclose g (mem_filter.mp hg).1 (mem_filter.mp hg).2 x hx y hy)
  have hh : ∀ g ∈ H, S g ⊆ U := fun g hg => hs g (mem_filter.mp hg).1
  have hh' : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (hits H S x y).card ≤ n := by
    intro x hx y hy hxy
    have hsub : hits H S x y ⊆ hits G S x y := filter_subset_filter _ (filter_subset _ _)
    exact (card_le_card hsub).trans (ho x hx y hy hxy)
  have hrow (x : α) : (∑ y ∈ U, f x y) ≤ (2 * (L : ℝ) + 1) * m := by
    simp only [f, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast band_count ha (a x) L
  have he : (∑ g ∈ H, distinctPairs (S g).card) =
      ∑ g ∈ H, ∑ x ∈ S g, ∑ y ∈ S g, off f x y :=
    sum_congr rfl fun g hg => distinct_sum (S g) f (hf g hg)
  refine he.trans_le ((off_overlap hh hh' f (fun _ _ _ _ => by unfold f; split <;> norm_num)).trans ?_)
  calc
    _ ≤ (n : ℝ) * (∑ _x ∈ U, (2 * (L : ℝ) + 1) * m) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hrow x) (Nat.cast_nonneg _)
    _ = (n : ℝ) * (U.card * ((2 * (L : ℝ) + 1) * m)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (n * ((2 * (L : ℝ) + 1) * m)) := by gcongr
    _ = _ := by ring

section Numerical

private theorem singleton_bound {q : ℕ} (hK : 2 ≤ K) (h : K ≤ q) :
    (q : ℝ) ≤ (2 / K : ℝ) * distinctPairs q := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have he : (K : ℝ) + 2 ≤ 2 * (q : ℝ) := by exact_mod_cast (show K + 2 ≤ 2 * q by omega)
  rw [div_mul_eq_mul_div, le_div_iff₀ hk, distinctPairs]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

private theorem double_bound {p : ℕ} (h : 2 ≤ p) :
    (p : ℝ) ^ 2 ≤ 2 * distinctPairs p := by
  unfold distinctPairs
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

private theorem cross_term (p q : ℕ) (hK : 2 ≤ K) :
    (p : ℝ) * q ≤ (if p + q ≤ K then (p : ℝ) * q else 0) +
      (2 / K : ℝ) * (distinctPairs p + distinctPairs q) +
      2 * (Real.sqrt (distinctPairs p) * Real.sqrt (distinctPairs q)) := by
  have hp := distinctPairs_nonneg p
  have hq := distinctPairs_nonneg q
  split
  · exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  rename_i h
  rw [zero_add]
  by_cases hz : p = 0 ∨ q = 0
  · rcases hz with h | h <;> subst_vars <;> simp only [Nat.cast_zero, zero_mul, mul_zero] <;>
      positivity
  by_cases h₁ : p = 1
  · subst p
    rw [Nat.cast_one, one_mul]
    refine (singleton_bound hK (show K ≤ q by omega)).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  by_cases h₂ : q = 1
  · subst q
    rw [Nat.cast_one, mul_one]
    refine (singleton_bound hK (show K ≤ p by omega)).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
  exact (mul_le_mul (double_bound (show 2 ≤ p by omega)) (double_bound (show 2 ≤ q by omega))
    (sq_nonneg _) (by positivity)).trans_eq (by ring)

private theorem sum_cross {p q : γ → ℕ} {B : ℝ} (hK : 2 ≤ K)
    (hp : (∑ g ∈ G, distinctPairs (p g)) ≤ (n : ℝ) ^ 3)
    (hq : (∑ g ∈ G, distinctPairs (q g)) ≤ (n : ℝ) ^ 3)
    (hs : (∑ g ∈ G, distinctPairs (p g)) ≤ B * n ^ 2) :
    (∑ g ∈ G, (p g : ℝ) * q g) ≤
      (∑ g ∈ G.filter (fun g => p g + q g ≤ K), (p g : ℝ) * q g) +
      4 * (n : ℝ) ^ 3 / K + 2 * Real.sqrt (B * n ^ 5) := by
  have cs := sum_mul_sq_le_sq_mul_sq G (fun g => Real.sqrt (distinctPairs (p g)))
    (fun g => Real.sqrt (distinctPairs (q g)))
  simp_rw [Real.sq_sqrt (distinctPairs_nonneg _)] at cs
  have hq' : 0 ≤ ∑ g ∈ G, distinctPairs (q g) := sum_nonneg fun _ _ => distinctPairs_nonneg _
  have hb : 0 ≤ B * n ^ 2 := (sum_nonneg fun _ _ => distinctPairs_nonneg _).trans hs
  have hprod := cs.trans (mul_le_mul hs hq hq' hb)
  rw [show B * n ^ 2 * (n : ℝ) ^ 3 = B * (n : ℝ) ^ 5 by ring] at hprod
  have hsqrt := Real.le_sqrt_of_sq_le hprod
  refine (sum_le_sum (s := G) (fun g _ => cross_term (p g) (q g) hK)).trans ?_
  simp only [sum_add_distrib, ← sum_filter, ← mul_sum]
  refine add_le_add (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
  exact (mul_le_mul_of_nonneg_left (add_le_add hp hq)
    (by positivity : (0 : ℝ) ≤ 2 / K)).trans_eq (by ring)

end Numerical

/-- Crossed energy, separated into bounded motions, motions with a
singleton side, and motions with two or more matches on each side. -/
theorem crossed_energy (hu : U.card ≤ n) (hv : V.card ≤ n)
    (hs : ∀ g ∈ G, S g ⊆ U) (ht : ∀ g ∈ G, T g ⊆ V)
    (os : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (hits G S x y).card ≤ n)
    (ot : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (hits G T x y).card ≤ n)
    (ha : ∀ z, (U.filter fun x => a x = z).card ≤ m)
    (hclose : ∀ g ∈ G, 0 < (T g).card → ∀ x ∈ S g, ∀ y ∈ S g, |a x - a y| ≤ L)
    (hK : 2 ≤ K) :
    (∑ g ∈ G, ((S g).card : ℝ) * (T g).card) ≤
      (∑ g ∈ G.filter (fun g => (S g).card + (T g).card ≤ K),
        ((S g).card : ℝ) * (T g).card) +
      4 * (n : ℝ) ^ 3 / K + 2 * Real.sqrt ((2 * (L : ℝ) + 1) * m * (n : ℝ) ^ 5) := by
  let H := G.filter (fun g => 0 < (T g).card)
  have hsub : H ⊆ G := filter_subset _ _
  have he : (∑ g ∈ H, ((S g).card : ℝ) * (T g).card) =
      ∑ g ∈ G, ((S g).card : ℝ) * (T g).card := by
    refine sum_subset hsub fun g hg hh => ?_
    have hz : (T g).card = 0 := Nat.eq_zero_of_not_pos fun h => hh (mem_filter.mpr ⟨hg,h⟩)
    rw [hz, Nat.cast_zero, mul_zero]
  have hp : (∑ g ∈ H, distinctPairs (S g).card) ≤ (n : ℝ) ^ 3 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => distinctPairs_nonneg _)).trans
      (total_pairs hu hs os)
  have hq : (∑ g ∈ H, distinctPairs (T g).card) ≤ (n : ℝ) ^ 3 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => distinctPairs_nonneg _)).trans
      (total_pairs hv ht ot)
  rw [← he]
  refine (sum_cross (G := H) (p := fun g => (S g).card) (q := fun g => (T g).card)
    hK hp hq (close_pairs hu hs os ha hclose)).trans ?_
  exact add_le_add (add_le_add (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ hsub) (fun _ _ _ => by positivity)) le_rfl) le_rfl

end Erdos657.Lower.LocalSites
