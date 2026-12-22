import Erdos657.Derivative

/-!
# Finite cancellation on motion domains and length classes

The input is a family of residual columns u. The output bounds the total
squared sums of each column against a prescribed bounded test on each set.
The test can vary with the set. Only the off-diagonal overlap of sets has
to be bounded when we charge the diagonal explicitly.
-/

namespace Erdos657.Packing
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {ι γ J : Type*}

def gram (I : Finset J) (u : J → ι → ℂ) (x y : ι) : ℂ :=
  ∑ i ∈ I, u i x * conj (u i y)

def mass (U : Finset ι) (I : Finset J) (u : J → ι → ℂ) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ U, ‖gram I u x y‖

def test (S : Finset ι) (h u : ι → ℂ) : ℂ := ∑ x ∈ S, h x * u x

private theorem norm_square (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem test_identity (I : Finset J) (u : J → ι → ℂ) (S : Finset ι) (h : ι → ℂ) :
    ∑ i ∈ I, ‖test S h (u i)‖ ^ 2 =
      (∑ x ∈ S, ∑ y ∈ S, h x * conj (h y) * gram I u x y).re := by
  simp_rw [norm_square, test, map_sum, map_mul, sum_mul, mul_sum]
  rw [← Complex.re_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [gram, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem test_bound (I : Finset J) (u : J → ι → ℂ) (S : Finset ι) (h : ι → ℂ)
    {L : ℝ} (hb : ∀ x ∈ S, ‖h x‖ ≤ L) :
    ∑ i ∈ I, ‖test S h (u i)‖ ^ 2 ≤
      L ^ 2 * ∑ x ∈ S, ∑ y ∈ S, ‖gram I u x y‖ := by
  rw [test_identity]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun x hx => (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hb x hx) (hb y hy) (norm_nonneg _) ((norm_nonneg _).trans (hb x hx)))
    (norm_nonneg _)

def hits (G : Finset γ) (S : γ → Finset ι) (x y : ι) :=
  G.filter (fun g => x ∈ S g ∧ y ∈ S g)

theorem pair_count {U : Finset ι} {G : Finset γ} {S : γ → Finset ι}
    (hS : ∀ g ∈ G, S g ⊆ U) (f : ι → ι → ℝ) :
    ∑ g ∈ G, ∑ x ∈ S g, ∑ y ∈ S g, f x y =
      ∑ x ∈ U, ∑ y ∈ U, ((hits G S x y).card : ℝ) * f x y := by
  have aux (g : γ) (hg : g ∈ G) :
      ∑ x ∈ S g, ∑ y ∈ S g, f x y =
        ∑ x ∈ U, ∑ y ∈ U, if x ∈ S g ∧ y ∈ S g then f x y else 0 := by
    have he : U.filter (· ∈ S g) = S g := by ext; simp; exact fun h => hS g hg h
    have ht (x : ι) : (∑ y ∈ U, if x ∈ S g ∧ y ∈ S g then f x y else 0) =
        if x ∈ S g then ∑ y ∈ S g, f x y else 0 := by
      by_cases h : x ∈ S g
      · simp only [h, true_and, if_true, ← sum_filter, he]
      · simp [h]
    simp_rw [ht, ← sum_filter, he]
  rw [sum_congr rfl aux, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem overlap_bound {U : Finset ι} {G : Finset γ} {S : γ → Finset ι}
    (hS : ∀ g ∈ G, S g ⊆ U) {N : ℕ}
    (ho : ∀ x ∈ U, ∀ y ∈ U, (hits G S x y).card ≤ N)
    (f : ι → ι → ℝ) (hf : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ f x y) :
    ∑ g ∈ G, ∑ x ∈ S g, ∑ y ∈ S g, f x y ≤
      N * ∑ x ∈ U, ∑ y ∈ U, f x y := by
  rw [pair_count hS, mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum]
  exact sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ho x hx y hy)) (hf x hx y hy)


def off (f : ι → ι → ℝ) (x y : ι) := if x = y then 0 else f x y

theorem diagonal_split (S : Finset ι) (f : ι → ι → ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, f x y =
      (∑ x ∈ S, f x x) + ∑ x ∈ S, ∑ y ∈ S, off f x y := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have ht : f x x = ∑ y ∈ S, if x = y then f x y else 0 := by simp [hx]
  rw [ht, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by by_cases h : x = y <;> simp [off, h]

theorem off_overlap {U : Finset ι} {G : Finset γ} {S : γ → Finset ι}
    (hS : ∀ g ∈ G, S g ⊆ U) {N : ℕ}
    (ho : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (hits G S x y).card ≤ N)
    (f : ι → ι → ℝ) (hf : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ f x y) :
    ∑ g ∈ G, ∑ x ∈ S g, ∑ y ∈ S g, off f x y ≤
      N * ∑ x ∈ U, ∑ y ∈ U, f x y := by
  rw [pair_count hS, mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  by_cases hxy : x = y
  · simp only [off, if_pos hxy, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hf x hx y hy)
  rw [off, if_neg hxy]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ho x hx y hy hxy)) (hf x hx y hy)

theorem gram_diag {U : Finset ι} {I : Finset J} {u : J → ι → ℂ} {R : ℝ}
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R) (x : ι) (hx : x ∈ U) :
    ‖gram I u x x‖ ≤ I.card * R ^ 2 := by
  unfold gram
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul, RCLike.norm_conj, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hu i hi x hx) _

theorem motion_bound {U : Finset ι} {G : Finset γ} {S : γ → Finset ι}
    (hS : ∀ g ∈ G, S g ⊆ U) {N : ℕ}
    (ho : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (hits G S x y).card ≤ N)
    {I : Finset J} {u : J → ι → ℂ} {R L : ℝ}
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    (h : γ → ι → ℂ) (hb : ∀ g ∈ G, ∀ x ∈ S g, ‖h g x‖ ≤ L) :
    ∑ g ∈ G, ∑ i ∈ I, ‖test (S g) (h g) (u i)‖ ^ 2 ≤
      L ^ 2 * ((∑ g ∈ G, ((S g).card : ℝ)) * (I.card * R ^ 2) + N * mass U I u) := by
  let f (x y : ι) := ‖gram I u x y‖
  refine (sum_le_sum fun g hg => test_bound I u (S g) (h g) (hb g hg)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change (∑ g ∈ G, ∑ x ∈ S g, ∑ y ∈ S g, f x y) ≤ _
  simp_rw [diagonal_split _ f]
  rw [sum_add_distrib]
  refine add_le_add ?_ (off_overlap hS ho f fun _ _ _ _ => norm_nonneg _)
  rw [sum_mul]
  refine sum_le_sum fun g hg => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => gram_diag hu x (hS g hg hx)


/-- A motion has a domain of matches in U, preserves labels on this domain,
and two distinct matches determine it within the chosen family. -/
structure Motions {Λ : Type*} (U : Finset ι) (d : ι → ι → Λ) (G : Finset γ)
    (S : γ → Finset ι) (a : γ → ι → ι) : Prop where
  source : ∀ g ∈ G, S g ⊆ U
  target : ∀ g ∈ G, ∀ x ∈ S g, a g x ∈ U
  preserve : ∀ g ∈ G, ∀ x ∈ S g, ∀ y ∈ S g, d (a g x) (a g y) = d x y
  unique : ∀ g ∈ G, ∀ k ∈ G, ∀ x ∈ S g, ∀ y ∈ S g, x ≠ y →
    x ∈ S k → y ∈ S k → a g x = a k x → a g y = a k y → g = k

variable {Λ : Type*} {U : Finset ι} {G : Finset γ} {S : γ → Finset ι}
  {a : γ → ι → ι} {d : ι → ι → Λ}

theorem Motions.overlap (m : Motions U d G S a)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (x y : ι) (hxy : x ≠ y) :
    (hits G S x y).card ≤ U.card := by
  apply card_le_card_of_injOn (fun g => a g x)
  · intro g hg
    obtain ⟨hg,hgx,_⟩ := mem_filter.mp hg
    exact m.target g hg x hgx
  intro g hg k hk he
  obtain ⟨hg,hgx,hgy⟩ := mem_filter.mp hg
  obtain ⟨hk,hkx,hky⟩ := mem_filter.mp hk
  apply m.unique g hg k hk x hgx y hgy hxy hkx hky he
  apply pin _ (m.target g hg x hgx) (m.target g hg y hgy) (m.target k hk y hky)
  change a g x = a k x at he
  rw [m.preserve g hg x hgx y hgy, he, m.preserve k hk x hkx y hky]

theorem Motions.count (m : Motions U d G S a)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) :
    ∑ g ∈ G, (S g).card * (((S g).card : ℝ) - 1) ≤ (U.card : ℝ) ^ 3 := by
  let f (_ _ : ι) := (1 : ℝ)
  have aux (A : Finset ι) : (A.card : ℝ) * ((A.card : ℝ) - 1) =
      ∑ x ∈ A, ∑ y ∈ A, off f x y := by
    have H := diagonal_split A f
    simp only [f, sum_const, nsmul_eq_mul, mul_one] at H
    unfold f
    linarith
  simp_rw [aux]
  refine (off_overlap m.source (fun x _ y _ => m.overlap pin x y) f
    (fun _ _ _ _ => zero_le_one)).trans ?_
  simp only [f, sum_const, nsmul_eq_mul, mul_one]
  exact le_of_eq (by ring)

theorem Motions.large (m : Motions U d G S a)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) {K : ℝ} (hK : 0 < K)
    (hs : ∀ g ∈ G, K + 1 ≤ ((S g).card : ℝ)) :
    (∑ g ∈ G, ((S g).card : ℝ)) ≤ (U.card : ℝ) ^ 3 / K := by
  rw [le_div_iff₀ hK, sum_mul]
  refine le_trans (sum_le_sum fun g hg => ?_) (m.count pin)
  exact mul_le_mul_of_nonneg_left (by linarith only [hs g hg]) (Nat.cast_nonneg _)


/-- Quantitative form with normalized whole-family error ε. -/
theorem Motions.test_sq (m : Motions U d G S a)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) {K : ℝ} (hK : 0 < K)
    (hs : ∀ g ∈ G, K + 1 ≤ ((S g).card : ℝ))
    {I : Finset J} {u : J → ι → ℂ} {R L ε : ℝ}
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    (hm : mass U I u ≤ ε * I.card * (U.card : ℝ) ^ 2)
    (h : γ → ι → ℂ) (hb : ∀ g ∈ G, ∀ x ∈ S g, ‖h g x‖ ≤ L) :
    ∑ g ∈ G, ∑ i ∈ I, ‖test (S g) (h g) (u i)‖ ^ 2 ≤
      L ^ 2 * (R ^ 2 / K + ε) * I.card * (U.card : ℝ) ^ 3 := by
  have ho := fun x (_ : x ∈ U) y (_ : y ∈ U) => m.overlap pin x y
  refine (motion_bound m.source ho hu h hb).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (m.large pin hK hs) (by positivity : 0 ≤ I.card * R ^ 2))
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

theorem Motions.weighted (m : Motions U d G S a)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) {K : ℝ} (hK : 1 ≤ K)
    (hs : ∀ g ∈ G, K + 1 ≤ ((S g).card : ℝ))
    {I : Finset J} {u : J → ι → ℂ} {R L ε ρ : ℝ}
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    (hm : mass U I u ≤ ε * I.card * (U.card : ℝ) ^ 2)
    (h : γ → ι → ℂ) (hb : ∀ g ∈ G, ∀ x ∈ S g, ‖h g x‖ ≤ L)
    (hr : 0 ≤ ρ) (hr' : 2 * L ^ 2 * (R ^ 2 / K + ε) ≤ ρ ^ 2) :
    ∑ g ∈ G, ∑ i ∈ I, ((S g).card : ℝ) * ‖test (S g) (h g) (u i)‖ ≤
      ρ * I.card * (U.card : ℝ) ^ 3 := by
  have ht := m.test_sq pin (by linarith : 0 < K) hs hu hm h hb
  have hc : ∑ g ∈ G, ((S g).card : ℝ) ^ 2 ≤ 2 * (U.card : ℝ) ^ 3 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.count pin) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum fun g hg => ?_
    have hl : 2 ≤ ((S g).card : ℝ) := by linarith only [hs g hg, hK]
    nlinarith
  have hi : ∑ g ∈ G, ∑ _i ∈ I, ((S g).card : ℝ) ^ 2 ≤
      I.card * (2 * (U.card : ℝ) ^ 3) := by
    simp only [sum_const, nsmul_eq_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  have cs := sum_mul_sq_le_sq_mul_sq (G ×ˢ I)
    (fun p => ((S p.1).card : ℝ)) (fun p => ‖test (S p.1) (h p.1) (u p.2)‖)
  simp only [sum_product] at cs
  have hh := cs.trans (mul_le_mul hi ht (by positivity) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine hh.trans ?_
  convert mul_le_mul_of_nonneg_right hr' (by positivity :
    0 ≤ ((I.card : ℝ) * (U.card : ℝ) ^ 3) ^ 2) using 1 <;> ring

end
end Erdos657.Packing
