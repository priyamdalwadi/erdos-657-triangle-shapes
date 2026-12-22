import GeoTreeWindow

/-!
# Suppression of rich motions on an ordered hierarchy

At one level the total squared change of conditional ranks is small.
Remaining matches have few possible destinations by rank dispersion.
The only extra cost in counting these matches is the diagonal.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι α β γ Λ : Type} {P : Finset ι} {G : Finset γ} {S : γ → Finset ι}
  {a : γ → ι → ι} {d : ι → ι → Λ} {ε k : ℝ} {h : ι → ι → ℝ}

set_option maxHeartbeats 600000 in
theorem bracket_tail (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((S g).card : ℝ))
    {q : ℕ → ι → α} {f : ℕ → ι → ℝ} {L : ℕ} (hl : 0 < L)
    {p : ℕ → γ → ι → β} {u : ℕ → γ → ι → ℝ}
    (endpts : ((P.image (q L)).card:ℝ) ≤ k)
    (last : ∀ g ∈ G, Refines P (p L g) (q L))
    (src : ∀ i < L, ∀ g ∈ G, Ordered P (p i g) (p (i+1) g) (u i g))
    (ord : ∀ i < L, Ordered P (q i) (q (i+1)) (f i))
    (syn : ∀ i < L, ∀ g ∈ G, Sync (S g) (a g) (q i) (f i) (p i g) (u i g))
    (he : 0 < ε) (ties : ∀ i < L, ∀ x ∈ P, ((tie P (q i) (f i) x).card:ℝ)
      ≤ ε/2 * (cell P (q i) (q i x)).card)
    (t : ℕ → ι → α → ℝ)
    (pred : ∀ i < L, ∀ g ∈ G, ∀ x ∈ S g,
      t i x (q i (a g x)) ≤ frac P (p i g) (u i g) x ∧
      1 - t i x (q i (a g x)) ≤ frac P (p i g) (-(u i g)) x) :
    ∑ g ∈ G, ((S g).card:ℝ)^2 ≤ (6 * ε + 2 / k + 256 / (L * ε^2)) * (P.card:ℝ)^3 := by
  let V i := frac P (q i) (f i)
  let W i g := frac P (p i g) (u i g)
  let V' i := frac P (q i) (-(f i))
  let W' i g := frac P (p i g) (-(u i g))
  let c i := score G S a (V i) (W i) + score G S a (V' i) (W' i)
  have total : ∑ i ∈ range L, c i ≤ 16 * (P.card:ℝ)^3 := by
    have l := total_score m pin hk big endpts last src ord syn
    have l' := total_score m pin hk big endpts last (u := fun i g => -(u i g))
      (f := fun i => -(f i)) (fun i hi g hg => (src i hi g hg).neg)
      (fun i hi => (ord i hi).neg) (fun i hi g hg => (syn i hi g hg).neg)
    simp only [c,V,W,V',W',sum_add_distrib]
    exact (add_le_add l l').trans_eq (by ring)
  obtain ⟨i,hi,sm⟩ := exists_min_image (range L) c (nonempty_range_iff.mpr hl.ne')
  have il := mem_range.mp hi
  let h (x y : ι) := t i x (q i y) - V i y
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
  have e : c i ≤ 16 * (P.card:ℝ)^3 / L := by
    rw [le_div_iff₀ hp,mul_comm]
    have le := (sum_le_sum sm).trans total
    rw [sum_const,nsmul_eq_mul,card_range] at le
    exact le
  have thin : Thin P (q i) (f i) ε := thin_of_uniform he.le (fun x hx =>
    (ties i il x hx).trans (mul_le_mul_of_nonneg_right (half_le_self he.le) (Nat.cast_nonneg _)))
  have l := low_sq m pin hk big he (h := h) (fun x _ => thin.interval he.le (t i x))
  have high (g : γ) (hg : g ∈ G) (x : ι) (hx : x ∈ S g) (le : ε < |h x (a g x)|) :
      ε/2 ≤ |W i g x - V i (a g x)| + |W' i g x - V' i (a g x)| := by
    obtain ⟨lo,up⟩ := pred i il g hg x hx
    have hy := m.target g hg x hx
    apply two_errors lo up _ le
    unfold V V'
    rw [rank_sum hy]
    have pos : 0 < ((cell P (q i) (q i (a g x))).card:ℝ) := Nat.cast_pos.mpr (cell_pos hy)
    exact add_le_add le_rfl ((div_le_iff₀ pos).mpr (ties i il _ hy))
  refine (sum_le_sum (s := G) (fun g hg => double_charge S a h (V i) (W i g) (V' i)
      (W' i g) g he (high g hg))).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_div,← mul_sum,sum_add_distrib]
  refine (add_le_add (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4))
      (sq_nonneg (ε/2)))).trans_eq ?_
  ring

#print axioms bracket_tail
end Erdos657.Geometry.Tree
