import GeoTreeShadow

/-!
# The tail bound with asynchronous resolution

Only motions with enough matches left after the exceptional resolutions
are discarded need the rank estimate. For the others their whole mass
is charged to the exceptions.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι γ Λ : Type} {P : Finset ι} {G : Finset γ} {S : γ → Finset ι}
  {a : γ → ι → ι} {d : ι → ι → Λ} {ε η k : ℝ} {L : ℕ}

private theorem split_count {u v w k : ℝ}
    (nn : 0 ≤ u) (e : v+w = u) (big : 2*(k+1) ≤ u) :
    u^2 ≤ 4*w^2 + 2*(if k+1 ≤ v then v^2 else 0) := by
  split
  · rw [← e]
    nlinarith only [sq_nonneg (w-v),sq_nonneg w]
  next h =>
    have l : u ≤ 2*w := by linarith
    exact (pow_le_pow_left₀ nn l 2).trans_eq (by ring)

set_option maxHeartbeats 700000 in
theorem shadow_tail (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, 2*(k+1) ≤ ((S g).card:ℝ)) (hl : 0 < L)
    (he : 0 < ε) (hn : 0 ≤ η) (W E : ι → ℝ) (R : ℕ → ι → ℝ)
    (endpts : ((P.image W).card:ℝ) ≤ k) (cuts : Cuts P W R L ε)
    (prec : Precision P W E R L)
    (small : ∀ z ∈ P, (P.image (address P W R L)).card *
      ((cell P W (W z)).card:ℝ) ≤ η * P.card)
    (motions : ∀ g ∈ G, Shadow (S g) (a g) W E) :
    ∑ g ∈ G, ((S g).card:ℝ)^2 ≤
      (8*η + 12*ε + 4/k + 512/(L*ε^2)) * (P.card:ℝ)^3 := by
  let D (g : γ) := resolved P (S g) (a g) W R L
  let F := G.filter fun g => k + 1 ≤ ((D g).card:ℝ)
  let B (g : γ) := lag (S g) (a g) (address P W R L) W
  have sub (g : γ) : D g ⊆ S g := sdiff_subset
  have fg : F ⊆ G := filter_subset _ _
  have mf : Motions P d F D a := by
    refine ⟨fun g hg => (sub g).trans (m.source g (fg hg)),
      fun g hg x hx => m.target g (fg hg) x (sub g hx),
      fun g hg x hx y hy => m.preserve g (fg hg) x (sub g hx) y (sub g hy),?_⟩
    intro g hg l hl x hx y hy ne hx' hy'
    exact m.unique g (fg hg) l (fg hl) _ (sub g hx) _ (sub g hy) ne (sub l hx') (sub l hy')
  have good : ∑ g ∈ F, ((D g).card:ℝ)^2 ≤
      (6*ε + 2/k + 256/(L*ε^2)) * (P.card:ℝ)^3 := by
    refine geometric_tail mf pin hk (fun _ hg => (mem_filter.mp hg).2)
      hl he W R endpts cuts ?_ ?_
    · intro g hg x hx y hy i hi far
      have t := fg hg
      exact (motions g t).move prec cuts (m.source g t) (m.target g t) hx hy hi far
    intro g hg x hx y hy i hi near
    have t := fg hg
    exact (motions g t).stay prec cuts (m.source g t) (m.target g t)
      (sub g hx) (sub g hy) hi near
  have bad := lag_sq m pin hk (fun g hg => by linarith only [big g hg,hk]) endpts hn small
  have l (g : γ) (hg : g ∈ G) :
      ((S g).card:ℝ)^2 ≤ 4*((B g).card:ℝ)^2 +
        2*(if k+1 ≤ ((D g).card:ℝ) then ((D g).card:ℝ)^2 else 0) := by
    refine split_count (Nat.cast_nonneg _) ?_ (big g hg)
    rw [← Nat.cast_add]
    exact congrArg Nat.cast (card_sdiff_add_card_eq_card (show B g ⊆ S g from filter_subset _ _))
  refine (sum_le_sum l).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter]
  refine (add_le_add (mul_le_mul_of_nonneg_left bad (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left good (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  ring

#print axioms shadow_tail
end Erdos657.Geometry.Tree
