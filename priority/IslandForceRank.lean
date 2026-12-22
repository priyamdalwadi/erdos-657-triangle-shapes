import IslandForceRankCharge

/-!
# A bounded number of synchronized rank levels

Every ordered source-target pair occurs in at most one matching.
The lower bound applies to every level, whereas the sum of the upper
bounds is independent of depth. No incidence or tail estimate is used.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I : ℕ} {ε : ℝ}

set_option maxHeartbeats 900000 in
theorem rank_bound (m : Family P G S a) (hn : 0 < P.card)
    (hc : G.card ≤ C * P.card) (many : P.card^2 ≤ I * ∑ g ∈ G, (S g).card)
    (hv : V ⊆ P) (tv : ∀ g ∈ G, ∀ x ∈ S g, a g x ∈ V)
    {q : ℕ → ι → α} {f : ℕ → ι → ℝ} {L : ℕ}
    {p : ℕ → γ → ι → β} {u : ℕ → γ → ι → ℝ}
    (src : ∀ i < L, ∀ g ∈ G, Ordered P (p i g) (p (i+1) g) (u i g))
    (ord : ∀ i < L, Ordered P (q i) (q (i+1)) (f i))
    (syn : ∀ i < L, ∀ g ∈ G, Sync (S g) (a g) (q i) (f i) (p i g) (u i g))
    (he : 0 < ε) (small : 6*(I:ℝ)*ε ≤ 1)
    (ties : ∀ i < L, ∀ x ∈ V, ((tie P (q i) (f i) x).card:ℝ) ≤
      ε/2 * (cell P (q i) (q i x)).card)
    (t : ℕ → ι → α → ℝ)
    (pred : ∀ i < L, ∀ g ∈ G, ∀ x ∈ S g,
      t i x (q i (a g x)) ≤ frac P (p i g) (u i g) x ∧
      1 - t i x (q i (a g x)) ≤ frac P (p i g) (-(u i g)) x) :
    (L:ℝ)*ε^2 ≤ 256*C*I^2 := by
  have direct := family_score m src ord syn
  have back := family_score (u := fun i g => -(u i g)) (f := fun i => -(f i))
    m (fun i hi g hg => (src i hi g hg).neg) (fun i hi => (ord i hi).neg)
    (fun i hi g hg => (syn i hi g hg).neg)
  have bound := sum_le_sum (s := range L) fun i hi =>
    layer_lower (p := p i) (u := u i) m many hv tv he small (ties i (mem_range.mp hi)) (t i) (pred i (mem_range.mp hi))
  rw [sum_const,nsmul_eq_mul,card_range,← mul_sum,sum_add_distrib] at bound
  have upper := bound.trans (mul_le_mul_of_nonneg_left (add_le_add direct back) (by positivity))
  have g : (G.card:ℝ) ≤ (C:ℝ)*P.card := by exact_mod_cast hc
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos.mpr hn : (0:ℝ) < P.card) 4)
  linarith only [upper,mul_le_mul_of_nonneg_right g
    (by positivity : (0:ℝ) ≤ 256*(I:ℝ)^2*P.card^3)]

#print axioms rank_bound
end Erdos657.Geometry.IslandForce
