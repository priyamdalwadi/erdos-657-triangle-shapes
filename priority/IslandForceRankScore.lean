import IslandForceRankFamily
import IslandForceRankInterval

/-!
# Summing the cost of rank discrepancies for a matching family

Squared changes of ranks telescope. At a fixed layer only a small
fraction of target ranks is predictable from a fixed source and the
target's parent, because the graphs of the matchings are disjoint.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I : ℕ} {ε : ℝ}

variable {q : ℕ → ι → α} {f : ℕ → ι → ℝ} {L : ℕ}
  {p : ℕ → γ → ι → β} {u : ℕ → γ → ι → ℝ}

set_option maxHeartbeats 650000 in
theorem family_score (m : Family P G S a)
    (src : ∀ i < L, ∀ g ∈ G, Ordered P (p i g) (p (i+1) g) (u i g))
    (ord : ∀ i < L, Ordered P (q i) (q (i+1)) (f i))
    (syn : ∀ i < L, ∀ g ∈ G, Sync (S g) (a g) (q i) (f i) (p i g) (u i g)) :
    ∑ i ∈ range L, score G S a (frac P (q i) (f i)) (fun g => frac P (p i g) (u i g))
      ≤ 4 * (P.card : ℝ)^3 := by
  let E (i : ℕ) := 2 * ((∑ g ∈ G, cost P (p i g) (S g)) +
    (∑ g ∈ G, cost P (q i) (targets S a g)))
  have step (i : ℕ) (hi : i ∈ range L) :
      score G S a (frac P (q i) (f i)) (fun g => frac P (p i g) (u i g)) ≤ E (i+1) - E i := by
    have il := mem_range.mp hi
    simp only [E,← mul_sub,← sum_add_distrib,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun g hg => ?_
    exact (drift_sq (m.source g hg) (image_subset_iff.mpr (m.target g hg)) (m.inj g hg)
      (ord i il) (src i il g hg) (syn i il g hg)).trans_eq (by unfold targets; ring)
  refine (sum_le_sum step).trans ?_
  rw [sum_range_sub]
  have nn : 0 ≤ E 0 := mul_nonneg (by norm_num) (add_nonneg
    (sum_nonneg fun _ _ => cost_nonneg _ _ _) (sum_nonneg fun _ _ => cost_nonneg _ _ _))
  exact (sub_le_self _ nn).trans (total_budget m _ _)

theorem low_mass (m : Family P G S a) (hv : V ⊆ P)
    (tv : ∀ g ∈ G, ∀ x ∈ S g, a g x ∈ V)
    {q : ι → α} {f : ι → ℝ} (he : 0 ≤ ε)
    (ties : ∀ x ∈ V, ((tie P q f x).card:ℝ) ≤ ε/2 * (cell P q (q x)).card)
    (t : ι → α → ℝ) :
    (∑ g ∈ G, ((Tree.low S a (fun x y => t x (q y) - frac P q f y) ε g).card:ℝ))
      ≤ 3*ε*(P.card:ℝ)^2 := by
  let B (x : ι) := V.filter fun y => |t x (q y) - frac P q f y| ≤ ε
  let T := P.biUnion fun x => (B x).image fun y => (x,y)
  let D := Tree.low S a (fun x y => t x (q y) - frac P q f y) ε
  have sub (g) (_ : g ∈ G) : D g ⊆ S g := filter_subset _ _
  have count : ∑ g ∈ G, (D g).card ≤ T.card := by
    apply (m.restrict sub).count
    intro g hg x hx
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨x,m.source g hg hx,mem_image.mpr
      ⟨a g x,mem_filter.mpr ⟨tv g hg x hx,e⟩,rfl⟩⟩
  have sum := sum_le_sum (s := P) (fun x _ => target_rank hv ties he (t x))
  rw [sum_const,nsmul_eq_mul] at sum
  have bound : T.card ≤ ∑ x ∈ P, (B x).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  change (∑ g ∈ G, ((D g).card:ℝ)) ≤ _
  rw [← Nat.cast_sum]
  refine (Nat.cast_le.mpr (count.trans bound)).trans ?_
  rw [Nat.cast_sum]
  exact sum.trans_eq (by ring)

#print axioms family_score
#print axioms low_mass
end Erdos657.Geometry.IslandForce
