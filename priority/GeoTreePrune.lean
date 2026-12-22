import GeoTreeMotion
import IslandForceRankFamily

/-!
# Removing source cells below the target resolution in a length family
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Geometry.Grid Erdos657.Geometry.IslandForce
open scoped Classical

variable {ι α γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I L i : ℕ} {ε η τ : ℝ}
  {W E : ι → ℝ} {R : ℕ → ι → ℝ} {x : ι}

theorem Cuts.target_tie (c : Cuts P W R L τ) (hi : i < L) (hx : x ∈ P)
    (drop : ((band P W (R (i+1) x) x).card:ℝ) ≤ ε/2 * (band P W (R i x) x).card) :
    ((tie P (label P W R L i) (indexAt P W R (i+1)) x).card:ℝ) ≤
      ε/2 * (cell P (label P W R L i) (label P W R L i x)).card := by
  rw [c.label_cell hi hx]
  refine le_trans ?_ drop
  apply Nat.cast_le.mpr
  refine card_le_card fun y hy => ?_
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  have yp := (mem_cell.mp hy).1
  refine mem_filter.mpr ⟨yp,le_of_not_gt fun far => ?_⟩
  rcases lt_trichotomy (W y) (W x) with l|l|l
  · exact ((c.frame.index_lt hi hx yp).mpr ⟨far,l⟩).ne e
  · rw [l,sub_self,abs_zero] at far
    exact (c.pos _ hi x hx).not_gt far
  have ne : R (i+1) y < |W x-W y| := by
    by_contra! le
    rw [c.same _ hi _ yp _ hx le,abs_sub_comm] at far
    exact far.not_ge le
  exact ((c.frame.index_lt hi yp hx).mpr ⟨ne,l⟩).ne e.symm

theorem remains (m : Family P G S a) (hc : G.card ≤ C * P.card)
    (many : P.card^2 ≤ I * ∑ g ∈ G, (S g).card)
    (tv : ∀ g ∈ G, ∀ x ∈ S g, a g x ∈ V)
    (cuts : Cuts P W R L τ) (q : ι → α)
    (parents : ∀ x ∈ V, ∀ y ∈ V, q y = q x → |W y-W x| ≤ R L x)
    (hn : 0 ≤ η) (small : ∀ z ∈ P, (P.image q).card *
      ((cell P W (W z)).card:ℝ) ≤ η * P.card)
    (cap : 2*(I:ℝ)*C*η ≤ 1) :
    P.card^2 ≤ 2 * I * ∑ g ∈ G, (resolved P (S g) (a g) W R L).card := by
  let D (g : γ) := resolved P (S g) (a g) W R L
  let B (g : γ) := lag (S g) (a g) (address P W R L) W
  have le (g : γ) (hg : g ∈ G) : ((B g).card:ℝ) ≤ η * P.card := by
    refine le_trans ?_ (lag_small (m.source g hg) (m.target g hg) small)
    apply Nat.cast_le.mpr
    refine card_le_card fun x hx => ?_
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨m.source g hg hx,mem_image_of_mem _ (mem_filter.mpr ⟨hx,?_⟩)⟩
    intro y hy eq
    exact e _ hy ((cuts.frame.tag le_rfl (m.target g hg _ hx) (m.target g hg _ hy)).mpr
      (parents _ (tv g hg x hx) _ (tv g hg y hy) eq))
  have total := sum_le_sum le
  rw [sum_const,nsmul_eq_mul] at total
  have bound : 2*I * (∑ g ∈ G, (B g).card) ≤ P.card^2 := by
    have h : 2*(I:ℝ)*(∑ g ∈ G, ((B g).card:ℝ)) ≤ (P.card:ℝ)^2 := by
      have ac : (G.card:ℝ) ≤ C * (P.card:ℝ) := by exact_mod_cast hc
      refine (mul_le_mul_of_nonneg_left (total.trans
        (mul_le_mul_of_nonneg_right ac (by positivity))) (by positivity : 0 ≤ 2*(I:ℝ))).trans ?_
      linarith only [mul_le_mul_of_nonneg_right cap (sq_nonneg (P.card:ℝ))]
    exact_mod_cast h
  have e : ∑ g ∈ G, (S g).card = (∑ g ∈ G, (D g).card) + ∑ g ∈ G, (B g).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun g _ =>
      (card_sdiff_add_card_eq_card (show B g ⊆ S g from filter_subset _ _)).symm
  change P.card^2 ≤ 2 * I * ∑ g ∈ G, (D g).card
  rw [e,mul_add] at many
  rw [mul_assoc] at bound ⊢
  omega

theorem respect_resolved {D : Finset ι} {b : ι → ι}
    (sub : D ⊆ P) (tgt : ∀ x ∈ D, b x ∈ P) (cuts : Cuts P W R L τ)
    (prec : Precision P W E R L) (h : Shadow D b W E) :
    Respect (resolved P D b W R L) b W R L := by
  intro x hx y hy i hi
  have t := h.move prec cuts sub tgt hx hy hi
  exact ⟨⟨h.stay prec cuts sub tgt (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hi,
    fun e => le_of_not_gt fun l => (t l).1.not_ge e⟩,fun l => (t l).2⟩

#print axioms remains
end Erdos657.Geometry.Tree
