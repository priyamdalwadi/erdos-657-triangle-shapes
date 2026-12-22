import GridMotion

/-!
# From high match density to high population density

A motion with moderate partition energy cannot put a large fraction
of its sources in a set of cells of very small total population.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues
open scoped Classical

variable {ι α : Type} {P D : Finset ι}

theorem support_mass (sub : D ⊆ P) (q : ι → α)
    (A : α → Prop) [DecidablePred A] :
    (P.card : ℝ) * ((D.filter fun x => A (q x)).card : ℝ)^2 ≤
      (P.filter fun x => A (q x)).card * cost P q D := by
  rcases P.eq_empty_or_nonempty with e|hp
  · simp [e]
  have pos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hp)
  let t (x : ι) := if A (q x) then (1:ℝ) else 0
  have h := row_test sub t (q := q) (fun _ _ _ _ e => by simp only [t,e])
  have c := sum_mul_sq_le_sq_mul_sq P t (row P q D)
  rw [h,row_energy sub,mul_pow] at c
  have t1 : ∑ x ∈ D, t x = ((D.filter fun x => A (q x)).card : ℝ) := by
    simp only [t,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have t2 : ∑ x ∈ P, t x ^ 2 = ((P.filter fun x => A (q x)).card : ℝ) := by
    have eq (x) : t x ^ 2 = t x := by unfold t; split <;> simp
    simp only [eq,t,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [t1,t2] at c
  apply le_of_mul_le_mul_left _ pos
  linarith only [c]

theorem support_density (sub : D ⊆ P) (q : ι → α)
    (A : α → Prop) [DecidablePred A] {R ρ : ℝ}
    (positive : D.Nonempty) (hρ : 0 ≤ ρ)
    (h : cost P q D ≤ R * (D.card : ℝ)^2)
    (ha : ρ * D.card ≤ ((D.filter fun x => A (q x)).card : ℝ)) :
    ρ^2 * (P.card : ℝ) ≤ R * (P.filter fun x => A (q x)).card := by
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr positive) :
    0 < (D.card : ℝ)) 2)
  calc
    _ = (P.card : ℝ) * (ρ * D.card)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2)
      (Nat.cast_nonneg P.card)).trans (support_mass sub q A)
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

section Comparisons

variable {K : Subfield ℝ} {U : Finset (Plane K)}
  {op : Quad K → Turn K} {f : Plane K → Plane K} {G : Finset (Turn K)}
  {S : Finset (Quad K)}

theorem count_sub (act : Action op f) (unit : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1)
    (sub : S ⊆ cycles U U) (ne : ∀ p ∈ S, p.1.1 ≠ p.1.2)
    (inc : ∀ p ∈ S, op p ∈ G) :
    (S.card : ℝ) ≤ ∑ g ∈ G, ((sites U f g).card : ℝ)^2 := by
  have hs : S ⊆ comparisons U op G := fun p hp =>
    mem_filter.mpr ⟨sub hp,ne p hp,inc p hp⟩
  have maps : Set.MapsTo op (comparisons U op G : Set (Quad K)) G :=
    fun _ h => (mem_filter.mp h).2.2
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum]
  refine sum_le_sum fun g hg => ?_
  rw [frame_fiber act (unit g hg) hg,← Nat.cast_pow]
  apply Nat.cast_le.mpr
  exact card_image_le.trans (by rw [offDiag_card,sq]; omega)

theorem high_cost_exception (act : Action op f) (hp : Proper U)
    (unit : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1) {k : ℝ} (hk : 0 < k)
    (big : ∀ g ∈ G, k+1 ≤ ((sites U f g).card : ℝ))
    (sub : S ⊆ cycles U U) (ne : ∀ p ∈ S, p.1.1 ≠ p.1.2)
    (inc : ∀ p ∈ S, op p ∈ G) (q : Plane K → α) {R : ℝ} (hR : 0 ≤ R)
    (high : ∀ p ∈ S, R * ((sites U f (op p)).card : ℝ)^2 ≤
      cost U q (sites U f (op p))) :
    R * S.card ≤ (1 + (U.image q).card / k) * (U.card : ℝ)^3 := by
  have cover : S.image op ⊆ G := image_subset_iff.mpr inc
  have hs := count_sub act (fun g hg => unit g (cover hg)) sub ne
    (fun _ h => mem_image_of_mem _ h)
  refine (mul_le_mul_of_nonneg_left hs hR).trans ?_
  rw [mul_sum]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg cover
    (fun g _ _ => cost_nonneg U q (sites U f g))).trans
    (budget (actions act unit) (fun x hx => proper_label hp x hx) hk big q))
  refine sum_le_sum fun g hg => ?_
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
  exact high p hp

end Comparisons

#print axioms support_density
#print axioms high_cost_exception

end Erdos657.Geometry.Grid
