import GridSeparated

/-!
# Counting comparisons on small subsets of motion domains

The full domains have total quadratic mass at most twice the cube
of the population. Restricting the first site therefore controls the
number of comparisons lost when we replace motions by representatives.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}


variable {S T : Finset (Quad K)} {op : Quad K → Turn K} {f : Plane K → Plane K}
  {q : Plane K → Plane K} {B W H : ℕ} {δ u τ : ℝ}

theorem aligned_energy (act : Action op f) (hp : Proper A)
    (sub : S ⊆ aligned A X u) :
    ∑ g ∈ S.image op, (sites A f g).card^2 ≤ 2*A.card^3 := by
  have unit (g) (hg : g ∈ S.image op) : ‖(g.1 : ℂ)‖ = 1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact act.unit (aligned_sub (sub hp)) (distinct (sub hp))
  have big (g) (hg : g ∈ S.image op) : 1 + 1 ≤ ((sites A f g).card : ℝ) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    have ne := distinct (sub hp)
    obtain ⟨a,b,_⟩ := comparison_sites act (aligned_sub (sub hp)) ne
    have h := card_le_card (show {p.1.1,p.1.2} ⊆ sites A f (op p) from
      insert_subset a (singleton_subset_iff.mpr b))
    rw [card_pair ne] at h
    norm_num
    exact_mod_cast h
  let one (_ : Plane K) : Plane K := 0
  have v := budget (actions act unit) (fun x hx => proper_label hp x hx)
    (show (0:ℝ) < 1 by norm_num) big one
  letI : DecidableEq (Plane K) := fun _ _ => Classical.propDecidable _
  have b : (A.image one).card ≤ 1 :=
    (card_le_card (show A.image one ⊆ {0} from by
      intro _ h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact mem_singleton.mpr rfl)).trans_eq
      (card_singleton _)
  have w : ∑ g ∈ S.image op, ((sites A f g).card : ℝ)^2 ≤ 2*(A.card:ℝ)^3 := by
    refine (sum_le_sum fun g _ => cost_lower (sites_sub A f g) one).trans (v.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : ((A.image one).card : ℝ) ≤ 1 := by exact_mod_cast b
    rw [div_one]
    exact (add_le_add_right this (1:ℝ)).trans_eq (show (1:ℝ)+1 = 2 by norm_num)
  exact_mod_cast w

theorem first_sites (act : Action op f) (hp : Proper A)
    (sub : S ⊆ aligned A X u) (ts : T ⊆ S)
    (D : Turn K → Finset (Plane K)) (mem : ∀ p ∈ T, p.1.1 ∈ D (op p))
    (small : ∀ g ∈ S.image op, k*(D g).card ≤ (sites A f g).card) :
    k*T.card ≤ 2*A.card^3 := by
  have maps : Set.MapsTo op (T : Set (Quad K)) (S.image op) :=
    fun _ h => mem_image_of_mem op (ts h)
  rw [card_eq_sum_card_fiberwise maps,mul_sum]
  refine le_trans (sum_le_sum ?_) (aligned_energy act hp sub)
  intro g hg
  have e (p : Quad K) (hp : p ∈ T.filter fun p => op p = g) :
      p.1.1 ∈ D g ∧ p.1.2 ∈ sites A f g ∧ frame A f g p.1 = p := by
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    rw [← eq]
    have h := sub (ts hp)
    exact ⟨mem p hp,(comparison_sites act (aligned_sub h) (distinct h)).2⟩
  have inj : (T.filter fun p => op p = g).card ≤ (D g ×ˢ sites A f g).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact mem_product.mpr ⟨(e p hp).1,(e p hp).2.1⟩
    intro p hp v hv eq
    exact (e p hp).2.2.symm.trans ((congrArg (frame A f g) eq).trans (e v hv).2.2)
  rw [card_product] at inj
  refine (Nat.mul_le_mul_left k inj).trans ?_
  rw [← mul_assoc,sq]
  exact Nat.mul_le_mul_right _ (small g hg)

#print axioms first_sites
end Erdos657.Geometry.Grid
