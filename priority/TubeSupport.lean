import TubeCount
import GridSupport

/-!
# Both orientations have large, well-distributed domains on the same comparisons

The partition can be chosen after seeing the sites, subject to a bound
on the number of cells. Its cells need not have equal masses.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C N J W : ℕ}
  {S : Finset (Quad K)} {X : Plane K → ℂ} {r : ℝ}


open Erdos657.Geometry.Residues Erdos657.Geometry.Grid
variable {op : Quad K → Turn K} {f : Plane K → Plane K} {H : ℕ}

theorem aligned_sub : aligned P X r ⊆ cycles P P := by
  refine (filter_subset _ _).trans (couples_sub ?_)
  intro e he
  exact mem_product.mpr ⟨(mem_offDiag.mp he).1,(mem_offDiag.mp he).2.1⟩

theorem distinct {p : Quad K} (h : p ∈ aligned P X r) : p.1.1 ≠ p.1.2 :=
  (mem_offDiag.mp (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1).2.2

theorem sites_sq (act : Action op f) (g : Turn K) :
    ((aligned P X r).filter fun p => op p = g).card ≤ (sites P f g).card^2 := by
  have e (p : Quad K) (hp : p ∈ (aligned P X r).filter fun p => op p = g) :
      p.1.1 ∈ sites P f g ∧ p.1.2 ∈ sites P f g ∧ frame P f g p.1 = p := by
    obtain ⟨hp,k⟩ := mem_filter.mp hp
    rw [← k]
    exact comparison_sites act (aligned_sub hp) (distinct hp)
  rw [sq,← card_product]
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact mem_product.mpr ⟨(e p hp).1,(e p hp).2.1⟩
  intro p hp q hq h
  exact (e p hp).2.2.symm.trans ((congrArg (frame P f g) h).trans (e q hq).2.2)

variable {α : Type} {q : Plane K → α} {R : ℕ}

def Good (P : Finset (Plane K)) (f : Plane K → Plane K) (q : Plane K → α)
    (R H : ℕ) (g : Turn K) : Prop :=
  H < (sites P f g).card ∧ cost P q (sites P f g) ≤ R * ((sites P f g).card : ℝ)^2

theorem exceptional_cost (act : Action op f) (hp : Proper P) (hk : 0 < H) (cells : (P.image q).card ≤ H)
    (sub : S ⊆ aligned P X r)
    (many : ∀ p ∈ S, H^2 < ((aligned P X r).filter fun u => op u = op p).card) :
    R * (S.filter fun p => ¬ Good P f q R H (op p)).card ≤ 2 * P.card^3 := by
  let G := S.image op
  have unit (g) (hg : g ∈ G) : ‖(g.1 : ℂ)‖ = 1 := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hg
    exact act.unit (aligned_sub (sub hp')) (distinct (sub hp'))
  have big (g) (hg : g ∈ G) : H < (sites P f g).card := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hg
    exact lt_of_not_ge fun le =>
      (many p hp').not_ge ((sites_sq act _).trans (Nat.pow_le_pow_left le _))
  have h' : (0 : ℝ) < H := by exact_mod_cast hk
  let T := S.filter fun p => ¬ Good P f q R H (op p)
  have small : (R:ℝ) * T.card ≤ (1 + (P.image q).card / (H:ℝ)) * (P.card:ℝ)^3 := by
    apply high_cost_exception act hp unit h'
      (fun g hg => by exact_mod_cast (show H+1 ≤ _ from big g hg))
      ((filter_subset _ _).trans (sub.trans aligned_sub))
      (fun p h => distinct (sub (mem_filter.mp h).1))
      (fun p h => mem_image_of_mem op (mem_filter.mp h).1) q (Nat.cast_nonneg _)
    intro p h
    obtain ⟨hp',bad⟩ := mem_filter.mp h
    exact le_of_not_ge fun e => bad ⟨big _ (mem_image_of_mem op hp'),e⟩
  have aux : ((P.image q).card:ℝ) / (H:ℝ) ≤ 1 :=
    (div_le_one h').mpr (by exact_mod_cast cells)
  have v : (R:ℝ) * T.card ≤ 2 * (P.card:ℝ)^3 :=
    small.trans (mul_le_mul_of_nonneg_right (by linarith only [aux]) (by positivity))
  exact_mod_cast v

def regular (P : Finset (Plane K)) (X : Plane K → ℂ) (r : ℝ) (q : Plane K → α)
    (C H : ℕ) :=
  (double (H^2) (aligned P X r)).filter fun p =>
    Good P id q (128*C) H (spin p) ∧ Good P mirror q (128*C) H (revSpin p)

theorem regular_size (hp : Proper P) (hk : 0 < H) (cells : (P.image q).card ≤ H)
    (h : P.card^3 ≤ 16*C*(double (H^2) (aligned P X r)).card) :
    P.card^3 ≤ 32*C*(regular P X r q C H).card := by
  let S := double (H^2) (aligned P X r)
  have sub : S ⊆ aligned P X r := sdiff_subset
  let A := S.filter fun p => ¬ Good P id q (128*C) H (spin p)
  let B := S.filter fun p => ¬ Good P mirror q (128*C) H (revSpin p)
  have a : 128*C*A.card ≤ 2*P.card^3 :=
    exceptional_cost direct_action hp hk cells sub (fun p hp => (double_spec hp).2.1)
  have b : 128*C*B.card ≤ 2*P.card^3 :=
    exceptional_cost reverse_action hp hk cells sub (fun p hp => (double_spec hp).2.2)
  let T := regular P X r q C H
  have incl : S ⊆ T ∪ (A ∪ B) := by
    intro p hp
    by_cases x : Good P id q (128*C) H (spin p)
    · by_cases y : Good P mirror q (128*C) H (revSpin p)
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,x,y⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,y⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,x⟩))
  have e := ((card_le_card incl).trans (card_union_le _ _)).trans
    (Nat.add_le_add le_rfl (card_union_le A B))
  change P.card^3 ≤ 16*C*S.card at h
  change P.card^3 ≤ 32*C*T.card
  linarith only [Nat.mul_le_mul_left (128*C) e,a,b,h]

#print axioms regular_size
end Erdos657.Geometry.Tube
