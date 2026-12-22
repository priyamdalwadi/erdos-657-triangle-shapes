import AdaptiveCosts
import AdaptivePatch

/-!
# A direct motion shares many labels with a reversing motion

For every comparison the two motions use the same representative list.
Charge comparisons missed by the list to their reversing motions. Charge
the other comparisons to direct motions and use the small list size.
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

def shared (A : Finset (Plane K)) (q : Plane K → Plane K) (g h : Turn K) :=
  (sites A id g).filter fun x =>
    ∃ y ∈ sites A mirror h, q y = q x ∧ q (target A mirror h y) = q (target A id g x)

set_option maxHeartbeats 800000 in
theorem overlap_motion (hp : Proper A) (ne : A.Nonempty)
    (sub : S ⊆ aligned A X u)
    (many : A.card^3 ≤ C*S.card) (hk : 4*C < k)
    (ok : ∀ p ∈ S, R p.1.1 ≤ R p.2.2)
    (U V : Turn K → Finset (Turn K))
    (eq : ∀ p ∈ S, U (spin p) = V (revSpin p))
    (incl : ∀ g ∈ S.image spin, U g ⊆ S.image revSpin)
    (cap : ∀ g ∈ S.image spin, (U g).card ≤ B)
    (cover : ∀ h ∈ S.image revSpin,
      k*((sites A mirror h).filter fun x =>
        eligible R (target A mirror) h x ∧
        ¬ linked (sites A mirror) q (target A mirror) (V h) h x).card ≤
        (sites A mirror h).card) :
    ∃ g ∈ S.image spin, ∃ h ∈ S.image revSpin,
      (sites A id g).card ≤ (k*(B+1))*(shared A q g h).card := by
  let bad (h : Turn K) := (sites A mirror h).filter fun x =>
    eligible R (target A mirror) h x ∧
    ¬ linked (sites A mirror) q (target A mirror) (V h) h x
  let T := S.filter fun p => p.1.1 ∈ bad (revSpin p)
  have low : k*T.card ≤ 2*A.card^3 :=
    first_sites reverse_action hp sub (filter_subset _ _) bad
      (fun _ h => (mem_filter.mp h).2) cover
  let D (g : Turn K) := (U g).biUnion (shared A q g)
  have used : ∀ p ∈ S \ T, p.1.1 ∈ D (spin p) := by
    intro p h
    obtain ⟨hs,ht⟩ := mem_sdiff.mp h
    have hc := aligned_sub (sub hs)
    have n := distinct (sub hs)
    have d := (comparison_sites direct_action hc n).1
    have a := (comparison_sites reverse_action hc n).1
    have m := target_eq a (revSpin_hits p n).1
    have j := target_eq d (spin_hits p n).1
    have yes : linked (sites A mirror) q (target A mirror) (V (revSpin p)) (revSpin p) p.1.1 := by
      by_contra no
      exact ht (mem_filter.mpr ⟨hs,mem_filter.mpr ⟨a,by unfold eligible; rw [m]; exact ok p hs,no⟩⟩)
    obtain ⟨i,hi,y,hy,s,t⟩ := yes
    rw [m,← j] at t
    exact mem_biUnion.mpr ⟨i,(eq p hs).symm ▸ hi,mem_filter.mpr ⟨d,y,hy,s,t⟩⟩
  by_contra! no
  have little (g) (hg : g ∈ S.image spin) : k*(D g).card ≤ (sites A id g).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < B+1 by omega)
    calc
      _ = k*(B+1)*(D g).card := by ring
      _ ≤ k*(B+1)*∑ h ∈ U g, (shared A q g h).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _h ∈ U g, (sites A id g).card := by
        rw [mul_sum]
        exact sum_le_sum fun h hh => (no g hg h (incl g hg hh)).le
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((cap g hg).trans (Nat.le_succ _))
  have high := first_sites direct_action hp sub sdiff_subset D used little
  have split : k*S.card ≤ 4*A.card^3 := by
    have e := card_sdiff_add_card_eq_card (show T ⊆ S from filter_subset _ _)
    rw [← e,mul_add]
    exact (Nat.add_le_add high low).trans_eq (by ring)
  have hpos : 0 < A.card^3 := pow_pos (card_pos.mpr ne) _
  exact (Nat.mul_lt_mul_of_pos_right hk hpos).not_ge (by
    calc
      k*A.card^3 ≤ k*(C*S.card) := Nat.mul_le_mul_left _ many
      _ = C*(k*S.card) := by ring
      _ ≤ C*(4*A.card^3) := Nat.mul_le_mul_left _ split
      _ = _ := by ring)

#print axioms overlap_motion
end Erdos657.Geometry.Grid
