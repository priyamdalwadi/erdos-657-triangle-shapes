import IsleReturn

/-! # Returning to the first population using the reversing motion -/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open Erdos657.Geometry.Residues Erdos657.Geometry.Grid
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {G : Finset (Turn K)}

private theorem reverse_weight {D t a b : ℕ} (ht : 2*D < t) (h : t ≤ a*b) :
    2*D*t ≤ 4*D^2*(a*a-a) + (b*b-b) := by
  have hab := ht.trans_le h
  have ha : 0 < a := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hab)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hab)
  refine (Nat.mul_le_mul_left _ h).trans ?_
  by_cases sa : a = 1
  · subst a
    rw [one_mul] at hab
    rw [one_mul,Nat.sub_self,mul_zero,zero_add]
    exact Nat.le_sub_of_add_le (by nlinarith)
  have h₁ : a^2 ≤ 2*(a*a-a) := by
    have h' : a ≤ a*a := Nat.le_mul_of_pos_right _ ha
    nlinarith [Nat.sub_add_cancel h',show 2 ≤ a by omega]
  by_cases sb : b = 1
  · subst b
    have le : D ≤ D^2 := by nlinarith [Nat.zero_le ((D-1)^2)]
    have h₂ : a ≤ a*a-a := Nat.le_sub_of_add_le (by nlinarith [show 2 ≤ a by omega])
    rw [mul_one]
    exact le_trans (Nat.mul_le_mul (show 2*D ≤ 4*D^2 by omega) h₂) (Nat.le_add_right _ _)
  have h₂ : b^2 ≤ 2*(b*b-b) := by
    have h' : b ≤ b*b := Nat.le_mul_of_pos_right _ hb
    nlinarith [Nat.sub_add_cancel h',show 2 ≤ b by omega]
  have z : 4*(D*a)*b ≤ 4*(D*a)^2 + b^2 := by
    zify
    nlinarith [sq_nonneg (2*(D:ℤ)*a-b)]
  linarith only [Nat.mul_le_mul_left (4*D^2) h₁,h₂,z]

theorem rev_comparisons (unit : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1) (P : Finset (Plane K)) :
    (Grid.comparisons P revSpin G).card = ∑ g ∈ G, (sites P mirror g).offDiag.card := by
  have maps : Set.MapsTo revSpin (Grid.comparisons P revSpin G : Set (Quad K)) G :=
    fun _ h => (mem_filter.mp h).2.2
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun g hg => ?_
  have inj : Function.Injective (frame P mirror g) := fun _ _ e => congrArg Prod.fst e
  rw [frame_fiber reverse_action (unit g hg) hg,card_image_of_injective _ inj]

theorem rev_fiber (dis : Disjoint U V) (g : Turn K) :
    ((twinPairs U V).filter fun p => revSpin p = g).card ≤
      (sites U mirror g).card * (sites V mirror g).card := by
  have h (p) (hp : p ∈ (twinPairs U V).filter fun p => revSpin p = g) :
      p.1.1 ∈ sites U mirror g ∧ p.1.2 ∈ sites V mirror g ∧
      p.2 = (target V mirror g p.1.2,target U mirror g p.1.1) := by
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,hz,hw,_⟩ := twinPairs_mem hp
    have hit := revSpin_hits p (fun eq => disjoint_left.mp dis (eq ▸ hx) hy)
    rw [e] at hit
    have a : p.1.1 ∈ sites U mirror g := mem_filter.mpr ⟨hx,p.2.2,hz,hit.1⟩
    have b : p.1.2 ∈ sites V mirror g := mem_filter.mpr ⟨hy,p.2.1,hw,hit.2⟩
    exact ⟨a,b,Prod.ext (target_eq b hit.2).symm (target_eq a hit.1).symm⟩
  rw [← card_product]
  apply card_le_card_of_injOn Prod.fst
  · exact fun p hp => mem_product.mpr ⟨(h p hp).1,(h p hp).2.1⟩
  intro p hp q hq eq
  change p.1 = q.1 at eq
  exact Prod.ext eq ((h p hp).2.2.trans (by rw [eq]; exact (h q hq).2.2.symm))

theorem rev_return {D : ℕ} (hp : Proper P) (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V)
    (many : P.card^3 ≤ D * (double (2*D) (twinPairs U V)).card) :
    P.card^3 ≤ 4*D^2 * (Grid.comparisons U revSpin ((twinPairs U V).image revSpin)).card := by
  let S := twinPairs U V
  let T := double (2*D) S
  let G := S.image revSpin
  have unit (g) (hg : g ∈ G) : ‖(g.1 : ℂ)‖ = 1 := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hg
    obtain ⟨hx,hy,_⟩ := twinPairs_mem hp'
    exact revSpin_unit (twinPairs_sub hu hv hp') (fun eq => disjoint_left.mp dis (eq ▸ hx) hy)
  have local_bound (g) (_ : g ∈ G) :
      2*D*(T.filter fun p => revSpin p = g).card ≤
        4*D^2*(sites U mirror g).offDiag.card + (sites V mirror g).offDiag.card := by
    rcases (T.filter fun p => revSpin p = g).eq_empty_or_nonempty with h|⟨p,hp'⟩
    · rw [h,card_empty,mul_zero]; exact Nat.zero_le _
    obtain ⟨hp',eq⟩ := mem_filter.mp hp'
    have h := (double_spec hp').2.2
    rw [eq] at h
    rw [offDiag_card,offDiag_card]
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sdiff_subset))).trans
      (reverse_weight h (rev_fiber dis g))
  have maps : Set.MapsTo revSpin (T : Set (Quad K)) G :=
    fun _ h => mem_image_of_mem _ (double_spec h).1
  have total := sum_le_sum local_bound
  rw [← mul_sum,← card_eq_sum_card_fiberwise maps,sum_add_distrib,← mul_sum,
    ← rev_comparisons unit,← rev_comparisons unit] at total
  have cap : (Grid.comparisons V revSpin G).card ≤ P.card^3 := by
    have sub : Grid.comparisons V revSpin G ⊆ (cycles P P).filter fun p => p.1 ∈ P ×ˢ P := by
      intro p h
      obtain ⟨h,eq⟩ := mem_filter.mp (mem_filter.mp h).1
      have pair := product_subset_product hv hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨product_subset_product pair pair h,eq⟩,
        pair (mem_product.mp h).1⟩
    exact ((card_le_card sub).trans (cycles_source hp _)).trans_eq (by rw [card_product]; ring)
  change P.card^3 ≤ D*T.card at many
  change P.card^3 ≤ 4*D^2 * (Grid.comparisons U revSpin G).card
  linarith only [many,total,cap]

#print axioms rev_return
end Erdos657.Geometry.Tube
