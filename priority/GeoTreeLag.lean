import GeoTreeCuts

/-!
# Matches whose source scale runs out first

A match is exceptional if all matches into its target parent come from
a single terminal source cell. Only the number of target parents times
the largest terminal source cell enters the estimate.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι α γ Λ : Type} {P D : Finset ι} {G : Finset γ} {S : γ → Finset ι}
  {a : γ → ι → ι} {d : ι → ι → Λ} {ε k : ℝ} {q : ι → α} {r : ι → ℝ}

theorem thin_subset (sub : D ⊆ P) {B : Finset ι} (sb : B ⊆ D)
    (he : 0 ≤ ε) (small : ((P.filter fun z => r z ∈ B.image r).card:ℝ) ≤ ε * P.card) :
    (B.card:ℝ)^2 ≤ ε * cost P r D := by
  rcases P.eq_empty_or_nonempty with e|hp
  · have em : B = ∅ := Subset.antisymm (by rw [← e]; exact Subset.trans sb sub) (empty_subset _)
    rw [em,card_empty,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg he (cost_nonneg _ _ _)
  let f (z : ι) := if r z ∈ B.image r then (1:ℝ) else 0
  have p : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hp)
  have l : (B.card:ℝ) ≤ ∑ z ∈ D, f z := by
    have eq : ∑ z ∈ B, f z = B.card := by
      rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun x hx => by
        simp [f]; exact ⟨x,hx,rfl⟩),sum_const,nsmul_eq_mul,mul_one]
    rw [← eq]
    exact sum_le_sum_of_subset_of_nonneg sb (fun _ _ _ => by unfold f; split <;> norm_num)
  have s : ∑ z ∈ P, (f z)^2 ≤ ε * P.card := by
    have sqf (z : ι) : (f z)^2 = f z := by unfold f; split <;> norm_num
    simp only [sqf,f,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact small
  have cs := sum_mul_sq_le_sq_mul_sq P f (row P r D)
  rw [row_test sub f (fun x _ y _ e => by simp only [f,e]),row_energy sub] at cs
  apply le_of_mul_le_mul_left _ (pow_pos p 2)
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg p.le (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left l p.le) 2).trans (cs.trans
      ((mul_le_mul_of_nonneg_right s (mul_nonneg p.le (cost_nonneg _ _ _))).trans_eq (by ring)))

def lag (D : Finset ι) (b : ι → ι) (q : ι → α) (r : ι → ℝ) :=
  D.filter fun x => ∀ z ∈ D, q (b z) = q (b x) → r z = r x

theorem lag_small (sub : D ⊆ P) {b : ι → ι} (tgt : ∀ x ∈ D, b x ∈ P)
    (small : ∀ z ∈ P, (P.image q).card * ((cell P r (r z)).card:ℝ) ≤ ε * P.card) :
    ((P.filter fun z => r z ∈ (lag D b q r).image r).card:ℝ) ≤ ε * P.card := by
  let B := lag D b q r
  have s : B ⊆ D := filter_subset _ _
  rcases B.eq_empty_or_nonempty with e|h
  · change ((P.filter fun z => r z ∈ B.image r).card:ℝ) ≤ ε * P.card
    simp only [e,image_empty,notMem_empty,filter_false,card_empty,Nat.cast_zero]
    rcases P.eq_empty_or_nonempty with e|⟨x,hx⟩
    · simp [e]
    exact le_trans (by positivity) (small x hx)
  obtain ⟨x,hx,top⟩ := exists_max_image B (fun z => (cell P r (r z)).card) h
  let t (a : α) := if w : ∃ y ∈ B, q (b y) = a then r w.choose else r x
  have map : B.image r ⊆ (P.image q).image t := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    have w : ∃ z ∈ B, q (b z) = q (b y) := ⟨y,hy,rfl⟩
    refine mem_image.mpr ⟨q (b y),mem_image_of_mem _ (tgt _ (s hy)),?_⟩
    rw [show t (q (b y)) = r w.choose by simp only [t,dite_eq_left w]]
    exact (mem_filter.mp hy).2 _ (s w.choose_spec.1) w.choose_spec.2
  have cover : (P.filter fun z => r z ∈ B.image r) ⊆ (B.image r).biUnion (cell P r) := by
    intro z hz
    exact mem_biUnion.mpr ⟨r z,(mem_filter.mp hz).2,mem_cell.mpr ⟨(mem_filter.mp hz).1,rfl⟩⟩
  have le := (card_le_card cover).trans card_biUnion_le
  have ub : ∑ a ∈ B.image r, (cell P r a).card ≤ (P.image q).card * (cell P r (r x)).card := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ ((card_le_card map).trans card_image_le))
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact top z hz
  refine le_trans ?_ (small x (sub (s hx)))
  exact_mod_cast le.trans ub

theorem lag_sq (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((S g).card : ℝ))
    (endpts : ((P.image r).card:ℝ) ≤ k) (he : 0 ≤ ε)
    (small : ∀ z ∈ P, (P.image q).card * ((cell P r (r z)).card:ℝ) ≤ ε * P.card) :
    ∑ g ∈ G, ((lag (S g) (a g) q r).card:ℝ)^2 ≤ 2 * ε * (P.card:ℝ)^3 := by
  have l (g : γ) (hg : g ∈ G) := thin_subset (m.source g hg)
    (show lag (S g) (a g) q r ⊆ S g from filter_subset _ _) he
    (lag_small (m.source g hg) (m.target g hg) small)
  refine (sum_le_sum l).trans ?_
  rw [← mul_sum,mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he
  have bd := budget m pin hk big r
  have le : ((P.image r).card:ℝ) / k ≤ 1 := div_le_one_of_le₀ endpts hk.le
  convert bd.trans (mul_le_mul_of_nonneg_right (by linarith only [le] :
    1 + ((P.image r).card:ℝ) / k ≤ 2) (by positivity)) using 3


#print axioms lag_sq
end Erdos657.Geometry.Tree
