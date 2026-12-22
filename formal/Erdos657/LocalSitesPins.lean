import Erdos657.LocalSitesReduction

/-!
# From pinned scales to scales on ordered pairs

A row with d edges contains at least d²/2 comparisons for which the second
edge is no longer than the first. Cauchy–Schwarz then selects one center
which accounts for many first edges. At that center we need just the
triangle inequality, allowing a one-bin error, and a bounded list of
frequent radii.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites

open Finset

section Counting
variable {α : Type*} [DecidableEq α]
variable {P : Finset α} {H J : ℕ}

/-- For a center no farther from x than y is, one of the two pinned
measurements differs from the edge measurement by at most one. -/
def PinComparison (F : α → α → ℤ) : Prop :=
  ∀ x y k, x ≠ y → F x k ≤ F x y →
    |F x y - F x k| ≤ 1 ∨ |F x y - F y k| ≤ 1

omit [DecidableEq α] in
private theorem row_count (R : Finset α) (hR : R ⊆ P) (f : α → ℤ) :
    R.card ^ 2 ≤ 2 * ∑ y ∈ R, ∑ k ∈ P, if f k ≤ f y then 1 else 0 := by
  let c (y k : α) := if f k ≤ f y then (1:ℕ) else 0
  calc
    _ = ∑ _y ∈ R, ∑ _k ∈ R, (1:ℕ) := by simp [sq]
    _ ≤ ∑ y ∈ R, ∑ k ∈ R, (c y k + c k y) := by
      refine sum_le_sum fun y _ => sum_le_sum fun k _ => ?_
      unfold c
      split_ifs <;> omega
    _ = 2 * ∑ y ∈ R, ∑ k ∈ R, c y k := by
      simp_rw [sum_add_distrib]
      rw [two_mul]
      exact congrArg (_ + ·) sum_comm
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum fun _ _ =>
      sum_le_sum_of_subset_of_nonneg hR fun _ _ _ => Nat.zero_le _)

private theorem wedge_count (S : Finset (α × α)) (hS : S ⊆ P.offDiag) (F : α → α → ℤ) :
    S.card ^ 2 ≤ P.card * (2 * ∑ k ∈ P, (S.filter fun e => F e.1 k ≤ F e.1 e.2).card) := by
  let row (x : α) := P.filter fun y => (x,y) ∈ S
  have eq : ((P ×ˢ P).filter fun e => e ∈ S) = S := by
    ext e
    simp only [mem_filter, mem_product]
    exact ⟨And.right, fun h =>
      ⟨⟨(mem_offDiag.mp (hS h)).1, (mem_offDiag.mp (hS h)).2.1⟩,h⟩⟩
  have rows (g : α × α → ℕ) : (∑ x ∈ P, ∑ y ∈ row x, g (x,y)) = ∑ e ∈ S, g e := by
    conv_rhs => rw [← eq, sum_filter, sum_product]
    simp only [row, sum_filter]
  have hcard := rows (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at hcard
  have cs := sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℕ)) (fun x => (row x).card)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hcard] at cs
  refine cs.trans (Nat.mul_le_mul_left _ ?_)
  calc
    _ ≤ ∑ x ∈ P, 2 * ∑ y ∈ row x, ∑ k ∈ P, if F x k ≤ F x y then 1 else 0 :=
      sum_le_sum fun x _ => row_count (row x) (filter_subset _ _) (F x)
    _ = _ := by
      rw [← mul_sum, rows (fun e => ∑ k ∈ P, if F e.1 k ≤ F e.1 e.2 then 1 else 0), sum_comm]
      simp only [sum_boole,Nat.cast_id]

private theorem select_center (S : Finset (α × α)) (hS : S ⊆ P.offDiag)
    (h : P.offDiag.card < S.card * H) (F : α → α → ℤ) (hn : 2 ≤ P.card) :
    ∃ k ∈ P, P.offDiag.card < (S.filter fun e => F e.1 k ≤ F e.1 e.2).card * (4*H^2) := by
  let W (k : α) := (S.filter fun e => F e.1 k ≤ F e.1 e.2).card
  obtain ⟨k,hk,hmax⟩ := exists_max_image P W (card_pos.mp (by omega))
  have hW : (∑ z ∈ P, W z) ≤ P.card * W k := by
    simpa only [sum_const, smul_eq_mul] using sum_le_sum hmax
  have hT : P.card^2 ≤ 2 * P.offDiag.card := by
    rw [offDiag_card, sq]
    nlinarith [Nat.sub_add_cancel (show P.card ≤ P.card * P.card by nlinarith)]
  refine ⟨k,hk, Nat.lt_of_mul_lt_mul_left (a := P.offDiag.card) ?_⟩
  calc
    P.offDiag.card * P.offDiag.card < (S.card * H)^2 := by rw [← sq]; exact Nat.pow_lt_pow_left h (by decide)
    _ ≤ P.card * (2 * (P.card * W k)) * H^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ ((wedge_count S hS F).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW)))
    _ = P.card^2 * (2 * W k * H^2) := by ring
    _ ≤ 2 * P.offDiag.card * (2 * W k * H^2) := Nat.mul_le_mul_right _ hT
    _ = P.offDiag.card * (W k * (4 * H^2)) := by ring

omit [DecidableEq α] in
private theorem heavy_alphabet {β : Type*} (D : Finset ℤ) (S : Finset β)
    (f : β → ℤ) (N Q : ℕ) (h : N < (S.filter fun x => f x ∈ D).card * Q) :
    ∃ d : ℤ, N ≤ (S.filter fun x => f x = d).card * (D.card * Q) := by
  have hd : D.Nonempty := by
    by_contra! he
    simp [he] at h
  obtain ⟨d,_,hmax⟩ := exists_max_image D (fun d => (S.filter fun x => f x = d).card) hd
  refine ⟨d,h.le.trans ?_⟩
  rw [← sum_card_fiberwise_eq_card_filter, ← mul_assoc, mul_comm _ D.card]
  exact Nat.mul_le_mul_right _ (by simpa only [sum_const, smul_eq_mul] using sum_le_sum hmax)

/-- Every large collection of ordered pairs has a frequent measured value
if every center has this property on large subsets of sites. -/
theorem from_pins (F : α → α → ℤ) (hF : PinComparison F) (hn : 2 ≤ P.card)
    (hp : ∀ k ∈ P, Clumped P (fun x => F x k) (32*H^2) J) :
    Clumped P.offDiag (fun e => F e.1 e.2) H (3*J*(8*H^2)) := by
  intro S hS h
  obtain ⟨k,hk,hW⟩ := select_center S hS h F hn
  obtain ⟨L,hL,ht⟩ := (hp k hk).frequent
  let bad := P.filter fun x => F x k ∉ L
  let D := L.biUnion fun d => ({d-1,d,d+1} : Finset ℤ)
  let good := S.filter fun e => F e.1 e.2 ∈ D
  let W := S.filter fun e => F e.1 k ≤ F e.1 e.2
  have hD : D.card ≤ 3*J := by
    calc
      _ ≤ ∑ d ∈ L, ({d-1,d,d+1} : Finset ℤ).card := card_biUnion_le
      _ ≤ ∑ _d ∈ L, 3 := by
        refine sum_le_sum fun d _ => ?_
        exact (card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
      _ ≤ _ := by rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ hL
  have near {x y d : α} (hx : F d k ∈ L) (he : |F x y - F d k| ≤ 1) : F x y ∈ D := by
    refine mem_biUnion.mpr ⟨F d k,hx,?_⟩
    simp only [mem_insert, mem_singleton]
    rw [abs_le] at he
    omega
  have cov : W ⊆ good ∪ ((bad ×ˢ P) ∪ (P ×ˢ bad)) := by
    rintro ⟨x,y⟩ he
    obtain ⟨hs,hle⟩ := mem_filter.mp he
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (hS hs)
    by_cases hx₀ : F x k ∈ L
    · by_cases hy₀ : F y k ∈ L
      · refine mem_union_left _ (mem_filter.mpr ⟨hs,?_⟩)
        exact (hF x y k hne hle).elim (near hx₀) (near hy₀)
      · exact mem_union_right _ (mem_union_right _
          (mem_product.mpr ⟨hx,mem_filter.mpr ⟨hy,hy₀⟩⟩))
    · exact mem_union_right _ (mem_union_left _
        (mem_product.mpr ⟨mem_filter.mpr ⟨hx,hx₀⟩,hy⟩))
  have total : W.card ≤ good.card + (bad.card * P.card + P.card * bad.card) := by
    refine (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    simpa only [card_product] using card_union_le (bad ×ˢ P) (P ×ˢ bad)
  have err : (bad.card * P.card + P.card * bad.card) * (8*H^2) ≤ P.offDiag.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    calc
      _ = (bad.card * (32*H^2)) * P.card := by ring
      _ ≤ P.card * P.card := Nat.mul_le_mul_right _ ht
      _ ≤ _ := by
        rw [offDiag_card]
        nlinarith [Nat.sub_add_cancel (show P.card ≤ P.card * P.card by nlinarith)]
  have hgood : P.offDiag.card < good.card * (8*H^2) := by
    have bound := Nat.mul_le_mul_right (8*H^2) total
    rw [add_mul] at bound
    have big : 2 * P.offDiag.card < W.card * (8*H^2) := by
      convert Nat.mul_lt_mul_of_pos_left hW (show 0 < 2 by decide) using 1
      unfold W
      ring
    omega
  obtain ⟨d,hd⟩ := heavy_alphabet D S (fun e => F e.1 e.2) P.offDiag.card (8*H^2) hgood
  exact ⟨d,hd.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD))⟩

end Counting
end Erdos657.Lower.LocalSites
