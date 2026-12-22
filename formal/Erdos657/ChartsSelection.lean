import Erdos657.Derivative

/-!
# Variable-threshold selection for normalized images

We minimize a truncated count of ordered fibers with a penalty for omissions.
Here the row sets omit at most twice the deletion budget, measured against
the original number of labels. The selected sets depend only on the pattern.
-/

namespace Erdos657.Charts
open Derivative Finset
open scoped Classical

section Selection

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def cost (d : ι → ι → Λ) (S : Finset Λ) (m : ℕ) (U : Finset ι) :=
  ∑ r ∈ S, min m (fiber U d r).card

omit [Fintype ι] in
private theorem cost_loss (d : ι → ι → Λ) (S : Finset Λ) (m : ℕ) (U : Finset ι)
    (i : ι) (hi : i ∈ U) (hinj : Function.Injective (d i)) (hs : ∀ j, d i j ∈ S) :
    cost d S m (U.erase i) + (U.filter fun j => (fiber U d (d i j)).card < m).card ≤
      cost d S m U := by
  let B := U.filter fun j => (fiber U d (d i j)).card < m
  let T := B.image (d i)
  have ht : T ⊆ S := image_subset_iff.mpr (fun j _ => hs j)
  have hc : (∑ r ∈ S, if r ∈ T then 1 else 0 : ℕ) = B.card := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr ht,card_image_of_injective _ hinj,
      Nat.cast_id]
  have sub (r : Λ) : fiber (U.erase i) d r ⊆ fiber U d r :=
    filter_subset_filter _ (product_subset_product (erase_subset _ _) (erase_subset _ _))
  change cost d S m (U.erase i) + B.card ≤ _
  rw [← hc,cost,cost,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  split
  next hr =>
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    obtain ⟨hj',hsmall⟩ := mem_filter.mp hj
    have hstrict : fiber (U.erase i) d (d i j) ⊂ fiber U d (d i j) := by
      refine ⟨sub _,fun h => ?_⟩
      have he : (i,j) ∈ fiber U d (d i j) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj'⟩,rfl⟩
      exact notMem_erase i U (mem_product.mp (mem_filter.mp (h he)).1).1
    have := card_lt_card hstrict
    omega
  next => simpa using min_le_min_left m (card_le_card (sub r))

/-- On every retained row, all but at most twice the omission allowance
have at least `m` representatives entirely within the retained set. -/
theorem select_rows (d : ι → ι → Λ) (S : Finset Λ) (m k : ℕ)
    (hn : 0 < Fintype.card ι) (hcost : k * k * S.card * m ≤ Fintype.card ι ^ 2)
    (hinj : ∀ i, Function.Injective (d i)) (hs : ∀ i j, d i j ∈ S) :
    ∃ U : Finset ι, k * Uᶜ.card ≤ Fintype.card ι ∧
    ∀ i ∈ U, ∃ J ⊆ U, k * Jᶜ.card ≤ 2 * Fintype.card ι ∧
      ∀ j ∈ J, m ≤ (fiber U d (d i j)).card := by
  let n := Fintype.card ι
  let score := fun U : Finset ι => n * (n - U.card) + k * cost d S m U
  obtain ⟨U,_,hmin⟩ := exists_min_image (univ : Finset (Finset ι)) score univ_nonempty
  have hu := hmin univ (mem_univ _)
  simp only [score,card_univ,show Fintype.card ι = n from rfl,Nat.sub_self,mul_zero,zero_add] at hu
  have hpot : cost d S m univ ≤ S.card * m := by
    calc
      _ ≤ ∑ _r ∈ S, m := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by simp
  have hdel : k * Uᶜ.card ≤ n := by
    rw [card_compl]
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ = k * (n * (n - U.card)) := by unfold n; ring
      _ ≤ k * (k * cost d S m univ) :=
        Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans hu)
      _ ≤ k * (k * (S.card * m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpot)
      _ = k * k * S.card * m := by ring
      _ ≤ _ := by simpa only [sq] using hcost
  refine ⟨U,hdel,?_⟩
  intro i hi
  let bad := fun j => (fiber U d (d i j)).card < m
  have hstep := hmin (U.erase i) (mem_univ _)
  have hsize : n - (U.erase i).card = n - U.card + 1 := by
    have h := card_erase_add_one hi
    have : U.card ≤ n := card_le_univ U
    omega
  simp only [score,hsize,Nat.mul_add,Nat.mul_one] at hstep
  have loss := Nat.mul_le_mul_left k (cost_loss d S m U i hi (hinj i) (hs i))
  rw [Nat.mul_add] at loss
  have hbad : k * (U.filter bad).card ≤ n := by
    change k * cost d S m (U.erase i) + k * (U.filter bad).card ≤ _ at loss
    omega
  let J := U.filter fun j => ¬bad j
  have hsum : Jᶜ.card = Uᶜ.card + (U.filter bad).card := by
    have h₁ : (U.filter bad).card + J.card = U.card := card_filter_add_card_filter_not bad
    have h₂ := card_le_univ U
    rw [card_compl,card_compl]
    omega
  refine ⟨J,filter_subset _ _,?_,fun j hj => le_of_not_gt (mem_filter.mp hj).2⟩
  rw [hsum,mul_add]
  change _ ≤ 2 * n
  omega

end Selection

section Pattern

variable {P G : Finset Core.Point} {o e : G}

def penalty (C d : ℕ) := 1024 * (C + 1) * d

def budget (C d : ℕ) := penalty C d * penalty C d * (2 * C + 1)

theorem budget_pos (C : ℕ) {d : ℕ} (hd : 0 < d) : 0 < budget C d := by
  unfold budget penalty
  positivity

theorem budget_mono (C : ℕ) {d D : ℕ} (hd : d ≤ D) : budget C d ≤ budget C D := by
  unfold budget penalty
  gcongr

theorem pattern_rows {C d : ℕ} (hn : 0 < G.card) (hp : Reduction.Proper P)
    (hD : (Shapes.distances P).card ≤ C * P.card) (hG : G ⊆ P)
    (hlarge : 7 * P.card ≤ 8 * G.card) (he : e ≠ o) :
    let Q := Core.array o e
    ∃ U : Finset G, penalty C d * Uᶜ.card ≤ G.card ∧
    ∀ i ∈ U, ∃ J ⊆ U, penalty C d * Jᶜ.card ≤ 2 * G.card ∧
      ∀ j ∈ J, G.card / budget C d ≤ (fiber U (label Q) (label Q i j)).card := by
  intro Q
  let S := (univ ×ˢ univ).image (fun p : G × G => label Q p.1 p.2)
  let F := fun p : G × G => Core.d p.1 p.2
  have hmap : (univ ×ˢ univ).image F ⊆ insert 0 (Shapes.distances P) := by
    intro x hx
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    by_cases h : Core.d i j = 0
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_erase.mpr
      ⟨h,mem_image.mpr ⟨(i.val,j.val),mem_product.mpr ⟨hG i.2,hG j.2⟩,rfl⟩⟩))
  have hs : S.card ≤ (2*C+1) * G.card := by
    have h₁ : S.card ≤ ((univ ×ˢ univ).image F).card := by
      let g := fun x : Core.SplitField Q => ((Core.SplitField Q).val x).re * Core.d e o
      have hg (p : G × G) : g (label Q p.1 p.2) = F p := by
        unfold g label
        rw [Core.split_dist, Complex.ofReal_re]
        exact Core.scale he _ _
      apply card_le_card_of_injOn g
      · intro x hx
        obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨p,hp',(hg p).symm⟩
      intro x hx y hy h
      obtain ⟨p,_,rfl⟩ := mem_image.mp hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hy
      exact (Core.split_eq he p.1 p.2 q.1 q.2).mpr ((hg p).symm.trans (h.trans (hg q)))
    have h₂ := (h₁.trans (card_le_card hmap)).trans (card_insert_le _ _)
    have h₃ := Nat.mul_le_mul_left C (by omega : P.card ≤ 2 * G.card)
    rw [add_mul,one_mul,mul_assoc]
    rw [mul_left_comm] at h₃
    omega
  have cost : penalty C d * penalty C d * S.card * (G.card / budget C d) ≤
      Fintype.card G ^ 2 := by
    rw [Fintype.card_coe]
    calc
      _ ≤ penalty C d * penalty C d * ((2*C+1)*G.card) * (G.card / budget C d) := by gcongr
      _ = G.card * (budget C d * (G.card / budget C d)) := by unfold budget; ring
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  simp only [← Fintype.card_coe G] at hn
  have h := select_rows (label Q) S (G.card / budget C d) (penalty C d) hn cost
    (fun i x y heq => Subtype.ext (Core.pin_inj hp (hG i.2) (hG x.2) (hG y.2)
      ((Core.split_eq he i x i y).mp heq)))
    (fun i j => mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩)
  simpa only [Fintype.card_coe] using h

end Pattern
end Erdos657.Charts
