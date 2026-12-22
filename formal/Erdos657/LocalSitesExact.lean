import Erdos657.LocalSitesFamily

/-!
# Exact synchronization of large classes

Every pin supplies a list of distinct labels. Each large class has an event
on labels that accepts every internal pair but very few partners at an
external pin. Integer prediction puts these classes near a bounded family
of templates. Distinct membership patterns within a template then have
nearly disjoint lists of labels to that template. Counting intersections
bounds the number of patterns, and hence the number of exact classes.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset
open scoped Classical

section Packing
variable {α β : Type*}

private theorem intersection_count (I : Finset α) (D : Finset β) (L : α → Finset β)
    (s m : ℕ) (hL : ∀ i ∈ I, L i ⊆ D) (hs : ∀ i ∈ I, (L i).card = s)
    (hm : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (L i ∩ L j).card ≤ m) :
    (I.card * s)^2 ≤ D.card * (I.card * s + I.card^2 * m) := by
  let c (d : β) (i : α) := if d ∈ L i then (1:ℕ) else 0
  have first : (∑ d ∈ D, ∑ i ∈ I, c d i) = I.card * s := by
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    have e : D.filter (fun d => d ∈ L i) = L i := by
      ext d
      exact mem_filter.trans ⟨And.right,fun h => ⟨hL i hi h,h⟩⟩
    simp only [c,sum_boole,Nat.cast_id,e,hs i hi]
  have entry (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      (∑ d ∈ D, c d i * c d j) ≤ (if i = j then s else 0) + m := by
    have e : D.filter (fun d => d ∈ L i ∧ d ∈ L j) = L i ∩ L j := by
      ext d
      rw [mem_filter,mem_inter]
      exact ⟨And.right,fun h => ⟨hL i hi h.1,h⟩⟩
    have mul (d) : c d i * c d j = if d ∈ L i ∧ d ∈ L j then (1:ℕ) else 0 := by
      by_cases ha : d ∈ L i <;> by_cases hb : d ∈ L j <;> simp [c,ha,hb]
    simp only [mul,sum_boole,Nat.cast_id,e]
    by_cases h : i = j
    · subst j
      rw [inter_self,hs i hi,if_pos rfl]
      omega
    rw [if_neg h,zero_add]
    exact hm i hi j hj h
  have cs := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℕ)) (fun d => ∑ i ∈ I, c d i)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, first] at cs
  refine cs.trans (Nat.mul_le_mul_left _ ?_)
  have expand (d) : (∑ i ∈ I, c d i)^2 = ∑ i ∈ I, ∑ j ∈ I, c d i * c d j := by
    rw [sq, sum_mul]
    simp only [mul_sum]
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ I, (s + I.card * m) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      exact (sum_le_sum (entry i hi)).trans (by simp [sum_add_distrib,hi])
    _ = _ := by rw [sum_const,smul_eq_mul]; ring

private theorem packed {i s m n C H : ℕ} (hn : 0 < n) (hs : n ≤ 2*H*s) (hu : s ≤ n)
    (hm : m * (16*C*H^2) ≤ n) (hc : (i*s)^2 ≤ (C*n)*(i*s+i^2*(2*m))) :
    i ≤ 8*C*H^2 := by
  by_cases hi : i = 0
  · simp [hi]
  have pi : 0 < i := Nat.pos_of_ne_zero hi
  apply Nat.le_of_mul_le_mul_right _ (show 0 < i*n^2 by positivity)
  have hsq := Nat.mul_le_mul_left (i^2) (Nat.pow_le_pow_left hs 2)
  have h₁ := Nat.mul_le_mul_left (8*C*H^2*n*i) hu
  have h₂ := Nat.mul_le_mul_left (i^2*n) hm
  have h₃ := Nat.mul_le_mul_left (8*H^2) hc
  linarith only [hsq,h₁,h₂,h₃]

end Packing

variable {α β : Type*} {P : Finset α} {D : Finset β} {l : α → α → β}
variable {A U : Finset α} {C H : ℕ}

def errorFactor (C H : ℕ) := 16*C*H^2

/-- The tests include diagonal pairs, so a zero label can cost one
additional accepted partner at an external pin. -/
def Recognized (P : Finset α) (D : Finset β) (l : α → α → β) (C H : ℕ)
    (A : Finset α) : Prop :=
  A ⊆ P ∧ P.card ≤ H*A.card ∧
  ∃ T ⊆ D, (∀ x ∈ A, ∀ y ∈ A, l x y ∈ T) ∧
    ∀ x ∈ P, x ∉ A → (P.filter fun y => l x y ∈ T).card * errorFactor C H ≤ P.card

private def labels (P : Finset α) (l : α → α → β) (C H : ℕ) (x : α) (d : β) : ℤ :=
  if d ∈ P.image (l x) then (4*H*C:ℕ) else 0

private theorem score {x : α} (hi : Set.InjOn (l x) P) (T : Finset β) :
    (∑ d ∈ T, labels P l C H x d) =
      ((P.filter fun y => l x y ∈ T).card:ℤ) * (4*H*C:ℕ) := by
  have eq : T.filter (fun d => d ∈ P.image (l x)) =
      (P.filter fun y => l x y ∈ T).image (l x) := by
    ext d
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨ht,y,hy,rfl⟩
      exact ⟨y,⟨hy,ht⟩,rfl⟩
    · rintro ⟨y,⟨hy,ht⟩,rfl⟩
      exact ⟨ht,y,hy,rfl⟩
  unfold labels
  rw [← sum_filter, sum_const, nsmul_eq_mul,eq,card_image_of_injOn]
  exact hi.mono (filter_subset _ _)

private theorem factor (hC : 0 < C) (hH : 0 < H) :
    4*H ≤ errorFactor C H := by
  unfold errorFactor
  have a := Nat.mul_le_mul_right (H^2) (show 4 ≤ 16*C by omega)
  nlinarith

private theorem recognized_margin (hC : 0 < C) (hH : 0 < H)
    (hd : D.card ≤ C*P.card) (hi : ∀ x ∈ P, Set.InjOn (l x) P)
    (ha : Recognized P D l C H A) : Margin P D (labels P l C H) A := by
  obtain ⟨hA,hb,T,hT,yes,no⟩ := ha
  refine ⟨T,hT,((2*C*P.card:ℕ):ℤ),?_⟩
  intro x hx
  rw [score (hi x hx) T]
  constructor
  · intro ha
    have sub : A ⊆ P.filter fun y => l x y ∈ T :=
      fun y hy => mem_filter.mpr ⟨hA hy,yes x ha y hy⟩
    have hh := Nat.mul_le_mul_left (4*C) (hb.trans (Nat.mul_le_mul_left H (card_le_card sub)))
    norm_cast
    linarith only [hd,hh,Nat.zero_le (C*P.card)]
  · intro ha
    have hh := Nat.mul_le_mul_right C
      ((Nat.mul_le_mul_left _ (factor hC hH)).trans (no x hx ha))
    norm_cast
    linarith only [hd,hh]

private def cluster (P : Finset α) (D : Finset β) (l : α → α → β) (C H : ℕ)
    (U : Finset α) := P.powerset.filter fun A =>
  Recognized P D l C H A ∧ (mistakes P A U).card * errorFactor C H ≤ P.card

private theorem big_anchor (hC : 0 < C) (hH : 0 < H)
    (ha : A ∈ cluster P D l C H U) :
    P.card ≤ 2*H*(P ∩ U).card := by
  obtain ⟨⟨hA,hsize,_⟩,he⟩ := (mem_filter.mp ha).2
  have cov : A ⊆ (P ∩ U) ∪ mistakes P A U := by
    intro x hx
    by_cases hu : x ∈ U
    · exact mem_union_left _ (mem_inter.mpr ⟨hA hx,hu⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hA hx,fun e => hu (e.mp hx)⟩)
  have h₁ := Nat.mul_le_mul_left H ((card_le_card cov).trans (card_union_le _ _))
  have h₂ := (Nat.mul_le_mul_left _ (factor hC hH)).trans he
  linarith only [h₁,h₂,hsize]

private theorem overlap {x y : α} (hy : y ∈ P) (ha : A ∈ cluster P D l C H U)
    (hx : x ∈ A) (hn : y ∉ A) (hC : 0 < C) (hH : 0 < H) :
    (((P ∩ U).image (l x)) ∩ ((P ∩ U).image (l y))).card ≤
      2*(P.card / errorFactor C H) := by
  obtain ⟨⟨_,_,T,_,yes,no⟩,he⟩ := (mem_filter.mp ha).2
  have cov : ((P ∩ U).image (l x)) ∩ ((P ∩ U).image (l y)) ⊆
      (mistakes P A U).image (l x) ∪ (P.filter fun z => l y z ∈ T).image (l y) := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h₁
    obtain ⟨b,hb,hb'⟩ := mem_image.mp h₂
    obtain ⟨hap,hau⟩ := mem_inter.mp ha
    by_cases h : a ∈ A
    · exact mem_union_right _ (mem_image.mpr ⟨b,
        mem_filter.mpr ⟨(mem_inter.mp hb).1,hb'.symm ▸ yes _ hx _ h⟩,hb'⟩)
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
        ⟨hap,fun e => h (e.mpr hau)⟩))
  have pos : 0 < errorFactor C H := by unfold errorFactor; positivity
  rw [two_mul]
  exact (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans ((Nat.le_div_iff_mul_le pos).mpr he))
    (card_image_le.trans ((Nat.le_div_iff_mul_le pos).mpr (no y hy hn)))))

private theorem cluster_count (hC : 0 < C) (hH : 0 < H) (hp : 0 < P.card)
    (hd : D.card ≤ C*P.card) (hl : ∀ x ∈ P, ∀ y ∈ P, l x y ∈ D)
    (hi : ∀ x ∈ P, Set.InjOn (l x) P) (U : Finset α) :
    (cluster P D l C H U).card ≤ 2^(8*C*H^2) := by
  let F := cluster P D l C H U
  rcases F.eq_empty_or_nonempty with hf|⟨A,hA⟩
  · rw [show cluster P D l C H U = ∅ from hf,card_empty]
    exact Nat.zero_le _
  let pat (x : α) := F.filter fun B => x ∈ B
  let I := P.image pat
  have rep (i : I) : ∃ x ∈ P, pat x = i.val := mem_image.mp i.property
  choose x hx heq using rep
  let S := P ∩ U
  let L (i : I) := S.image (l (x i))
  have hL (i : I) (_ : i ∈ (univ : Finset I)) : L i ⊆ D := by
    intro d hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    exact hl _ (hx i) _ (mem_inter.mp hy).1
  have hS (i : I) (_ : i ∈ (univ : Finset I)) : (L i).card = S.card :=
    card_image_of_injOn ((hi _ (hx i)).mono inter_subset_left)
  have hov (i : I) (_ : i ∈ (univ : Finset I)) (j : I) (_ : j ∈ (univ : Finset I))
      (hne : i ≠ j) : (L i ∩ L j).card ≤ 2*(P.card / errorFactor C H) := by
    by_contra! large
    apply hne
    apply Subtype.ext
    rw [← heq,← heq]
    ext B
    simp only [pat, mem_filter]
    refine and_congr_right fun hb => ⟨?_,?_⟩
    · intro h
      by_contra hn
      exact large.not_ge (overlap (hx j) hb h hn hC hH)
    · intro h
      by_contra hn
      rw [inter_comm] at large
      exact large.not_ge (overlap (hx i) hb h hn hC hH)
  have cs := intersection_count univ D L _ _ hL hS hov
  have size := packed hp (big_anchor hC hH hA) (card_le_card inter_subset_left)
    (Nat.div_mul_le_self P.card (errorFactor C H))
    (cs.trans (Nat.mul_le_mul_right _ hd))
  let code (B : Finset α) := (univ : Finset I).filter fun i => x i ∈ B
  have inj : Set.InjOn code F := by
    intro B hb B' hb' h
    ext y
    by_cases hy : y ∈ P
    · let i : I := ⟨pat y,mem_image_of_mem _ hy⟩
      have e : pat (x i) = pat y := heq i
      have same (W : Finset α) (hw : W ∈ F) : y ∈ W ↔ x i ∈ W := by
        have ee := congrArg (fun t : Finset (Finset α) => W ∈ t) e
        simp only [pat,mem_filter,hw,true_and] at ee
        exact (iff_of_eq ee).symm
      rw [same B hb,same B' hb']
      have he := congrArg (fun t : Finset I => i ∈ t) h
      simpa only [code,mem_filter,mem_univ,true_and] using iff_of_eq he
    · have h₁ : B ⊆ P := mem_powerset.mp (mem_filter.mp hb).1
      have h₂ : B' ⊆ P := mem_powerset.mp (mem_filter.mp hb').1
      exact ⟨fun h => (hy (h₁ h)).elim, fun h => (hy (h₂ h)).elim⟩
  refine (card_le_card_of_injOn code (t := (univ : Finset I).powerset)
    (fun _ _ => mem_powerset.mpr (filter_subset _ _)) inj).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) size

def familyBound (C H : ℕ) :=
  templateBound ((4*H*C)^2) (errorFactor C H) * 2^(8*C*H^2)

/-- A finite version of the bounded-family argument, uniform in the site
population and independent of the number of candidate events. -/
theorem synchronized (hC : 0 < C) (hH : 0 < H) (hp : 0 < P.card)
    (hd : D.card ≤ C*P.card) (hl : ∀ x ∈ P, ∀ y ∈ P, l x y ∈ D)
    (hi : ∀ x ∈ P, Set.InjOn (l x) P) :
    ∃ F : Finset (Finset α), F.card ≤ familyBound C H ∧
      ∀ A : Finset α, Recognized P D l C H A → A ∈ F := by
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have pos := card_pos.mpr (show D.Nonempty from ⟨_,hl x hx x hx⟩)
  let M := (4*H*C)^2
  have row (y : α) : rowError D (labels P l C H y) 0 ≤ (D.card:ℤ)*M := by
    unfold rowError
    calc
      _ ≤ ∑ _d ∈ D, (M:ℤ) := by
        refine sum_le_sum fun d _ => ?_
        simp only [Pi.zero_apply,sub_zero,labels]
        split
        · exact_mod_cast (le_refl M)
        · simp
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have bound : (∑ y ∈ P, rowError D (labels P l C H y) 0) ≤ (M:ℤ)*P.card*D.card := by
    refine (sum_le_sum (fun y (_ : y ∈ P) => row y)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
    ring
  obtain ⟨B,hB,near⟩ := approximate P D (labels P l C H) M (errorFactor C H) hp pos bound
  refine ⟨B.biUnion (cluster P D l C H), ?_, ?_⟩
  · calc
      _ ≤ ∑ _U ∈ B, 2^(8*C*H^2) :=
        card_biUnion_le.trans (sum_le_sum fun U _ => cluster_count hC hH hp hd hl hi U)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ hB
  intro A ha
  obtain ⟨U,hU,herr⟩ := near A (recognized_margin hC hH hd hi ha)
  exact mem_biUnion.mpr ⟨U,hU,mem_filter.mpr ⟨mem_powerset.mpr ha.1,ha,herr⟩⟩

end Erdos657.Lower.LocalSites
