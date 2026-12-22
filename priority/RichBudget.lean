import RichTools
import Erdos657.SmallDifference

/-!
# Consequences of the intermediate rich-motion count

The only prior asymptotic estimate used here is Nr.Cr.Aq.rH. Its input
allows the two sets to differ as long as they have a common distance list.
-/
noncomputable section
namespace Erdos657.Geometry

open Finset Nr Nr.Sw Nr.Sw.Mt Nr.Dv Nr.Cr
open scoped Classical

def RichAt (P Q : Finset ℂ) (R B : ℕ) : Prop :=
  ∀ F : Finset MC, (∀ f ∈ F, UN f) →
    (∀ f ∈ F, P.card ≤ R * Cr.Ht P Q f) → B * F.card ≤ P.card

variable {P Q : Finset ℂ} {D : Finset ℝ} {n C B R : ℕ}

theorem few (C B R : ℕ) (hr : 0 < R) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ P D, Dt P D n C → ∀ Q, Dt Q D n C → RichAt P Q R B := by
  filter_upwards [Nr.Cr.Aq.rH C 1,Filter.eventually_ge_atTop (B^8 * R^60),
    Filter.eventually_gt_atTop R] with n h hn hR
  intro P D p Q q F u r
  obtain ⟨W,hw,rich⟩ := h P D p
  rw [pow_one] at hw
  rw [p.iE] at r ⊢
  have hb := rich Q q R hr hR F u r
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (Nat.zero_le n)
  calc
    _ = B^8 * F.card^8 := mul_pow _ _ _
    _ ≤ B^8 * (n*R^60) := Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_right _ hw))
    _ = (B^8 * R^60)*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ hn
    _ ≤ n^8 := by rw [← sq]; exact Nat.pow_le_pow_right (hr.trans hR) (by decide)

theorem few_flip (C B R : ℕ) (hr : 0 < R) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ P D, Dt P D n C → ∀ Q, Dt Q D n C → RichAt Q P R B := by
  filter_upwards [few C B R hr] with n h
  exact fun P D p Q q => h Q D q P p

theorem hit_le (P Q : Finset ℂ) (g : MC) : Cr.Ht P Q g ≤ P.card :=
  (card_le_card inter_subset_left).trans card_image_le

theorem sum_hits {F : Finset MC} (u : ∀ g ∈ F, UN g) (size : F.card ≤ 2 * C * P.card)
    (rich : RichAt P P (4 * (C+1) * B) (2*B)) :
    B * ∑ g ∈ F, Cr.Ht P P g ≤ P.card^2 := by
  let H := F.filter fun g => P.card ≤ 4*(C+1)*B * Cr.Ht P P g
  have hs : H ⊆ F := filter_subset _ _
  have count := rich H (fun g hg => u g (hs hg)) (fun _ hg => (mem_filter.mp hg).2)
  have hh : 2*B * ∑ g ∈ H, Cr.Ht P P g ≤ P.card^2 := by
    rw [sq]
    refine (Nat.mul_le_mul_left _ (sum_le_sum fun g (_ : g ∈ H) => hit_le P P g)).trans ?_
    rw [sum_const,smul_eq_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ count
  have low : 2*B * ∑ g ∈ F \ H, Cr.Ht P P g ≤ P.card^2 := by
    have f (g : MC) (hg : g ∈ F \ H) : 4*(C+1)*B * Cr.Ht P P g ≤ P.card := by
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hg
      exact le_of_not_ge fun e => h2 (mem_filter.mpr ⟨h1,e⟩)
    have ht := sum_le_sum f
    rw [← mul_sum,sum_const,smul_eq_mul] at ht
    have hc := ht.trans (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans size))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(C+1) by positivity)
    linarith only [hc,show 0 ≤ P.card^2 by positivity]
  rw [← sum_sdiff hs]
  linarith only [hh,low]


theorem cover_hits {S : Finset ℂ} {F : Finset MC} (sub : S ⊆ P)
    (covered : ∀ x ∈ S, ∀ y ∈ S, ∃ g ∈ F, At g x = y)
    (u : ∀ g ∈ F, UN g) : S.card^2 ≤ ∑ g ∈ F, Cr.Ht P P g := by
  let A := fun g => (S ×ˢ S).filter fun p => At g p.1 = p.2
  have h : S ×ˢ S ⊆ F.biUnion A := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨g,hg,he⟩ := covered _ hx _ hy
    exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨hp,he⟩⟩
  rw [sq,← card_product]
  refine ((card_le_card h).trans card_biUnion_le).trans (sum_le_sum fun g hg => ?_)
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_, sub hx,e⟩,sub hy⟩
  intro p hp q hq he
  exact Prod.ext (Mt.inj (u g hg) ((mem_filter.mp hp).2.trans
    (he.trans (mem_filter.mp hq).2.symm))) he

theorem small_block {S : Finset ℂ} {F : Finset MC} {L : ℕ} (sub : S ⊆ P)
    (covered : ∀ x ∈ S, ∀ y ∈ S, ∃ g ∈ F, At g x = y)
    (u : ∀ g ∈ F, UN g) (size : F.card ≤ 2 * C * P.card)
    (rich : RichAt P P (4 * (C+1) * (L^2)) (2*(L^2))) :
    L * S.card ≤ P.card := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (cover_hits sub covered u)).trans (sum_hits u size rich)

theorem small_circle (p : Dt P D n C) {L : ℕ} (hl : L ≤ n)
    (rich : RichAt P P (4 * (C+1) * (L^2)) (2*(L^2))) (c : ℂ) (r : ℝ) :
    L * (P.filter fun x => ‖x-c‖ = r).card ≤ P.card := by
  let S := P.filter fun x => ‖x-c‖ = r
  by_cases hr : 0 < r
  · let z := fun t : ℂ × ℂ => (t.2-c)/(t.1-c)
    let M := (S ×ˢ S).image z
    have spec (a : ℂ) (ha : a ∈ M) : ‖a‖ = 1 ∧ ‖a-1‖ * r ∈ D := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      obtain ⟨hx,hy⟩ := mem_product.mp ht
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      obtain ⟨hy,f⟩ := mem_filter.mp hy
      have ne : t.1-c ≠ 0 := norm_ne_zero_iff.mp (e.trans_ne hr.ne')
      constructor
      · unfold z; rw [norm_div,e,f,div_self hr.ne']
      · rw [← e,← norm_mul,sub_mul,one_mul,show z t * (t.1-c) = t.2-c from div_mul_cancel₀ _ ne,
          sub_sub_sub_cancel_right]
        exact p.cQ _ hy _ hx
    have ht : Set.MapsTo (fun a => ‖a-1‖*r) (M : Set ℂ) D := fun a ha => (spec a ha).2
    have hM : M.card ≤ 2*D.card := by
      rw [card_eq_sum_card_fiberwise ht,mul_comm]
      suffices ∀ d ∈ D, (M.filter fun a => ‖a-1‖*r = d).card ≤ 2 from
        (sum_le_sum this).trans (by rw [sum_const,smul_eq_mul])
      intro d _
      refine Sw.Circle.tP (u := ((0:ℂ),(1:ℝ))) (v := ((1:ℂ),d/r))
        (by simp) ?_
      intro a ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      exact ⟨by simpa [Sw.Circle.ps] using (spec a ha).1,(eq_div_iff hr.ne').mpr he⟩
    let g : ℂ → MC := fun a => (a,c-a*c)
    refine small_block (S := S) (F := M.image g) (filter_subset _ _) ?_ ?_ ?_ rich
    · intro x hx y hy
      refine ⟨g (z (x,y)),mem_image_of_mem _ (mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩)),?_⟩
      have ne : x-c ≠ 0 := norm_ne_zero_iff.mp ((mem_filter.mp hx).2.trans_ne hr.ne')
      have h : z (x,y) * (x-c) = y-c := div_mul_cancel₀ _ ne
      change z (x,y) * x + (c-z (x,y)*c) = y
      linear_combination h
    · intro g' hg'
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hg'
      exact (spec a ha).1
    · rw [p.iE,mul_assoc]
      exact card_image_le.trans (hM.trans (Nat.mul_le_mul_left _ p.ma))
  have le : S ⊆ {c} := by
    intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_singleton.mpr (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (h.le.trans (le_of_not_gt hr)) (norm_nonneg _))))
  rw [p.iE]
  exact (Nat.mul_le_mul_left L ((card_le_card le).trans (card_singleton _).le)).trans
    (by simpa using hl)


open scoped ComplexConjugate

theorem small_line (p : Dt P D n C) {L : ℕ} (hl : L ≤ n)
    (rich : RichAt P P (4 * (C+1) * (L^2)) (2*(L^2)))
    {S : Finset ℂ} (sub : S ⊆ P) {a b c : ℂ}
    (eq : ∀ x ∈ S, a*x+b*conj x+c = 0) (hne : ¬(a=0 ∧ b=0 ∧ c=0)) :
    L * S.card ≤ P.card := by
  by_cases ha : a = 0
  · have hs : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have ex := eq x hx
      have ey := eq y hy
      rw [ha,zero_mul,zero_add] at ex ey
      by_cases hb : b = 0
      · exact (hne ⟨ha,hb,by simpa [hb] using ex⟩).elim
      exact (starRingEnd ℂ).injective (mul_left_cancel₀ hb
        (add_right_cancel (ex.trans ey.symm)))
    rw [p.iE]
    exact (Nat.mul_le_mul_left L hs).trans (by simpa using hl)
  let M := (S ×ˢ S).image (fun t => t.2-t.1)
  have hM : M.card ≤ 2*D.card := by
    let f : ℝ → ℂ := fun r => -(b * (r:ℂ)^2) / a
    refine le_trans (SmallDifference.card_le_twice M (D.image f) ?_) (Nat.mul_le_mul_left _ card_image_le)
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    refine mem_image.mpr ⟨_, p.cQ _ (sub hy) _ (sub hx), ?_⟩
    have e : a*(t.2-t.1) + b*conj (t.2-t.1) = 0 := by
      rw [map_sub]
      linear_combination eq _ hy - eq _ hx
    have ec (w : ℂ) : (‖w‖:ℂ)^2 = w * conj w := by
      rw [Complex.mul_conj,← Complex.ofReal_pow,Complex.sq_norm]
    unfold f
    rw [div_eq_iff ha,ec]
    linear_combination -(t.2-t.1)*e
  let g : ℂ → MC := fun d => (1,d)
  refine small_block (F := M.image g) sub ?_ ?_ ?_ rich
  · intro x hx y hy
    have e : y-x ∈ M := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    exact ⟨_,mem_image_of_mem g e,by change (1:ℂ)*x+(y-x)=y;ring⟩
  · intro g' hg
    obtain ⟨d,_,rfl⟩ := mem_image.mp hg
    exact norm_one
  rw [p.iE,mul_assoc]
  exact card_image_le.trans (hM.trans (Nat.mul_le_mul_left _ p.ma))

theorem regular_position (p : Dt P D n C) {m k : ℕ} (hm : n ≤ k*m)
    (hk : 0 < k) (hl : 6*k ≤ n)
    (rich : RichAt P P (4 * (C+1) * ((6*k)^2)) (2*((6*k)^2))) :
    RB P m ∧ Th P m := by
  constructor
  · intro c r
    have h := small_circle p hl rich c r
    rw [p.iE] at h
    apply Nat.le_of_mul_le_mul_left _ hk
    exact (Nat.mul_le_mul_right _ (show k ≤ 6*k by omega)).trans (h.trans hm)
  intro S hs he a b c eq
  by_contra h
  have d := small_line p hl rich hs eq h
  rw [p.iE] at d
  have e := Nat.mul_lt_mul_of_pos_left he hk
  linarith only [d,e,hm]

end Erdos657.Geometry
