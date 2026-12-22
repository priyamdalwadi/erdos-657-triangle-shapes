import Mathlib.Combinatorics.Pigeonhole
import Erdos657.Core
import Erdos657.SmallDifference

/-!
# Three equal-length, pairwise nonparallel displacements

The difference set of a progression-free configuration has superlinear
size. A linear bound on lengths therefore gives a circle containing more
than two antipodal pairs of displacements.
-/

noncomputable section
namespace Erdos657.Affine
open Finset Core Heron Reduction Shapes
open scoped Pointwise Classical

def enc (x : Point) : ℂ := x.1 + x.2 * Complex.I

theorem enc_inj : Function.Injective enc := by
  intro x y h
  exact Prod.ext (by simpa [enc] using congrArg Complex.re h)
    (by simpa [enc] using congrArg Complex.im h)

theorem enc_sub (x y : Point) : enc (x-y) = enc x - enc y := by
  simp only [enc,Prod.fst_sub,Prod.snd_sub,Complex.ofReal_sub]
  ring

theorem free {P : Finset Point} (hp : Proper P) : SmallDifference.Free (P.image enc) := by
  intro a ha b hb c hc h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  have he : x-y = y-z := enc_inj (by rw [enc_sub,enc_sub]; linear_combination h)
  have hd : d y x = d y z := by
    rw [d_symm y x]
    exact congrArg Heron.sq he
  have hxz := pin_inj hp hy hx hz hd
  subst z
  exact congrArg enc (Prod.ext (by linarith [show x.1-y.1 = y.1-x.1 from congrArg Prod.fst he])
    (by linarith [show x.2-y.2 = y.2-x.2 from congrArg Prod.snd he]))

theorem parallel {u v : Point} (he : Heron.sq u = Heron.sq v) (hz : det u v = 0) :
    v = u ∨ v = -u := by
  have h : Heron.sq (v-u) * Heron.sq (v+u) = 0 := by
    simp only [Heron.sq,det,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at *
    linear_combination (u.1^2+u.2^2-v.1^2-v.2^2)*he + 4*(u.1*v.2-u.2*v.1)*hz
  have zero (x : Point) (hx : Heron.sq x = 0) : x = 0 := by
    unfold Heron.sq at hx
    exact Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x.2]))
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x.1]))
  rcases mul_eq_zero.mp h with h|h
  · exact .inl (sub_eq_zero.mp (zero _ h))
  · exact .inr (eq_neg_of_add_eq_zero_left (zero _ h))

def Triple (P : Finset Point) : Prop :=
  ∃ u ∈ P-P, ∃ v ∈ P-P, ∃ w ∈ P-P, Heron.sq u ≠ 0 ∧ Heron.sq u = Heron.sq v ∧ Heron.sq u = Heron.sq w ∧
    det u v ≠ 0 ∧ det u w ≠ 0 ∧ det v w ≠ 0

theorem triple (C : ℕ) : ∃ N : ℕ, ∀ P : Finset Point, N ≤ P.card → Proper P →
    (distances P).card ≤ C*P.card → Triple P := by
  obtain ⟨N,grow⟩ := SmallDifference.large_difference (K := ℂ) (4*(C+1))
  refine ⟨N+1,?_⟩
  intro P size hp hd
  let A := P.image enc
  let S := insert 0 (distances P)
  have hc : A.card = P.card := card_image_of_injective _ enc_inj
  have hm : A-A ⊆ (P-P).image enc := by
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_sub.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    exact mem_image.mpr ⟨x-y,sub_mem_sub hx hy,enc_sub x y⟩
  have hs : ∀ a ∈ P-P, Heron.sq a ∈ S := by
    intro a ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp ha
    by_cases h : Heron.sq (x-y) = 0
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h,mem_image.mpr
      ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩))
  have big := (grow A (by omega) (free hp)).trans_le ((card_le_card hm).trans card_image_le)
  have hS : S.card ≤ (distances P).card + 1 := card_insert_le _ _
  rw [hc,show 4*(C+1)*P.card=4*(C*P.card)+4*P.card by ring] at big
  obtain ⟨d,_,h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hs
    (show S.card * 4 < (P-P).card by omega)
  let F := (P-P).filter fun x => Heron.sq x = d
  change 4 < F.card at h
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < F.card by omega)
  have pick (D : Finset Point) (hd : D.card ≤ 4) : ∃ v ∈ F, v ∉ D := by
    by_contra! H
    have := card_le_card (show F ⊆ D from fun i hi => H i hi)
    omega
  obtain ⟨v,hv,ne⟩ := pick {u,-u} (card_le_two.trans (by decide))
  obtain ⟨w,hw,nw⟩ := pick ({u,-u} ∪ {v,-v})
    ((card_union_le _ _).trans (Nat.add_le_add card_le_two card_le_two))
  simp only [mem_union,mem_insert,mem_singleton,not_or] at ne nw
  obtain ⟨hu,eu⟩ := mem_filter.mp hu
  obtain ⟨hv,ev⟩ := mem_filter.mp hv
  obtain ⟨hw,ew⟩ := mem_filter.mp hw
  have uv : det u v ≠ 0 := fun hz => (not_or.mpr ne) (parallel (eu.trans ev.symm) hz)
  refine ⟨u,hu,v,hv,w,hw,?_,eu.trans ev.symm,eu.trans ew.symm,uv,
    fun hz => (not_or.mpr nw.1) (parallel (eu.trans ew.symm) hz),
    fun hz => (not_or.mpr nw.2) (parallel (ev.trans ew.symm) hz)⟩
  intro hz
  have uz : u = 0 := by
    unfold Heron.sq at hz
    exact Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u.2]))
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u.1]))
  exact uv (by simp [uz,det])

#print axioms triple
end Erdos657.Affine
