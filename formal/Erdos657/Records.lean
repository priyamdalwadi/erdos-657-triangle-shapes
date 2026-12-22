import Erdos657.Tests

/-!
From site observations to a distribution on each oriented shape.
The auxiliary symbol covers records always transmitted and the
residual ambiguity after all tests. Its support can grow with P.
-/

noncomputable section
namespace Erdos657.Lower
open Real Finset Erdos657.Shapes Erdos657.Heron Erdos657.Tests
variable {K : Subfield ℝ} {P : Finset (Plane K)} {L : Type}

def firstGaps (P : Finset (Plane K)) := P.offDiag.image (fun e => e.2 - e.1)

theorem gap_mem {x y : Plane K} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    y - x ∈ firstGaps P :=
  mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩

theorem gap_output {v : Vec2 K} (hv : v ∈ support P) : v.1 ∈ firstGaps P := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
  obtain ⟨hm,hn⟩ := mem_filter.mp ht
  exact gap_mem (mem_product.mp hm).1 (mem_product.mp (mem_product.mp hm).2).1 hn.1

theorem unique_output {u v : Vec2 K} (hu : u ∈ support P) (hs : label u = label v)
    (he : u.1 = v.1) : u = v := by
  have hg := gap_output hu
  have hn : Heron.sq u.1 ≠ 0 := by
    obtain ⟨⟨x,y⟩, hh, heq⟩ := mem_image.mp hg
    rw [← heq]
    change Heron.sq (y - x) ≠ 0
    unfold Heron.sq
    intro hc
    have hx := sq_nonneg (y-x).1
    have hy := sq_nonneg (y-x).2
    have hx' : (y-x).1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hy' : (y-x).2 = 0 := sq_eq_zero_iff.mp (by linarith)
    exact (mem_offDiag.mp hh).2.2 (sub_eq_zero.mp (Prod.ext hx' hy')).symm
  unfold label at hs
  rw [← he] at hs
  exact Prod.ext he (right_eq_of_shape_eq hn hs)

abbrev Stamp (K : Subfield ℝ) := K × K × K × Bool

structure Observations (P : Finset (Plane K)) (L : Type) where
  tag : Tri K → L
  aux : Plane K → ℕ
  weight : ℕ → ℝ
  pos : ∀ j ∈ (firstGaps P).image aux, 0 < weight j
  budget : ∑ j ∈ (firstGaps P).image aux, weight j ≤ 1
  tests : List (Plane K → ℕ)
  bad : L → Stamp K → (Plane K → ℕ) → Bool
  separate : ∀ x ∈ firstGaps P, ∀ y ∈ firstGaps P, Heron.sq x = Heron.sq y → aux x = aux y →
    (∀ f ∈ tests, f x = f y) → x = y
  known : ∀ t ∈ triples P, ∀ u ∈ triples P, tag t = tag u →
    label (output t) = label (output u) → ∀ f ∈ tests,
    bad (tag t) (label (output t)) f = false → f (output t).1 = f (output u).1

namespace Observations
variable (D : Observations P L)

def pool (d : K) (j : ℕ) := (firstGaps P).filter fun x => Heron.sq x = d ∧ D.aux x = j

theorem mem_pool {x} (hx : x ∈ firstGaps P) : x ∈ D.pool (Heron.sq x) (D.aux x) :=
  mem_filter.mpr ⟨hx,rfl,rfl⟩

theorem final_card {x} (hx : x ∈ firstGaps P) :
    (lastCell (D.pool (Heron.sq x) (D.aux x)) x D.tests).card = 1 := by
  suffices lastCell (D.pool (Heron.sq x) (D.aux x)) x D.tests = {x} by rw [this, card_singleton]
  ext y
  rw [mem_lastCell, mem_singleton]
  constructor
  · rintro ⟨hy,h⟩
    obtain ⟨hy,hd,hj⟩ := mem_filter.mp hy
    exact D.separate y hy x hx hd hj h
  · rintro rfl
    exact ⟨D.mem_pool hx,fun _ _ => rfl⟩

def seen (l : L) (v : Vec2 K) := ∃ t ∈ triples P, D.tag t = l ∧ output t = v

open scoped Classical in
def mass (l : L) (v : Vec2 K) : ℝ :=
  if D.seen l v then
    D.weight (D.aux v.1) * exp (-loss (D.pool (label v).1 (D.aux v.1))
      (D.bad l (label v)) v.1 D.tests)
  else 0

theorem by_symbol (l : L) (s : Stamp K) (j : ℕ) (hj : j ∈ (firstGaps P).image D.aux) :
    ∑ v ∈ (support P).filter (fun v => label v = s) with D.aux v.1 = j,
      D.mass l v ≤ D.weight j := by
  classical
  let U := ((support P).filter (fun v => label v = s)).filter fun v => D.aux v.1 = j
  let R := U.filter (D.seen l)
  let f := fun x => exp (-loss (D.pool s.1 j) (D.bad l s) x D.tests)
  have info (v) (hv : v ∈ R) :
      (v ∈ support P ∧ label v = s) ∧ D.aux v.1 = j ∧ D.seen l v := by
    simp only [R, U, mem_filter] at hv
    exact ⟨hv.1.1,hv.1.2,hv.2⟩
  have hinj : Set.InjOn Prod.fst (R : Set (Vec2 K)) := by
    intro u hu v hv he
    exact unique_output (info _ hu).1.1 ((info _ hu).1.2.trans (info _ hv).1.2.symm) he
  have hsub : R.image Prod.fst ⊆ D.pool s.1 j := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨hs,he⟩,ha,_⟩ := info _ hv
    exact mem_filter.mpr ⟨gap_output hs, congrArg Prod.fst he,ha⟩
  have agree : ∀ g ∈ D.tests, D.bad l s g = false →
      ∀ x ∈ R.image Prod.fst, ∀ y ∈ R.image Prod.fst, g x = g y := by
    intro g hg hb x hx y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    obtain ⟨⟨_,hv'⟩,_,t,ht,hlt,rfl⟩ := info _ hv
    obtain ⟨⟨_,hw'⟩,_,u,hu,hlu,rfl⟩ := info _ hw
    exact D.known _ ht _ hu (hlt.trans hlu.symm) (hv'.trans hw'.symm) g hg
      (by rw [hlt,hv',hb])
  have hm : ∑ x ∈ R.image Prod.fst, f x ≤ 1 := loss_mass _ _ _ _ hsub agree
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hm (D.pos _ hj).le).trans_eq (mul_one _))
  rw [sum_image hinj, mul_sum]
  change ∑ v ∈ U, D.mass l v = ∑ v ∈ U.filter (D.seen l), D.weight j * f v.1
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hv,hj'⟩ := mem_filter.mp hv
  have he := (mem_filter.mp hv).2
  simp only [mass, he, hj', f]

def code : LabelCode P L where
  tag := D.tag
  q := D.mass
  nonneg := by
    intro l v hv
    have hp := D.pos _ (mem_image_of_mem _ (gap_output hv))
    unfold mass
    split <;> positivity
  pos := by
    intro t ht
    have h : D.seen (D.tag t) (output t) := ⟨t, ht, rfl, rfl⟩
    have hp := D.pos _ (mem_image_of_mem _ (gap_output (mem_image_of_mem output ht)))
    rw [mass, if_pos h]
    exact mul_pos hp (exp_pos _)
  budget := by
    intro l s _
    have maps : ∀ v ∈ (support P).filter (fun v => label v = s),
        D.aux v.1 ∈ (firstGaps P).image D.aux :=
      fun _ hv => mem_image_of_mem _ (gap_output (mem_filter.mp hv).1)
    rw [← sum_fiberwise_of_maps_to (g := fun v : Vec2 K => D.aux v.1) maps]
    exact (sum_le_sum (D.by_symbol l s)).trans D.budget

def price (x : Plane K) : ℝ := -log (D.weight (D.aux x))

theorem code_cost {t} (ht : t ∈ triples P) :
    -log (D.code.q (D.tag t) (output t)) = D.price (output t).1 +
      loss (D.pool (Heron.sq (output t).1) (D.aux (output t).1))
        (D.bad (D.tag t) (label (output t))) (output t).1 D.tests := by
  have hp := D.pos _ (mem_image_of_mem _ (gap_output (mem_image_of_mem output ht)))
  have h : D.seen (D.tag t) (output t) := ⟨t, ht, rfl, rfl⟩
  change -log (D.mass (D.tag t) (output t)) = _
  rw [mass, if_pos h, log_mul hp.ne' (exp_pos _).ne', log_exp, neg_add, neg_neg]
  rfl

end Observations
end Erdos657.Lower
