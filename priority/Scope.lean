import Minimum
import Erdos657.Reduction

/-! Logical scope of the two eventual implications.

The auxiliary lemmas below deliberately take the final distance result as
input. They are a dependency check. Feeding the results to conditional_planar
would run the argument backwards. This file is outside the paper's project.
-/
namespace Minimum657.Scope

open Erdos657 Reduction Finset Filter

noncomputable section

def point (x : ℝ × ℝ) : Euclidean.Plane := WithLp.toLp 2 ![x.1, x.2]

theorem realize (P : Finset (ℝ × ℝ)) : Euclidean.cartesian (P.image point) = P := by
  rw [Euclidean.cartesian, image_image]
  have h : Euclidean.coords ∘ point = id := by
    ext x <;> rfl
  rw [h, image_id]

theorem planar_of_limit
    (h : Tendsto (fun n : ℕ => (D n : ℝ) / (n : ℝ)) atTop atTop) :
    PlanarDivergence := by
  intro C
  obtain ⟨m, hm⟩ := eventually_atTop.mp (h.eventually (eventually_gt_atTop (C : ℝ)))
  refine ⟨m+1, ?_⟩
  intro P hn hp
  let A := P.image point
  have hc : Euclidean.cartesian A = P := realize P
  have hs : A.card = P.card := (Euclidean.card_cartesian A).symm.trans (congrArg _ hc)
  have ha : Euclidean.Proper A := (Euclidean.proper_iff A).mpr (hc.symm ▸ hp)
  have hd : D P.card ≤ (Shapes.distances P).card := by
    have he := Euclidean.card_distances A
    rw [hc] at he
    rw [he]
    exact D_le hs ((proper_iff_scalene A).mp ha)
  have hpos : 0 < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  have hlt := (lt_div_iff₀ hpos).mp (hm P.card (by omega))
  exact lt_of_lt_of_le (by exact_mod_cast hlt : C * P.card < D P.card) hd

variable (K : Subfield ℝ)

def liftPoint (x : K × K) : ℝ × ℝ := (x.1.val, x.2.val)

theorem lift_inj : Function.Injective (liftPoint K) :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem lift_sq (x y : K × K) :
    Heron.sq (liftPoint K x - liftPoint K y) = (Heron.sq (x-y)).val := by
  simp [liftPoint, Heron.sq]

theorem lift_proper {R : Finset (K × K)} (hr : Proper R) :
    Proper (R.image (liftPoint K)) := by
  intro x hx y hy z hz hxy hxz he
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
  rw [lift_sq, lift_sq] at he
  exact congrArg _ (hr u hu v hv w hw (fun q => hxy (q ▸ rfl)) (fun q => hxz (q ▸ rfl))
    (Subtype.ext he))

theorem lift_count (R : Finset (K × K)) :
    (Shapes.distances (R.image (liftPoint K))).card ≤ (Shapes.distances R).card := by
  let val : K → ℝ := Subtype.val
  have hsub : Shapes.distances (R.image (liftPoint K)) ⊆ (Shapes.distances R).image val := by
    intro r hr
    obtain ⟨h0, hm⟩ := mem_erase.mp hr
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hm
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    change Heron.sq (liftPoint K u - liftPoint K v) ≠ 0 at h0
    rw [lift_sq] at h0
    refine mem_image.mpr ⟨Heron.sq (u-v), mem_erase.mpr ⟨?_,
      mem_image.mpr ⟨(u,v), mem_product.mpr ⟨hu,hv⟩, rfl⟩⟩, (lift_sq K u v).symm⟩
    intro hz
    exact h0 (by rw [hz]; rfl)
  exact (card_le_card hsub).trans card_image_le

theorem core_consequence (h : PlanarDivergence) : CoreReduction := by
  intro C
  obtain ⟨m, hm⟩ := h C
  exact ⟨1, m, fun P hn hp hd => (not_le_of_gt (hm P hn hp) hd).elim⟩

theorem shape_consequence (h : PlanarDivergence) : ManyShapes := by
  intro C _
  obtain ⟨m, hm⟩ := h C
  refine ⟨m, ?_⟩
  intro K _ R hn hr hd
  have hs := card_image_of_injective R (lift_inj K)
  have hlt := hm _ (hs.symm ▸ hn) (lift_proper K hr)
  rw [hs] at hlt
  exact (not_le_of_gt hlt ((lift_count K R).trans hd)).elim

/-- The two open geometric implications together are equivalent to the target
given the arithmetic input. This explains why a proof from the target itself
does not complete the proposed alternative argument. -/
theorem scope (a : SquareUniformity) :
    PlanarDivergence ↔ CoreReduction ∧ ManyShapes :=
  ⟨fun h => ⟨core_consequence h, shape_consequence h⟩,
    fun ⟨c,s⟩ => conditional_planar c a s⟩

end
end Minimum657.Scope
