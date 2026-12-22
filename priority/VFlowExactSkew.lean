import VFlowProportion
import Erdos657.VelocityAffine

/-!
# Ruling out affine shears between two exact embeddings

No choice of a normalized chart is needed for this argument.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Core Rigidity Derivative
open scoped Classical Pointwise

variable {P G : Finset Point} {o e : G} {W : Finset G}

def frameImage (o e : G) (f : Image (array o e)) :=
  row (array o e) f (1,1) (0,0)

theorem image_len (f : Image (array o e)) (i j : G) :
    lengthSq (frameImage o e f) i j = f (edgeLength o e (i,j)) := by
  simp only [lengthSq,frameImage,row,Function.comp_apply,distSq_normalize,
    one_mul,edgeLength]

theorem image_eq (he : e ≠ o) (f : Image (array o e)) (i j k l : G) :
    lengthSq (frameImage o e f) i j = lengthSq (frameImage o e f) k l ↔
      d i j = d k l := by
  have inj : Function.Injective f := f.injective
  rw [image_len,image_len,inj.eq_iff]
  exact split_eq he _ _ _ _

theorem image_ne (he : e ≠ o) (f : Image (array o e)) {i j : G} (ne : i ≠ j) :
    lengthSq (frameImage o e f) i j ≠ 0 := by
  intro hz
  have eq : d i j = d i i := (image_eq he f i j i i).mp
    (by rw [hz]; simp [lengthSq,distSq])
  rw [d_self] at eq
  exact d_ne (fun a => ne (Subtype.ext a)) eq

def Directional (W : Finset G) (X : G → Vec) (u v : ℂ) : Prop :=
  ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, ∀ l ∈ W, d i j = d k l →
    u*((X i).1-(X j).1)^2 + v*((X i).2-(X j).2)^2 =
    u*((X k).1-(X l).1)^2 + v*((X k).2-(X l).2)^2

def NoSkew (W : Finset G) (X : G → Vec) : Prop :=
  ∀ u v : ℂ, Directional W X u v → u = 0 ∧ v = 0

theorem no_skew (C : ℕ) :
    ∃ N : ℕ, ∀ P : Finset Point, Reduction.Proper P →
    ∀ G ⊆ P, ∀ o e : G, e ≠ o →
    ∀ W : Finset G, N ≤ W.card → (Shapes.distances P).card ≤ C * W.card →
    ∀ f : Image (array o e), NoSkew W (frameImage o e f) := by
  obtain ⟨N,large⟩ := SmallDifference.large_difference (K := ℂ) (4 * (C + 1))
  refine ⟨N + 1,?_⟩
  intro P hp G sub o e he W hw hd f u v dir
  let X := frameImage o e f
  have fst : Function.Injective (fun i => (X i).1) := by
    intro i j eq
    by_contra ne
    exact image_ne he f ne (by change lengthSq X i j = 0; simp [lengthSq,distSq,eq])
  have snd : Function.Injective (fun i => (X i).2) := by
    intro i j eq
    by_contra ne
    exact image_ne he f ne (by change lengthSq X i j = 0; simp [lengthSq,distSq,eq])
  let V (i : G) : Vec := (v * (X i).2,u * (X i).1)
  have aff : AffineOn W X V 0 (v,u) 0 := by
    intro i _
    simp [V]
  let D (i j : G) := d i j
  let S := insert 0 (Shapes.distances P)
  have mem (i : G) (_ : i ∈ W) (j : G) (_ : j ∈ W) : D i j ∈ S := by
    by_cases hz : D i j = 0
    · exact mem_insert.mpr (.inl hz)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hz, mem_image.mpr
      ⟨(i.val,j.val),mem_product.mpr ⟨sub i.2,sub j.2⟩,rfl⟩⟩))
  have defect : Defect W D X V 0 := by
    intro i hi j hj k hk l hl h
    have eq := dir i hi j hj k hk l hl h
    rw [affine_variation aff hi hj,affine_variation aff hk hl]
    apply norm_le_zero_iff.mpr
    change u*((X i).1-(X j).1)^2 + v*((X i).2-(X j).2)^2 =
      u*((X k).1-(X l).1)^2 + v*((X k).2-(X l).2)^2 at eq
    simp only [Prod.fst_zero,Prod.snd_zero]
    linear_combination eq
  by_contra bad
  have nz : (v,u) ≠ (0 : Vec) := fun eq =>
    bad ⟨congrArg Prod.snd eq,congrArg Prod.fst eq⟩
  have small := small_of_shear S mem (fun i j k l => (image_eq he f i j k l).mpr) snd aff nz defect
  have card : (W.image fun i => (X i).1).card = W.card := card_image_of_injective _ fst
  have grow := large (W.image fun i => (X i).1) (by omega) (projected_free hp sub he f (1,1) (0,0))
  rw [card,show 4 * (C+1) * W.card = 4 * (C * W.card) + 4 * W.card by ring] at grow
  have cap : S.card ≤ (Shapes.distances P).card + 1 := card_insert_le _ _
  change (W.image (fun i => (X i).1) - W.image (fun i => (X i).1)).card ≤ 4*S.card at small
  omega

#print axioms no_skew
end Erdos657.Velocity.Flux
