import VFlowExactSkew

/-!
# Exact affine dependence between two lifts identifies the metric
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Core Rigidity Derivative
open scoped Classical Pointwise

variable {P G : Finset Point} {o e : G} {W : Finset G}

theorem NoSkew.spans {X : G → Vec} (s : NoSkew W X) : Spans X W := by
  intro u v nz c
  by_contra! line
  have d (i) (hi : i ∈ W) (j) (hj : j ∈ W) :
      u*((X i).1-(X j).1) = -v*((X i).2-(X j).2) := by
    linear_combination line i hi - line j hj
  have z (i) (hi : i ∈ W) (j) (hj : j ∈ W) :
      u^2*((X i).1-(X j).1)^2 + -(v^2)*((X i).2-(X j).2)^2 = 0 := by
    rw [← mul_pow,d i hi j hj,mul_pow,neg_sq,neg_mul,add_neg_cancel]
  obtain ⟨a,b⟩ := s (u^2) (-(v^2)) (fun i hi j hj k hk l hl _ =>
    (z i hi j hj).trans (z k hk l hl).symm)
  exact nz.elim (fun h => h (sq_eq_zero_iff.mp a))
    (fun h => h (sq_eq_zero_iff.mp (neg_eq_zero.mp b)))

theorem affine_len {X Y : G → Vec} {a b t : Vec} (h : AffineOn W X Y a b t)
    {i j} (hi : i ∈ W) (hj : j ∈ W) :
    lengthSq Y i j = (a.1*a.2+b.1*b.2) * lengthSq X i j +
      a.1*b.2*((X i).1-(X j).1)^2 + a.2*b.1*((X i).2-(X j).2)^2 := by
  simp only [lengthSq,distSq,h i hi,h j hj]
  ring

theorem affine_scale (he : e ≠ o) (f g : Image (array o e))
    (size : 1 < W.card) (s : NoSkew W (frameImage o e f))
    {a b t : Vec} (h : AffineOn W (frameImage o e f) (frameImage o e g) a b t) :
    ∃ c : ℂ, c ≠ 0 ∧ W.card*(W.card-1) ≤ (proportional o e g f c).card := by
  have dir : Directional W (frameImage o e f) (a.1*b.2) (a.2*b.1) := by
    intro i hi j hj k hk l hl eq
    have hg := (image_eq he g i j k l).mpr eq
    rw [affine_len h hi hj,affine_len h hk hl,(image_eq he f i j k l).mpr eq] at hg
    linear_combination hg
  obtain ⟨u,v⟩ := s _ _ dir
  let c := a.1*a.2+b.1*b.2
  have scale (i) (hi : i ∈ W) (j) (hj : j ∈ W) :
      lengthSq (frameImage o e g) i j = c * lengthSq (frameImage o e f) i j := by
    rw [affine_len h hi hj,u,v,zero_mul,zero_mul,add_zero,add_zero]
  refine ⟨c,?_,?_⟩
  · intro zero
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp size
    exact image_ne he g ne (by rw [scale i hi j hj,zero,zero_mul])
  have sub : W.offDiag ⊆ proportional o e g f c := by
    intro p hp
    obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp hp
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_attach _ _,mem_attach _ _,ne⟩,?_⟩
    simpa only [image_len] using scale _ hi _ hj
  have q := card_le_card sub
  rw [offDiag_card] at q
  simpa only [Nat.mul_sub,mul_one] using q

#print axioms affine_scale
end Erdos657.Velocity.Flux
