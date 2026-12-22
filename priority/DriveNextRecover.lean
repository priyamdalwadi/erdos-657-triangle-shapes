import DriveNextFinite

/-!
# Propagation of field containment across a deleted set
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


private theorem three_mem (T : Subfield ℂ) {p a b c : Vec}
    (ha : a.1 ∈ T ∧ a.2 ∈ T) (hb : b.1 ∈ T ∧ b.2 ∈ T) (hc : c.1 ∈ T ∧ c.2 ∈ T)
    (hd : orient a b c ≠ 0) (da : distSq p a ∈ T)
    (db : distSq p b ∈ T) (dc : distSq p c ∈ T) : p.1 ∈ T ∧ p.2 ∈ T := by
  have det : orient a b c ∈ T :=
    T.sub_mem (T.mul_mem (T.sub_mem hb.1 ha.1) (T.sub_mem hc.2 ha.2))
      (T.mul_mem (T.sub_mem hb.2 ha.2) (T.sub_mem hc.1 ha.1))
  have key (u : Vec) (hu : u.1 ∈ T ∧ u.2 ∈ T) (du : distSq p u ∈ T) :
      p.1 * (u.2 - a.2) + p.2 * (u.1 - a.1) ∈ T := by
    rw [show p.1 * (u.2 - a.2) + p.2 * (u.1 - a.1) =
      distSq p a - distSq p u + (u.1 * u.2 - a.1 * a.2) by unfold distSq; ring]
    exact T.add_mem (T.sub_mem da du)
      (T.sub_mem (T.mul_mem hu.1 hu.2) (T.mul_mem ha.1 ha.2))
  have solve (x : ℂ) (h : orient a b c * x ∈ T) : x ∈ T := by
    simpa only [inv_mul_cancel_left₀ hd] using T.mul_mem (T.inv_mem det) h
  constructor
  · apply solve
    convert T.sub_mem (T.mul_mem (T.sub_mem hb.1 ha.1) (key c hc dc))
      (T.mul_mem (T.sub_mem hc.1 ha.1) (key b hb db)) using 1
    unfold orient
    ring
  · apply solve
    convert T.sub_mem (T.mul_mem (T.sub_mem hc.2 ha.2) (key b hb db))
      (T.mul_mem (T.sub_mem hb.2 ha.2) (key c hc dc)) using 1
    unfold orient
    ring

theorem anchored_mem (T : Subfield ℂ) {Q : ι → Core.Point} {f : Core.Image Q}
    {s t : Vec} (hs : s.1 * s.2 ≠ 0) (ha : Anchored (Core.split Q) U)
    (h : ∀ i ∈ U, (Core.row Q f s t i).1 ∈ T ∧ (Core.row Q f s t i).2 ∈ T) :
    ∀ i, (Core.row Q f s t i).1 ∈ T ∧ (Core.row Q f s t i).2 ∈ T := by
  intro i
  by_cases hi : i ∈ U
  · exact h _ hi
  obtain ⟨a,ha,b,hb,c,hc,hd,h₁,h₂,h₃⟩ := ha i hi
  let Y := Core.row Q f s t
  have dm (j) (e : Represented (Core.split Q) U i j) : distSq (Y i) (Y j) ∈ T := by
    obtain ⟨u,hu,v,hv,eq⟩ := e
    have r : distSq (Y i) (Y j) = distSq (Y u) (Y v) := by
      simp only [Y,Core.row,Function.comp_apply,distSq_normalize,eq]
    rw [r]
    exact T.mul_mem (T.sub_mem (h u hu).1 (h v hv).1) (T.sub_mem (h u hu).2 (h v hv).2)
  refine three_mem T (h _ ha) (h _ hb) (h _ hc) ?_ (dm a h₁) (dm b h₂) (dm c h₃)
  simp only [Core.row,Function.comp_apply,orient_normalize]
  exact mul_ne_zero hs ((map_ne_zero_iff f f.injective).mpr hd)

theorem split_mem (T : Subfield ℂ) {Q : ι → Core.Point} {f : Core.Image Q}
    (h : ∀ i, f (Core.split Q i).1 ∈ T ∧ f (Core.split Q i).2 ∈ T) :
    ∀ z, f z ∈ T := by
  intro z
  have hz : z ∈ IntermediateField.adjoin ℚ (coordinates (Core.split Q)) := by
    rw [Core.split_generates]; trivial
  refine IntermediateField.adjoin_induction ℚ (p := fun z _ => f z ∈ T) ?_ ?_ ?_ ?_ ?_ hz
  · rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact (h i).1
    · exact (h i).2
  · intro x
    rw [f.commutes]
    simp
  · intro x y _ _ hx hy
    rw [map_add]; exact T.add_mem hx hy
  · intro x _ hx
    rw [map_inv₀]; exact T.inv_mem hx
  · intro x y _ _ hx hy
    rw [map_mul]; exact T.mul_mem hx hy

#print axioms anchored_mem
#print axioms split_mem
end Erdos657.Velocity.Flux
