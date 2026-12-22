import VFlowExactProject

/-!
# Bounded individual projection degrees give many collisions
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Core Rigidity Derivative
open scoped Classical Pointwise

variable {P G : Finset Point} {o e : G} {W : Finset G}

open Polynomial PinTest

theorem value_orbit {x : ℝ} {m : ℕ} (v : SmallValue x m) : SmallOrbit (x : ℂ) m := by
  obtain ⟨p,hp,deg,root⟩ := v.poly
  have eq : aeval (x : ℂ) p = 0 := by
    change aeval (algebraMap ℝ ℂ x) p = 0
    rw [aeval_algebraMap_apply,root,map_zero]
  let S := (p.aroots ℂ).toFinset
  have cap : Fintype.card S ≤ m := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans deg))
  have mem (f : ℂ →ₐ[ℚ] ℂ) : f x ∈ S :=
    Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp,by rw [aeval_algHom_apply,eq,map_zero]⟩)
  let code : S ↪ Fin m := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb cap)
  exact ⟨fun f => code ⟨f x,mem f⟩,fun f g e => congrArg Subtype.val (code.injective e)⟩

theorem count_product {ι : Type} (U : Finset ι) (p : ι → ι → Prop) :
    count U U p = ((U ×ˢ U).filter fun x => p x.1 x.2).card := by
  simp only [count,neighbors,card_filter,sum_product]

theorem collisions {ι : Type} (U : Finset ι) (z : ι → ι → ℝ)
    {m : ℕ} (f : Fin (m+1) → (ℂ →ₐ[ℚ] ℂ))
    (pos : 0 < count U U (fun x y => SmallValue (z x y) m)) :
    ∃ i j, i ≠ j ∧ count U U (fun x y => SmallValue (z x y) m) ≤
      (m+1)^2 * count U U (fun x y => f i (z x y) = f j (z x y)) := by
  let V := (univ : Finset (Fin (m+1))).offDiag
  let A := (U ×ˢ U).filter fun p => SmallValue (z p.1 p.2) m
  let B (i : Fin (m+1) × Fin (m+1)) :=
    (U ×ˢ U).filter fun p => f i.1 (z p.1 p.2) = f i.2 (z p.1 p.2)
  have sub : A ⊆ V.biUnion B := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨r,sep⟩ := value_orbit b
    have notinj : ¬ Function.Injective (r ∘ f) := by
      intro inj
      have cap := Fintype.card_le_of_injective _ inj
      simp at cap
    rw [Function.Injective] at notinj
    push Not at notinj
    obtain ⟨i,j,eq,ne⟩ := notinj
    exact mem_biUnion.mpr ⟨(i,j),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,ne⟩,
      mem_filter.mpr ⟨a,sep _ _ eq⟩⟩
  rw [count_product] at pos
  have nv : V.Nonempty := by
    obtain ⟨p,hp⟩ := card_pos.mp pos
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp (sub hp)
    exact ⟨i,hi⟩
  obtain ⟨i,hi,best⟩ := exists_max_image V (fun i => (B i).card) nv
  refine ⟨i.1,i.2,(mem_offDiag.mp hi).2.2,?_⟩
  rw [count_product,count_product]
  have cap : V.card ≤ (m+1)^2 := by
    unfold V
    rw [offDiag_card,card_univ,Fintype.card_fin,pow_two]
    exact Nat.sub_le _ _
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum best).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ cap

#print axioms collisions
end Erdos657.Velocity.Flux
