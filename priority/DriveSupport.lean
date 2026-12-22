import FluxTest

/-!
# Comparison descent on loads of small support

A class with m ordered edges starts on at most 2m sites.
One comparison update introduces at most four more sites.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


def Localized (H : ι → Vec) (m : ℕ) : Prop :=
  ∃ S : Finset ι, S.card ≤ m ∧ ∀ x, x ∉ S → H x = 0

theorem load_localized (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec) (r : Λ) :
    Localized (load U d X r) (2 * (fiber U d r).card) := by
  let E := fiber U d r
  refine ⟨(E.image Prod.fst) ∪ (E.image Prod.snd),?_,?_⟩
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  intro x hx
  rw [load,Finset.sum_apply]
  refine sum_eq_zero fun p hp => ?_
  have a : x ≠ p.1 := fun h => hx (mem_union_left _ (mem_image.mpr ⟨p,hp,h.symm⟩))
  have b : x ≠ p.2 := fun h => hx (mem_union_right _ (mem_image.mpr ⟨p,hp,h.symm⟩))
  simp [edge,a,b]

theorem row_localized (X : ι → Vec) (p : Test ι) :
    Localized (edge X p.1 - edge X p.2) 4 := by
  refine ⟨{p.1.1,p.1.2,p.2.1,p.2.2},?_,?_⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (by simp)) _)) _)
  intro x hx
  simp only [mem_insert,mem_singleton,not_or] at hx
  simp [edge,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]

theorem Localized.remove (h : Localized H m) (g : Localized G k) (c : ℂ) :
    Localized (H - c • G) (m+k) := by
  obtain ⟨S,hs,a⟩ := h
  obtain ⟨T,ht,b⟩ := g
  refine ⟨S ∪ T,(card_union_le _ _).trans (Nat.add_le_add hs ht),?_⟩
  intro x hx
  obtain ⟨s,t⟩ := not_or.mp (mt mem_union.mpr hx)
  simp [a x s,b x t]

theorem Localized.power_bound (h : Localized H m) (hb : 0 ≤ B)
    (bound : ∀ x ∈ U, energy (H x) ≤ B) :
    power U H ≤ m * B := by
  obtain ⟨S,hs,a⟩ := h
  have inc : U ∩ S ⊆ U := inter_subset_left
  have sz : (U ∩ S).card ≤ m := (card_le_card inter_subset_right).trans hs
  have e : power U H = ∑ x ∈ U ∩ S, energy (H x) := by
    refine (sum_subset inc ?_).symm
    intro x hx h
    have k : x ∉ S := fun v => h (mem_inter.mpr ⟨hx,v⟩)
    simp [a x k,energy]
  rw [e]
  exact (sum_le_card_nsmul _ _ _ fun x h => bound x (inc h)).trans (by
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz) hb)

private theorem edge_energy (hx : Core.Normalized U R X) {p : ι × ι}
    (hp : p ∈ U ×ˢ U) (x : ι) : energy (edge X p x) ≤ 32*R^2 := by
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  obtain ⟨a,b⟩ := hx.2.2.2.2 _ hi
  obtain ⟨c,d⟩ := hx.2.2.2.2 _ hj
  let z : Vec := ((X p.1).2 - (X p.2).2,(X p.1).1 - (X p.2).1)
  have hz : energy z ≤ 8*R^2 := by
    dsimp only [energy,z]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add b d)) 2,
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add a c)) 2]
  have h (y : ι) : energy (if x = y then z else 0) ≤ 8*R^2 := by
    split
    · exact hz
    · simp only [energy,Prod.fst_zero,Prod.snd_zero,norm_zero,zero_pow two_ne_zero,zero_add]; positivity
  refine (energy_sub (if x = p.1 then z else 0) (if x = p.2 then z else 0)).trans ?_
  linarith only [h p.1,h p.2]

theorem row_energy (hx : Core.Normalized U R X) {p : Test ι} (hp : p ∈ comparisons U d) :
    power U (edge X p.1 - edge X p.2) + 1 ≤ 512*R^2 + 1 := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  have b (x) (_ : x ∈ U) : energy ((edge X p.1 - edge X p.2) x) ≤ 128*R^2 := by
    refine (energy_sub _ _).trans ?_
    linarith only [edge_energy hx h₁ x,edge_energy hx h₂ x]
  have h := (row_localized X p).power_bound (by positivity) b
  norm_num at h
  linarith only [h]

#print axioms load_localized
#print axioms row_energy

end Erdos657.Velocity.Flux
