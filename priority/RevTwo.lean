import RevSpin

/-!
# Counting motions in either target orientation

The two-rich incidence bound applies to a common target twist. Translation
motions in the first chart have multiplier -1 in the second chart.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Nr Nr.Sw Nr.Sw.Mt Nr.Dv Nr.DG Nr.Cr Nr.Cr.Tr
open scoped Classical ComplexConjugate

variable {P : Finset ℂ} {D : Finset ℝ} {L : Finset (ℂ × ℂ)} {n C W m k : ℕ}
  {F : Finset MC}

private def twistNeg (g : MC) : MC := (-g.1,-g.2)

private theorem twistNeg_injective : Function.Injective twistNeg := by
  intro g h e
  exact Prod.ext (neg_injective (congrArg Prod.fst e : -g.1 = -h.1))
    (neg_injective (congrArg Prod.snd e : -g.2 = -h.2))

theorem twisted_two_rich {τ : ℂ → ℂ} (twist : Sl.Tw τ) (p : Dt P D n C) (reg : RB P m) (thin : Th P m) (hm : 3 ≤ m)
    (sub : L ⊆ P ×ˢ P) (clean : ∀ z ∈ L, z ∉ omitted P m) (size : L.card ≤ (2*m)^2)
    (u : ∀ g ∈ F, UN g) (h : ∀ g ∈ F, 2 ≤ (Sl.Ht τ L g).card) :
    F.card ≤ 2*1016868*L.card*(2*m) := by
  have s : Iw P := fun x hx r => (p.d.pI hx r).trans (by decide)
  let A := F.filter fun g => g.1 ≠ 1
  let B := F.filter fun g => g.1 = 1
  have ha := LA.si (F := A) twist s thin sub (light_affine reg sub clean) hm
    le_rfl size (le_refl 2) (by omega)
    (fun g hg => u g (mem_filter.mp hg).1)
    (fun _ hg => (mem_filter.mp hg).2)
    (fun g hg => h g (mem_filter.mp hg).1)
  have hb : (B.image twistNeg).card * 2^2 ≤ 1016868*L.card*(2*m) := by
    refine LA.si twist.neg s thin sub (light_affine reg sub clean) hm
      le_rfl size (le_refl 2) (by omega) ?_ ?_ ?_
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      change ‖-g.1‖ = 1
      rw [norm_neg]
      exact u g (mem_filter.mp hg).1
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      have he : g.1 = 1 := (mem_filter.mp hg).2
      change -g.1 ≠ 1
      rw [he]
      norm_num
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      refine (h g (mem_filter.mp hg).1).trans (card_le_card ?_)
      intro z hz
      obtain ⟨hL,e⟩ := mem_filter.mp hz
      change g.1*z.1+g.2 = τ z.2 at e
      refine mem_filter.mpr ⟨hL,?_⟩
      change -g.1*z.1+ -g.2 = -(τ z.2)
      linear_combination -e
  rw [card_image_of_injective _ twistNeg_injective] at hb
  have hf : F.card ≤ A.card+B.card := by
    have cov : F ⊆ A ∪ B := by
      intro g hg
      simp only [A,B,mem_union,mem_filter,hg,true_and]
      exact ne_or_eq _ _
    exact (card_le_card cov).trans (card_union_le _ _)
  linarith only [ha,hb,hf,Nat.zero_le A.card,Nat.zero_le B.card]

end Erdos657.Geometry
