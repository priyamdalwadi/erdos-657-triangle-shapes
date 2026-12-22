import VFlowFlat

/-!
# Sampling a separated list of embeddings

The same list of embeddings tests all high-degree scalar coordinates.
Every two entries agree on only a small fraction of these coordinates.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

namespace Sampling
open scoped Cardinal

variable {ι K : Type} [Field K] [CharZero K]

theorem moves_or_small (x : ℂ) (m : ℕ) : Moves x m ∨ SmallOrbit x m := by
  let val : (ℂ →ₐ[ℚ] ℂ) → ℂ := fun f => f x
  let R := Set.range val
  let coord : (ℂ →ₐ[ℚ] ℂ) → R := fun f => ⟨val f,f, rfl⟩
  rcases le_total (#(Fin m)) (#R) with low|up
  · left
    obtain ⟨e⟩ : Nonempty (Fin m ↪ R) := low
    choose w hw using fun j => (e j).property
    refine ⟨w,fun i j h => e.injective (Subtype.ext ?_)⟩
    exact (hw i).symm.trans (h.trans (hw j))
  · right
    obtain ⟨e⟩ : Nonempty (R ↪ Fin m) := up
    exact ⟨e ∘ coord,fun _ _ h => congrArg Subtype.val (e.injective h)⟩

theorem moves_or_poly (f : K →ₐ[ℚ] ℂ) (z : K) (m : ℕ) : Moves (f z) m ∨
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ p.natDegree ≤ m ∧ aeval z p = 0 := by
  rcases moves_or_small (f z) m with h|h
  · exact Or.inl h
  obtain ⟨p,nz,deg,val⟩ := orbit_degree (AlgHom.id ℚ ℂ) h
  have inj : Function.Injective f := f.injective
  refine Or.inr ⟨p,nz,deg,inj ?_⟩
  rwa [map_zero,← aeval_algHom_apply]

def agrees (S : Finset ι) (z : ι → K) (f g : K →ₐ[ℚ] ℂ) :=
  S.filter fun i => f (z i) = g (z i)

theorem extend_list (f : K →ₐ[ℚ] ℂ) (S : Finset ι) (z : ι → K)
    {m k t : ℕ} (hm : 0 < m) (size : k*(2*t) ≤ m)
    (h : ∀ i ∈ S, ∀ g : K →ₐ[ℚ] ℂ, Moves (g (z i)) m) (w : Fin t → (K →ₐ[ℚ] ℂ)) :
    ∃ g : K →ₐ[ℚ] ℂ, ∀ j : Fin t, k*(agrees S z g (w j)).card ≤ S.card := by
  let U := (univ : Finset (Fin t)) ×ˢ S
  let X (p : Fin t × ι) := z p.2
  let Y (p : Fin t × ι) := w p.1 (z p.2)
  obtain ⟨g,a⟩ := avoid f U X hm Y (fun p hp => h _ (mem_product.mp hp).2 _)
  have card : U.card = t*S.card := by simp [U]
  rw [card,← mul_assoc] at a
  refine ⟨g,?_⟩
  intro j
  have sub : (agrees S z g (w j)).card ≤ (U.filter fun p => g (X p) = Y p).card := by
    refine card_le_card_of_injOn (fun i => (j,i)) ?_ ?_
    · intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,a⟩,b⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  have step := (Nat.mul_le_mul size sub).trans a
  rw [mul_comm k,mul_assoc] at step
  exact le_of_mul_le_mul_left step (by have := j.isLt; omega)

theorem separated (f : K →ₐ[ℚ] ℂ) (S : Finset ι) (z : ι → K)
    {m k t : ℕ} (hm : 0 < m) (size : k*(2*t) ≤ m)
    (h : ∀ i ∈ S, ∀ g : K →ₐ[ℚ] ℂ, Moves (g (z i)) m) :
    ∃ w : Fin t → (K →ₐ[ℚ] ℂ), ∀ i j, i ≠ j →
      k*(agrees S z (w i) (w j)).card ≤ S.card := by
  induction t with
  | zero => exact ⟨fun _ => f,fun i => Fin.elim0 i⟩
  | succ t ih =>
    have size' : k*(2*t) ≤ m := (Nat.mul_le_mul_left _ (by omega : 2*t ≤ 2*(t+1))).trans size
    obtain ⟨w,b⟩ := ih size'
    obtain ⟨g,a⟩ := extend_list f S z hm size' h w
    refine ⟨Fin.cons g w,?_⟩
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · simpa using a _
    · rename_i i
      simpa [agrees,eq_comm] using a i
    · rename_i i j
      simpa using b i j (fun e => ne (congrArg Fin.succ e))

#print axioms separated
end Sampling
end Erdos657.Velocity.Flux
