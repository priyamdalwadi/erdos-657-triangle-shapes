import LiftTableUniform

/-!
# Lifting bounded tables in sufficiently large characteristic

Encode the given set in a fixed nonempty alphabet. Padding the unused
positions permits the same characteristic and separation bounds to
work for every smaller table, including the empty table.
-/
noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset
open scoped Classical

theorem lift_table (B : ℕ) :
    ∃ r : ℕ, ∃ μ : ℝ, 0 < μ ∧
    ∀ (F : Type) [Field F] [Finite F], r ≤ ringChar F →
    ∀ T : Finset F, T.card ≤ B →
    ∃ φ : F → ℂ, (∀ a ∈ T, ‖φ a‖ ≤ 1) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → μ ≤ ‖φ a - φ b‖) ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, ∀ e ∈ T, ∀ f ∈ T, ∀ g ∈ T, ∀ h ∈ T,
        (a-b)*(c-d) = (e-f)*(g-h) →
        (φ a-φ b)*(φ c-φ d) = (φ e-φ f)*(φ g-φ h)) := by
  obtain ⟨r,μ,hμ,H⟩ := Table.uniform (Fin (B+1))
  refine ⟨r,μ,hμ,?_⟩
  intro F fld fin hchar T hT
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (Fin (B+1)) by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hT.trans (Nat.le_succ _))
  let code : F → Fin (B+1) := Function.extend (Subtype.val : T → F) u (fun _ => 0)
  let x : Fin (B+1) → F := Function.extend u (Subtype.val : T → F) (fun _ => 0)
  have e (a : F) (ha : a ∈ T) : x (code a) = a := by
    have hc : code a = u ⟨a,ha⟩ :=
      Subtype.val_injective.extend_apply u (fun _ => 0) (⟨a,ha⟩ : T)
    rw [hc]
    exact u.injective.extend_apply _ _ _
  obtain ⟨y,bd,sep,rel⟩ := H F hchar x
  refine ⟨fun a => y (code a), fun a _ => bd _, ?_, ?_⟩
  · intro a ha b hb hne
    exact sep _ _ (by rwa [e a ha,e b hb])
  intro a ha b hb c hc d hd p hp q hq s hs t ht eq
  apply rel (code a) (code b) (code c) (code d) (code p) (code q) (code s) (code t)
  rwa [Table.Relations,e a ha,e b hb,e c hc,e d hd,e p hp,e q hq,e s hs,e t ht]

#print axioms lift_table

end Erdos657.Geometry.Arrays
