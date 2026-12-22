import BranchStep

/-!
# Uniform budgets for a finite sequence of refinements

Choose the single-step bounds at every positive precision first.
The next precision absorbs the branching bound at the current step.
Only the characteristic and population thresholds depend on the
requested number of steps.
-/
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical

theorem step_budget (h : StepInput) (C b : ℕ) :
    ∃ H B d : ℕ → ℕ, H 0 = 10000 ∧ (∀ i, H (i+1) = 2 * H i * (B i + 1)) ∧
    ∀ L : ℕ, ∃ r n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ i < L, ∀ S ⊆ P, P.card ≤ 20000*S.card →
    ∃ E ⊆ P, E.card * (2*H i) ≤ P.card ∧ ∃ I : Finset (Finset (Plane K)), I.card ≤ B i ∧
      ∀ p : Prime K, r ≤ characteristic (complexField K) p → Step P S E I p C (d i) := by
  choose! bound depth prime size hs using fun k : ℕ => h C b (2 * max 1 k) (by omega)
  let H : ℕ → ℕ := Nat.rec 10000 (fun _ k => 2 * k * (bound k + 1))
  have hnext (i : ℕ) : H (i+1) = 2 * H i * (bound (H i) + 1) := rfl
  have hpos (i : ℕ) : 0 < H i := by
    induction i with
    | zero => exact show 0 < 10000 by decide
    | succ i ih =>
      rw [hnext]
      positivity
  refine ⟨H, fun i => bound (H i), fun i => depth (H i), rfl, hnext, ?_⟩
  intro L
  refine ⟨(range L).sup (fun i => prime (H i)), (range L).sup (fun i => size (H i)), ?_⟩
  intro K hK P hn hp hd _hfield i hi S hS hlarge
  have hn' : size (H i) ≤ P.card :=
    (le_sup (f := fun i => size (H i)) (mem_range.mpr hi)).trans hn
  obtain ⟨E,hE,hc,I,hI,ht⟩ := hs (H i) K hK P hn' hp hd S hS hlarge
  rw [max_eq_right (hpos i)] at hc
  refine ⟨E,hE,hc,I,hI,?_⟩
  intro p hr
  exact ht p ((le_sup (f := fun i => prime (H i)) (mem_range.mpr hi)).trans hr)

end Erdos657.Lower.LocalSites
