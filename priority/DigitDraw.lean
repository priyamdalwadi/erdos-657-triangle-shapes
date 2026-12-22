import DigitStep

/-!
# Choosing the class-mass thresholds before requesting the families
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

theorem class_schedule (h : ClassInput) (C b M H : ℕ) :
    ∃ (B : ℕ) (m N : ℕ → ℕ) (r n₀ : ℕ),
      Monotone m ∧ (∀ i, 0 < m i) ∧
      (∀ i, 2^(N i)*B*((B+1)*H) ≤ m (i+1)) ∧
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ S ⊆ P, P.card ≤ 40000*S.card → ∀ i < B+1,
    ∃ I : Finset (Finset (Plane K)), I.card ≤ N i ∧
      ∀ p : Prime K, r ≤ characteristic (complexField K) p →
      ∀ u v : ℤᵐ⁰, Active S p u v C M →
      (digits S p u v).card ≤ B ∧
      ∀ A ∈ digits S p u v, S.card ≤ A.card*m i → A ∈ I := by
  obtain ⟨B,hB⟩ := h C b M
  choose! count prime pop run using hB
  let next (n : ℕ) := n + 2^(count n)*B*((B+1)*H)
  let m : ℕ → ℕ := Nat.rec 1 (fun _ n => next n)
  have inc : Monotone m :=
    monotone_nat_of_le_succ fun i => Nat.le_add_right _ _
  have pos (i) : 0 < m i := lt_of_lt_of_le (show 0 < m 0 from Nat.zero_lt_one) (inc (Nat.zero_le i))
  refine ⟨B,m,count ∘ m,(range (B+1)).sup (prime ∘ m),(range (B+1)).sup (pop ∘ m),
    inc,pos,fun _ => Nat.le_add_left _ _,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ S sub size i hi
  have hr : prime (m i) ≤ (range (B+1)).sup (prime ∘ m) := le_sup (f := prime ∘ m) (mem_range.mpr hi)
  have ht : pop (m i) ≤ (range (B+1)).sup (pop ∘ m) := le_sup (f := pop ∘ m) (mem_range.mpr hi)
  obtain ⟨I,hi,hs⟩ := run (m i) (pos i) K hK P (ht.trans hn) hp hd S sub size
  exact ⟨I,hi,fun p h => hs p (hr.trans h)⟩

#print axioms class_schedule

end Erdos657.Lower.LocalSites
