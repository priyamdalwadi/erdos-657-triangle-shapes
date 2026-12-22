import Erdos657.LocalSitesDual
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Int

/-!
# Uniform count of the omitted finite places

There are at most [F : ℚ] primes of the ring of integers of F above each
rational prime. Thus a common characteristic cutoff suffices for the
approximate decoding hypothesis, even as F varies.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites

open Finset NumberField IsDedekindDomain Erdos657.Reduction Erdos657.Shapes

section Counting
variable (F : Type) [Field F] [NumberField F]

abbrev rationalIdeal (q : ℕ) : Ideal ℤ := Ideal.span {(q : ℤ)}

private theorem rational_ne {q : ℕ} (h : q.Prime) : rationalIdeal q ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr h.ne_zero)

private theorem count_above (q : ℕ) [Fact q.Prime] :
    Fintype.card ((rationalIdeal q).primesOver (𝓞 F)) ≤ Module.finrank ℚ F := by
  rw [← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank (rationalIdeal q),
    ← card_univ, card_eq_sum_ones]
  refine sum_le_sum fun p _ => ?_
  let _ : p.val.IsPrime := p.property.1
  exact Nat.mul_pos (p.val.ramificationIdx_pos ℤ) (p.val.inertiaDeg_pos ℤ)

def characteristic (p : HeightOneSpectrum (𝓞 F)) : ℕ := ringChar (𝓞 F ⧸ p.asIdeal)

theorem count_characteristic (q : ℕ) :
    ∃ A : Finset (HeightOneSpectrum (𝓞 F)), A.card ≤ Module.finrank ℚ F ∧
      ∀ p : HeightOneSpectrum (𝓞 F), characteristic F p = q → p ∈ A := by
  classical
  by_cases h : q.Prime
  · let _ : Fact q.Prime := ⟨h⟩
    let toPlace (p : (rationalIdeal q).primesOver (𝓞 F)) : HeightOneSpectrum (𝓞 F) :=
      ⟨p.val,p.property.1,Ideal.ne_bot_of_mem_primesOver (rational_ne h) p.property⟩
    refine ⟨univ.image toPlace, card_image_le.trans ?_, ?_⟩
    · rw [card_univ]
      exact count_above F q
    intro p hp
    have hmem : p.asIdeal ∈ (rationalIdeal q).primesOver (𝓞 F) := by
      rw [← hp, characteristic, Ideal.ringChar_quot]
      exact ⟨p.isPrime,Int.liesOver_span_absNorm _⟩
    exact mem_image.mpr ⟨⟨_,hmem⟩,mem_univ _,HeightOneSpectrum.ext rfl⟩
  · refine ⟨∅,by simp,?_⟩
    intro p hp
    let _ : NeZero p.asIdeal := ⟨p.ne_bot⟩
    rw [← hp, characteristic, Ideal.ringChar_quot] at h
    exact (h (Nat.absNorm_under_prime p.asIdeal)).elim

theorem below_cutoff (r : ℕ) :
    ∃ A : Finset (HeightOneSpectrum (𝓞 F)), A.card ≤ r * Module.finrank ℚ F ∧
      ∀ p ∉ A, r ≤ characteristic F p := by
  classical
  choose B hb hmem using count_characteristic F
  refine ⟨(range r).biUnion B, ?_, ?_⟩
  · exact card_biUnion_le.trans ((sum_le_sum fun q _ => hb q).trans
      (by rw [sum_const,smul_eq_mul,card_range]))
  intro p hp
  exact le_of_not_gt fun h => hp (mem_biUnion.mpr
    ⟨characteristic F p, mem_range.mpr h, hmem _ _ rfl⟩)

end Counting

open scoped Classical in
/-- Simultaneous ball covering only at places of sufficiently large residue
characteristic. No bound on the number of such places is needed. -/
def HighCoverInput : Prop :=
  ∀ C b : ℕ, ∃ M r n₀ : ℕ, 0 < M ∧
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∃ mark : Plane K → Fin M, ∃ E ⊆ P, E.card * 10000 ≤ P.card ∧
      ∀ x ∈ P, x ∉ E → ∀ p : Prime K, r ≤ characteristic (complexField K) p →
        (P.filter fun z => ¬ covered P mark p x z).card * 4000 ≤ P.card

theorem cover_of_high (high : HighCoverInput) : CoverInput := by
  intro C b
  obtain ⟨M,r,n,hM,h⟩ := high C b
  refine ⟨M,r*(2*b),n,hM,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  obtain ⟨mark,E,hE,small,hcov⟩ := h K hK P hn hp hd
  obtain ⟨A,hA,hr⟩ := below_cutoff (complexField K) r
  exact ⟨⟨mark,E,hE,small,A,fun x hx he p hpa => hcov x hx he p (hr p hpa)⟩,
    hA.trans (Nat.mul_le_mul_left _ (complexField_degree hK).2)⟩

theorem place_of_high (high : HighCoverInput) (dual : DualInput) : PlaceInput :=
  place_of_dual (cover_of_high high) dual

end Erdos657.Lower.LocalSites
