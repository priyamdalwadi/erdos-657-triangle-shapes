import Erdos657.Units
import Erdos657.Records
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Complex displacements over a real number field

For a real coordinate field K we use the concrete subfield K(i) of ℂ. An
integral ratio and equal logarithmic bins at all embeddings put two nonzero
displacements in a class whose size is bounded in terms of [K : ℚ] alone.
-/

noncomputable section
namespace Erdos657.Lower

open IntermediateField Polynomial Module Erdos657.Reduction

variable {K : Subfield ℝ} {b : ℕ}

local instance complexScalars (K : Subfield ℝ) : Algebra K ℂ :=
  (Complex.ofRealHom.comp K.subtype).toAlgebra

/-- Adjoin the usual imaginary unit to the real coordinate field. -/
def complexField (K : Subfield ℝ) : Subfield ℂ := K⟮Complex.I⟯.toSubfield

theorem complexField_degree (hK : DegreeAtMost K b) :
    Module.Finite ℚ (complexField K) ∧ finrank ℚ (complexField K) ≤ 2 * b := by
  have hm := monic_X_pow_add_C (1 : K) (by decide : (2 : ℕ) ≠ 0)
  have he : aeval Complex.I (X ^ 2 + C (1 : K)) = 0 := by simp [Complex.I_sq]
  have hi : IsIntegral K Complex.I := ⟨_, hm, he⟩
  have : Module.Finite ℚ K := hK.1
  have : FiniteDimensional K K⟮Complex.I⟯ := adjoin.finiteDimensional hi
  have h₂ : finrank K K⟮Complex.I⟯ ≤ 2 := by
    rw [adjoin.finrank hi]
    exact (natDegree_le_natDegree (minpoly.min K Complex.I hm he)).trans_eq
      natDegree_X_pow_add_C
  change Module.Finite ℚ K⟮Complex.I⟯ ∧ finrank ℚ K⟮Complex.I⟯ ≤ 2 * b
  refine ⟨Module.Finite.trans K K⟮Complex.I⟯, ?_⟩
  rw [← finrank_mul_finrank ℚ K K⟮Complex.I⟯, mul_comm]
  exact Nat.mul_le_mul h₂ hK.2

theorem complexField_numberField (hK : DegreeAtMost K b) : NumberField (complexField K) where
  to_charZero := inferInstance
  to_finiteDimensional := (complexField_degree hK).1

/-- The displacement (x,y) represented by x + iy in K(i). -/
def complexCode (v : Plane K) : complexField K :=
  ⟨⟨v.1.val, v.2.val⟩, by
    have eq : (⟨v.1.val, v.2.val⟩ : ℂ) =
        algebraMap K ℂ v.1 + algebraMap K ℂ v.2 * Complex.I :=
      (Complex.re_add_im ⟨v.1.val, v.2.val⟩).symm
    rw [eq]
    exact K⟮Complex.I⟯.add_mem (K⟮Complex.I⟯.algebraMap_mem _)
      (K⟮Complex.I⟯.mul_mem (K⟮Complex.I⟯.algebraMap_mem _) (mem_adjoin_simple_self K _))⟩

theorem complexCode_injective : Function.Injective (complexCode (K := K)) := by
  intro x y h
  have he := congrArg Subtype.val h
  exact Prod.ext (Subtype.ext (congrArg Complex.re he)) (Subtype.ext (congrArg Complex.im he))

@[simp] theorem complexCode_zero : complexCode (0 : Plane K) = 0 := rfl

theorem complexCode_ne_zero {v : Plane K} (hv : v ≠ 0) : complexCode v ≠ 0 :=
  complexCode_injective.ne hv

theorem complexCode_sub (x y : Plane K) :
    complexCode (x - y) = complexCode x - complexCode y := rfl

theorem complexCode_sq (x : Plane K) : ‖(complexCode x).val‖ ^ 2 = (Heron.sq x).val := by
  rw [Complex.sq_norm]
  simp [complexCode, Complex.normSq_apply, Heron.sq, sq]

/-- Existential form of the construction, with the actual complex coordinates. -/
theorem exists_complex_code (hK : DegreeAtMost K b) :
    ∃ F : Subfield ℂ, NumberField F ∧ finrank ℚ F ≤ 2 * b ∧
      ∃ code : Plane K → F, Function.Injective code ∧
        (∀ v, v ≠ 0 → code v ≠ 0) ∧ ∀ v, (code v).val = ⟨v.1.val, v.2.val⟩ :=
  ⟨complexField K, complexField_numberField hK, (complexField_degree hK).2,
    complexCode, complexCode_injective, fun _ hv => complexCode_ne_zero hv, fun _ => rfl⟩

/-- A finite class of displacements with the same infinite records and integral
pairwise ratios is bounded by the uniform list for fields of degree at most 2b. -/
theorem card_complex_record (hK : DegreeAtMost K b) (S : Finset (Plane K))
    (hn : ∀ x ∈ S, x ≠ 0)
    (hi : ∀ x ∈ S, ∀ y ∈ S, IsIntegral ℤ (complexCode x / complexCode y))
    (hbin : ∀ x ∈ S, ∀ y ∈ S, ∀ σ : complexField K →+* ℂ,
      ⌊Real.log ‖σ (complexCode x)‖⌋ = ⌊Real.log ‖σ (complexCode y)‖⌋) :
    S.card ≤ (integralCandidates (2*b) 3).card := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  let : NumberField (complexField K) := complexField_numberField hK
  rw [← Finset.card_image_of_injective S complexCode_injective]
  apply card_of_integral_ratios (complexField_degree hK).2 _ (complexCode_ne_zero (hn y hy))
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact complexCode_ne_zero (hn x hx)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hi x hx y hy
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hbin x hx y hy

/-- First gaps of sampled triples automatically satisfy the nonzero condition. -/
theorem card_complex_gap_class (hK : DegreeAtMost K b) {P S : Finset (Plane K)}
    (hs : S ⊆ firstGaps P)
    (hi : ∀ x ∈ S, ∀ y ∈ S, IsIntegral ℤ (complexCode x / complexCode y))
    (hbin : ∀ x ∈ S, ∀ y ∈ S, ∀ σ : complexField K →+* ℂ,
      ⌊Real.log ‖σ (complexCode x)‖⌋ = ⌊Real.log ‖σ (complexCode y)‖⌋) :
    S.card ≤ (integralCandidates (2*b) 3).card := by
  refine card_complex_record hK S ?_ hi hbin
  intro x hx
  obtain ⟨⟨u,v⟩, h, rfl⟩ := Finset.mem_image.mp (hs hx)
  exact sub_ne_zero.mpr (Finset.mem_offDiag.mp h).2.2.symm

end Erdos657.Lower
