import LiftCode
import LiftAction
import FlexLift

/-!
# Individual realization of a bounded digit partition
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {E : Finset (PairSite K)} {C N : ℕ} {R ε ρ : ℝ}

variable {M B : ℕ} {μ : ℝ}

def TableAt (B r : ℕ) (μ : ℝ) :=
  ∀ (F : Type) [Field F] [Finite F], r ≤ ringChar F →
  ∀ T : Finset F, T.card ≤ B → ∃ φ : F → ℂ, (∀ a ∈ T, ‖φ a‖ ≤ 1) ∧
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → μ ≤ ‖φ a - φ b‖) ∧ Products (· ∈ T) φ

def AlphabetInput : Prop :=
  ∀ C b M : ℕ, ∃ B r n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ S ⊆ P, P.card ≤ 40000*S.card →
      ∀ p : Prime K, r ≤ characteristic (complexField K) p →
      ∀ u v : ℤᵐ⁰, Active S p u v C M → (digits S p u v).card ≤ B

theorem phi_eq {F : Type} {T : Finset F} {φ : F → ℂ} {a b : F}
    (hμ : 0 < μ) (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → μ ≤ ‖φ a-φ b‖)
    (ha : a ∈ T) (hb : b ∈ T) : φ a = φ b ↔ a = b := by
  refine ⟨fun e => ?_,congrArg _⟩
  by_contra n
  have pos := hμ.trans_le (h _ ha _ hb n)
  rw [e,sub_self,norm_zero] at pos
  exact lt_irrefl _ pos

set_option maxHeartbeats 1200000 in
theorem realize_digits (M : ℕ) (hμ : 0 < μ) {r : ℕ} (table : TableAt (2*B) r μ) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ K : Subfield ℝ, ∀ [NumberField (complexField K)]
    (U : Finset (Plane K)), U.Nonempty → ∀ p : Prime K, r ≤ characteristic (complexField K) p →
    ∀ (C : ℕ) (u v : ℤᵐ⁰), Active U p u v C M → (digits U p u v).card ≤ B →
    ∃ X : Plane K → Vec, Admissible U R X ∧ Spaced U δ X ∧
      ∀ x ∈ U, digitClass U p u v x = block U X x := by
  obtain ⟨R,δ,hδ,normalize⟩ := lift_normalize M μ hμ
  refine ⟨R,δ,hδ,?_⟩
  intro K _ U hu p hr C u v act count
  obtain ⟨Z,W,c,d,unit,sc,levels⟩ := scaled_coordinates act hu
  obtain ⟨F,hF,hfin,hp,π,zero,ops⟩ := lift_residue p
  let _ : Field F := hF
  let _ : Finite F := hfin
  have red : ReductionMap p π := ⟨zero,ops⟩
  have e (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      (π (Z x) = π (Z y) ↔ radius p (x-y) < u) ∧
      (π (W x) = π (W y) ↔ (radius p ∘ mirror) (x-y) < v) :=
    ⟨(red.eq (unit x hx).1 (unit y hy).1).trans (levels x y).1,
     (red.eq (unit x hx).2 (unit y hy).2).trans (levels x y).2⟩
  let T := U.image (π ∘ Z) ∪ U.image (π ∘ W)
  have size : T.card ≤ 2*B := digit_scalar_count act count (π ∘ Z) (π ∘ W) e
  obtain ⟨φ,bd,sep,prod⟩ := table F (hr.trans hp) T size
  let Y (x : Plane K) : Vec := (φ (π (Z x)),φ (π (W x)))
  have z (x) (hx : x ∈ U) : π (Z x) ∈ T := mem_union_left _
    (mem_image_of_mem (π ∘ Z) hx)
  have w (x) (hx : x ∈ U) : π (W x) ∈ T := mem_union_right _
    (mem_image_of_mem (π ∘ W) hx)
  have eq (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      ((Y x).1 = (Y y).1 ↔ radius p (x-y) < u) ∧
      ((Y x).2 = (Y y).2 ↔ (radius p ∘ mirror) (x-y) < v) :=
    ⟨(phi_eq hμ sep (z x hx) (z y hy)).trans (e x hx y hy).1,
     (phi_eq hμ sep (w x hx) (w y hy)).trans (e x hx y hy).2⟩
  have many (x) (hx : x ∈ U) :
      U.card ≤ (U.filter fun y => (Y x).1 ≠ (Y y).1).card * M ∧
      U.card ≤ (U.filter fun y => (Y x).2 ≠ (Y y).2).card * M := by
    constructor
    · refine (act.1.2.2 _ hx).trans (Nat.mul_le_mul_right _ (card_le_card ?_))
      intro y hy
      obtain ⟨hy,h⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,fun he => (not_lt.mpr h.ge) ((eq y hy x hx).1.mp he.symm)⟩
    refine (act.2.1.2.2 _ hx).trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,fun he => (not_lt.mpr h.ge) ((eq y hy x hx).2.mp he.symm)⟩
  obtain ⟨X,l,m,hl,hm,norm,sp,diff⟩ := normalize K U hu Y
    (fun x hx => ⟨bd _ (z x hx),bd _ (w x hx)⟩)
    (fun x hx y hy => ⟨fun n => sep _ (z x hx) _ (z y hy) (mt (congrArg φ) n),
      fun n => sep _ (w x hx) _ (w y hy) (mt (congrArg φ) n)⟩) many

  have adm : Admissible U R X := finite_action (Z := Z) (W := W) (l := l) (m := m)
    (red.composed prod) (fun x hx => ⟨⟨(unit x hx).1,z x hx⟩,⟨(unit x hx).2,w x hx⟩⟩)
    sc norm diff
  refine ⟨X,adm,sp,?_⟩
  intro x hx
  ext y
  simp only [digitClass,block,mem_filter]
  refine and_congr_right fun hy => ?_
  have ex : X y = X x ↔ (Y y).1 = (Y x).1 ∧ (Y y).2 = (Y x).2 := by
    rw [Prod.ext_iff,← sub_eq_zero,← sub_eq_zero (a := (X y).2)]
    rw [(diff y hy x hx).1,(diff y hy x hx).2]
    simp only [mul_eq_zero,hl,hm,false_or,sub_eq_zero]
  exact (and_congr (eq y hy x hx).1 (eq y hy x hx).2).symm.trans ex.symm

#print axioms realize_digits

end Erdos657.Geometry.Arrays
