import FlexResidual
import FlexNear

/-!
# A single-prime representation suffices for the local argument

Neither the list of primes nor the number of different maps is bounded.
The packing theorem constructs common approximate sets for all of them.
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {E : Finset (PairSite K)} {C N : ℕ} {R ε ρ : ℝ}

def LiftInput : Prop :=
  ∀ C b M : ℕ, ∃ R μ : ℝ, 0 < μ ∧ ∃ r n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ S ⊆ P, P.card ≤ 40000*S.card →
      ∀ p : Prime K, r ≤ characteristic (complexField K) p →
      ∀ u v : ℤᵐ⁰, Active S p u v C M →
      ∃ X : Plane K → Vec, Admissible S R X ∧ Spaced S μ X ∧
        ∀ x ∈ S, digitClass S p u v x = block S X x

theorem digit_bound [NumberField (complexField K)] {p : Prime K} {u v : ℤᵐ⁰}
    {X : Plane K → Vec} (eq : ∀ x ∈ U, digitClass U p u v x = block U X x) :
    (digits U p u v).card ≤ (U.image X).card := by
  let A (z : Vec) := U.filter fun y => X y = z
  refine (card_le_card ?_).trans (card_image_le (s := U.image X) (f := A))
  intro T ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  rw [eq x hx]
  exact mem_image.mpr ⟨_,mem_image_of_mem X hx,rfl⟩

theorem near_of_lift (lift : LiftInput) : ApproxClassInput := by
  intro C b M
  obtain ⟨R,μ,hμ,r,n,realize⟩ := lift C b M
  obtain ⟨B,count⟩ := separated_values R μ hμ
  refine ⟨B,?_⟩
  intro H J hH hJ
  obtain ⟨N,m,cover⟩ := array_near array_packing (C*40000) H J R μ hH hJ hμ
  refine ⟨N,r,n+40000*m,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ S sub size
  have hs : Proper S := fun x hx y hy z hz => hp _ (sub hx) _ (sub hy) _ (sub hz)
  have sd : (distances S).card ≤ C*40000*S.card := by
    rw [mul_assoc]
    refine le_trans (card_le_card ?_) (hd.trans (Nat.mul_le_mul_left _ size))
    intro a ha
    obtain ⟨hne,h⟩ := mem_erase.mp ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨hne,mem_image.mpr ⟨e,mem_product.mpr
      ⟨sub (mem_product.mp he).1,sub (mem_product.mp he).2⟩,rfl⟩⟩
  obtain ⟨I,hi,test⟩ := cover K S (by omega) hs sd
  refine ⟨I,hi,?_⟩
  intro p hr u v active
  obtain ⟨X,ha,sep,eq⟩ := realize K hK P (by omega) hp hd S sub size p hr u v active
  refine ⟨(digit_bound eq).trans (count K S X ha.1 sep),?_⟩
  intro A hA
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
  rw [eq x hx]
  exact test X ha sep x hx

theorem regions_of_lift (h : LiftInput) : RegionInput :=
  regions_of_classes (classes_of_near (near_of_lift h))

#print axioms near_of_lift
#print axioms regions_of_lift
end Erdos657.Geometry.Arrays
