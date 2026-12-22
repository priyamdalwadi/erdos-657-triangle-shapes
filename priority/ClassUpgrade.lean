import ClassGroup
import ClassSeparate
import ClassPartners

/-!
# Approximate descriptions suffice for exact simultaneous classes
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

variable {B H M : ℕ}

def ApproxClassInput : Prop :=
  ∀ C b M : ℕ, ∃ B : ℕ, ∀ H J : ℕ, 0 < H → 0 < J → ∃ N r n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ S ⊆ P, P.card ≤ 40000*S.card →
    ∃ I : Finset (Finset (Plane K)), I.card ≤ N ∧
      ∀ p : Prime K, r ≤ characteristic (complexField K) p →
      ∀ u v : ℤᵐ⁰, Active S p u v C M →
      (digits S p u v).card ≤ B ∧
      ∀ A ∈ digits S p u v, S.card ≤ A.card*H →
        ∃ U ∈ I, NearBlock S (2*H) J A U

variable [NumberField (complexField K)] {p : Prime K} {u v : ℤᵐ⁰}
  {S A : Finset (Plane K)} {I : Finset (Finset (Plane K))}

theorem upgrade (a : Active S p u v C M)
    (ha : A ∈ digits S p u v) (count : (digits S p u v).card ≤ B)
    (hn : 0 < S.card) (big : S.card ≤ A.card*H)
    (c : ℕ) (test : ∀ T ∈ digits S p u v, S.card ≤ T.card*(H+M*B) →
      ∃ U ∈ I, NearBlock S (2*(H+M*B)) (2*testCost c (2*(H+M*B))) T U) :
    A ∈ setsOf S c (2*(H+M*B)) I := by
  obtain ⟨⟨D,hd,bd,d⟩,⟨E,he,be,e⟩⟩ :=
    class_partners a ha count (Nat.pos_of_mul_pos_right (hn.trans_le big))
  obtain ⟨U,hu,hu'⟩ := test A ha (big.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
  obtain ⟨V,hv,hv'⟩ := test D hd (bd.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
  obtain ⟨W,hw,hw'⟩ := test E he (be.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
  have sub := digit_subset ha
  refine mem_biUnion.mpr ⟨(U,V,W),mem_product.mpr ⟨hu,mem_product.mpr ⟨hv,hw⟩⟩,
    mem_filter.mpr ⟨mem_powerset.mpr sub,?_,sub,?_⟩⟩
  · intro T ht
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨hu'.1,hu'.2.1⟩
    · exact ⟨hv'.1,hv'.2.1⟩
    exact ⟨hw'.1,hw'.2.1⟩
  intro x hx y hy h
  obtain ⟨T,ht,sep⟩ := class_separate a ha hd he d e hx hy h
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨U,by simp,overlap_one hu' sep⟩
  · exact ⟨V,by simp,overlap_one hv' sep⟩
  exact ⟨W,by simp,overlap_one hw' sep⟩

theorem classes_of_near (h : ApproxClassInput) : ClassInput := by
  intro C b M
  obtain ⟨B,all⟩ := h C b M
  refine ⟨B,?_⟩
  intro H hH
  let c := C*40000+1
  let l := 2*(H+M*B)
  have hc : 0 < c := Nat.succ_pos _
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨N,r,n,near⟩ := all (H+M*B) (2*testCost c l) (by positivity)
    (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hc 3))
      (pow_pos (pow_pos hl 3) 2)))
  refine ⟨N^3*2^(2*(c^3)*(l^3)),r,n+1,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ S sub size
  have pos : 0 < S.card := by omega
  have count : (allLabels P).card ≤ c*S.card := by
    rw [allLabels,show c = C*40000+1 from rfl,add_mul,one_mul,mul_assoc]
    exact (card_insert_le _ _).trans (Nat.add_le_add
      (hd.trans (Nat.mul_le_mul_left _ size)) pos)
  obtain ⟨I,hi,good⟩ := near K hK P (by omega) hp hd S sub size
  refine ⟨setsOf S c l I,setsOf_bound hp sub pos count hl hi,?_⟩
  intro p hchar u v a
  obtain ⟨n,test⟩ := good p hchar u v a
  exact ⟨n,fun _ ha big => upgrade a ha n pos big c test⟩

#print axioms upgrade
#print axioms classes_of_near
end Erdos657.Lower.LocalSites
