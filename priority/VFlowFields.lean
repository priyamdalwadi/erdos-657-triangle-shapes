import VFlowPins

/-!
# Individual scalar degrees and bounded joins of coefficient fields
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical


def Cost (K : IntermediateField ℚ ℝ) (b : ℕ) : Prop :=
  FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ b

def SmallValue (x : ℝ) (b : ℕ) : Prop :=
  ∃ K : IntermediateField ℚ ℝ, Cost K b ∧ x ∈ K

variable {a b d : ℕ} {x y z t : ℝ} {K L : IntermediateField ℚ ℝ}

theorem Cost.join (p : Cost K a) (q : Cost L b) : Cost (K ⊔ L) (a*b) := by
  let := p.1
  let := q.1
  exact ⟨IntermediateField.finiteDimensional_sup K L,
    (IntermediateField.finrank_sup_le K L).trans (Nat.mul_le_mul p.2 q.2)⟩

theorem memJoinLeft (L : IntermediateField ℚ ℝ) (h : x ∈ K) : x ∈ K ⊔ L :=
  (le_sup_left : K ≤ K ⊔ L) h

theorem memJoinRight (K : IntermediateField ℚ ℝ) (h : x ∈ L) : x ∈ K ⊔ L :=
  (le_sup_right : L ≤ K ⊔ L) h

theorem SmallValue.div (u : SmallValue x a) (v : SmallValue y b) :
    SmallValue (x / y) (a*b) := by
  obtain ⟨K,k,hx⟩ := u
  obtain ⟨L,l,hy⟩ := v
  exact ⟨_,k.join l,(K ⊔ L).div_mem (memJoinLeft _ hx) (memJoinRight _ hy)⟩

theorem join_four (u : SmallValue x a) (v : SmallValue y a)
    (w : SmallValue z a) (r : SmallValue t a) :
    ∃ K, Cost K (a^4) ∧ x ∈ K ∧ y ∈ K ∧ z ∈ K ∧ t ∈ K := by
  obtain ⟨K,k,hx⟩ := u
  obtain ⟨L,l,hy⟩ := v
  obtain ⟨M,m,hz⟩ := w
  obtain ⟨N,n,ht⟩ := r
  rw [show a^4 = (a*a)*(a*a) by ring]
  exact ⟨_,(k.join l).join (m.join n),memJoinLeft _ (memJoinLeft _ hx),memJoinLeft _ (memJoinRight _ hy),
    memJoinRight _ (memJoinLeft _ hz),memJoinRight _ (memJoinRight _ ht)⟩

theorem Cost.solve (k : Cost K b) (p : K[X]) (h : p ≠ 0) (deg : p.natDegree ≤ d)
    (root : aeval x p = 0) : SmallValue x (b*d) := by
  let L := IntermediateField.adjoin K ({x} : Set ℝ)
  have hx : IsIntegral K x := isAlgebraic_iff_isIntegral.mp ⟨p,h,root⟩
  let := k.1
  have fin : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hx
  have bound : Module.finrank K L ≤ d := by
    unfold L
    rw [IntermediateField.adjoin.finrank hx]
    exact (natDegree_le_of_dvd (minpoly.dvd K x root) h).trans deg
  have full : FiniteDimensional ℚ L := Module.Finite.trans (R := ℚ) (A := K) (M := L)
  have bnd : Module.finrank ℚ L ≤ b*d :=
    (Module.finrank_mul_finrank ℚ K L).symm.le.trans (Nat.mul_le_mul k.2 bound)
  exact ⟨L.restrictScalars ℚ,⟨full,bnd⟩,IntermediateField.mem_adjoin_simple_self K x⟩

theorem SmallValue.poly (v : SmallValue x b) :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ p.natDegree ≤ b ∧ aeval x p = 0 := by
  obtain ⟨K,⟨fin,cap⟩,mem⟩ := v
  let z : K := ⟨x,mem⟩
  have hz : IsIntegral ℚ z := IsIntegral.of_finite ℚ z
  refine ⟨minpoly ℚ z,minpoly.ne_zero hz,?_,?_⟩
  · rw [← IntermediateField.adjoin.finrank hz]
    exact (IntermediateField.finrank_le_of_le_right
      (show IntermediateField.adjoin ℚ ({z} : Set K) ≤ ⊤ from le_top)).trans
      (by rw [IntermediateField.finrank_top']; exact cap)
  change aeval (K.val z) (minpoly ℚ z) = 0
  rw [aeval_algHom_apply,minpoly.aeval,map_zero]

theorem small_of_poly (p : Polynomial ℚ) (h : p ≠ 0) (deg : p.natDegree ≤ b)
    (root : aeval x p = 0) : SmallValue x b := by
  have hx : IsIntegral ℚ x := isAlgebraic_iff_isIntegral.mp ⟨p,h,root⟩
  refine ⟨IntermediateField.adjoin ℚ ({x} : Set ℝ),
    ⟨IntermediateField.adjoin.finiteDimensional hx,?_⟩,IntermediateField.mem_adjoin_simple_self _ _⟩
  rw [IntermediateField.adjoin.finrank hx]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ x root) h).trans deg

#print axioms Cost.solve
#print axioms SmallValue.poly
end Erdos657.Velocity.Flux
