import AtomBound
import LiftFinish

/-!
# A uniform bound for all active primes and the local region theorem
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

open Erdos657.Geometry.Arrays

theorem alphabet : AlphabetInput := by
  intro C b M
  let J := C*40000
  obtain ⟨A,n,marg⟩ := marginal twin C J 20000
  obtain ⟨D,l,first⟩ := first_pin axes J A
  obtain ⟨B,m,pin⟩ := pinning axes hyperbola J M D
  refine ⟨B,0,40000*(n+l+m+1),?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ S sub size p _ r s a
  have hS : n+l+m+1 ≤ S.card := Nat.le_of_mul_le_mul_left (hn.trans size) (by decide)
  have hs := card_pos.mp (show 0 < S.card by omega)
  have prop := sub_proper hp sub
  have dist := sub_distances hd sub size
  have modl := local_models S p
  have hx := marg K S (by omega) prop dist _ _ modl (ultra_mirror p) r M a.1
    (fun h => a.2.2 (Or.inl h))
  have hy := marg K S (by omega) prop dist _ _ modl.swap (ultra_radius p) s M a.2.1
    (fun h => a.2.2 (Or.inr h))
  obtain ⟨F,field,X,Y,rules,eq⟩ := residue_rules hs a.1 a.2.1
  have ex := fun x hx y hy => (eq x hx y hy).1
  have ey := fun x hx y hy => (eq x hx y hy).2
  obtain ⟨u,hu⟩ := large_value hx ex
  obtain ⟨v,hv⟩ := large_value hy ey
  have heavy := first K S (by omega) prop dist F X Y rules u v hu hv
  exact digit_size eq (pin K S (by omega) prop dist F X Y rules
    (spread_values a.1 ex) (spread_values a.2.1 ey) heavy)

theorem regions : RegionInput := regions_of_alphabet alphabet

#print axioms alphabet
#print axioms regions

end Erdos657.Geometry.Residues
