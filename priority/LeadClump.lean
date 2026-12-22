import BranchAnchor

/-!
# A frequent exterior radius and reflection of a configuration

A pinned bin on nonzero displacements gives a single radius.
An exterior site's radius to the pin is its radius to every site of
the terminal population. Reflection exchanges the two coordinates
while preserving properness and the set of squared distances.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

theorem lead_clump (C b H : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ p : Prime K, ∀ T ⊆ P, ∀ o ∈ T, ∀ A ⊆ P, P.card < A.card * H →
      (∀ x ∈ A, ∀ y ∈ T, radius p (x-y) = radius p (x-o)) →
      (∀ x ∈ A, 0 < radius p (x-o)) →
      ∃ x ∈ A, P.card ≤
        (P.filter fun z => ∀ y ∈ T, radius p (z-y) = radius p (x-o)).card * J := by
  have dual := dual_of_crossed (crossed_of_sparse (sparse_of_incidence Geometry.small_incidence))
  obtain ⟨J,n,h⟩ := pin_of_dual dual C b H
  refine ⟨J,n,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ p T ht o ho A ha big same pos
  obtain ⟨d,hd⟩ := (h K hK P hn hp hd).2 p o (ht ho) A ha big
  let S := A.filter fun x => finiteBin p (o-x) = d
  have hS : 0 < S.card := Nat.pos_of_mul_pos_right
    ((card_pos.mpr (show P.Nonempty from ⟨o,ht ho⟩)).trans_le hd)
  obtain ⟨x,hx⟩ := card_pos.mp hS
  obtain ⟨hx,dx⟩ := mem_filter.mp hx
  refine ⟨x,hx,hd.trans (Nat.mul_le_mul_right _ (card_le_card ?_))⟩
  intro z hz
  obtain ⟨hz,dz⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨ha hz,fun y hy => (same z hz y hy).trans ?_⟩
  have e : WithZero.log (radius p (z-o)) = WithZero.log (radius p (x-o)) := by
    rw [(ultra_radius p).swap z o,(ultra_radius p).swap x o]
    exact dz.trans dx.symm
  exact le_antisymm ((WithZero.log_le_log (pos z hz).ne' (pos x hx).ne').mp e.le)
    ((WithZero.log_le_log (pos x hx).ne' (pos z hz).ne').mp e.ge)

variable {K : Subfield ℝ} {P : Finset (Plane K)}

theorem mirror_involutive : Function.Involutive (mirror (K := K)) := by
  intro x
  simp [mirror]

theorem mirror_sq (x y : Plane K) :
    Heron.sq (mirror x - mirror y) = Heron.sq (x-y) := by
  rw [← mirror_sub]
  simp only [Heron.sq,mirror,neg_sq]

theorem mirror_data (hp : Proper P) :
    Proper (P.image mirror) ∧ (P.image mirror).card = P.card ∧
      (distances (P.image mirror)).card ≤ (distances P).card := by
  refine ⟨?_,card_image_of_injective _ mirror_involutive.injective,card_le_card ?_⟩
  · intro x hx y hy z hz ne₁ ne₂ he
    obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz₀,rfl⟩ := mem_image.mp hz
    rw [mirror_sq,mirror_sq] at he
    exact congrArg mirror (hp _ hx₀ _ hy₀ _ hz₀ (fun e => ne₁ (congrArg mirror e))
      (fun e => ne₂ (congrArg mirror e)) he)
  intro d hd
  obtain ⟨hne,hm⟩ := mem_erase.mp hd
  obtain ⟨⟨x,y⟩,hxy,e⟩ := mem_image.mp hm
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
  exact mem_erase.mpr ⟨hne,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx₀,hy₀⟩,
    (mirror_sq x y).symm.trans e⟩⟩

#print axioms lead_clump
#print axioms mirror_data

end Erdos657.Lower.LocalSites
