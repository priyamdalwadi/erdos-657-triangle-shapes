import TwinPairs

/-!
# Two large parallel fibers force a large joint fiber
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

theorem twin_of_few (hf : Few (@revSpin)) : Twin := by
  intro C M
  let W := C * M^4 + 1
  obtain ⟨D,n₀,few⟩ := hf C W
  refine ⟨D,max n₀ 1,?_⟩
  intro K P hn hp hd F _ X Y rules U hu V hv hU hV a b ne u v
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  by_contra light
  let L := (P ×ˢ P).filter fun e => X e.1 = X e.2
  let mark := fun e : Plane K × Plane K => Y e.1 - Y e.2
  have thin : W * (twinPairs U V).card ≤ P.card^3 := by
    refine few K P hn₀ hp hd F X Y light L (filter_subset _ _) mark ?_
      (twinPairs U V) (twinPairs_sub hu hv) ?_ ?_ (twinPairs_two hu hv rules ne u v)
    · intro x _ z _ w _ hz hw same
      exact ⟨(mem_filter.mp hz).2.symm.trans (mem_filter.mp hw).2,sub_right_inj.mp same⟩
    · intro p h
      obtain ⟨hx,hy,hz,hw,_⟩ := twinPairs_mem h
      exact ⟨twin_ne ne u v hx hy,mem_filter.mpr ⟨mem_product.mpr ⟨hu hx,hu hz⟩,
          (u _ hx).trans (u _ hz).symm⟩,mem_filter.mpr ⟨mem_product.mpr ⟨hv hy,hv hw⟩,
          (v _ hy).trans (v _ hw).symm⟩⟩
    · exact fun _ h => twinPairs_same hu hv rules ne u v h
  have many : P.card^4 ≤ M^4 * (C * P.card * (twinPairs U V).card) := by
    calc
      _ = (P.card * P.card)^2 := by ring
      _ ≤ (M * U.card * (M * V.card))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul hU hV) _
      _ = M^4 * (U.card * V.card)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((twinPairs_lower hu hv ne u v).trans
        (Nat.mul_le_mul_right _ hd))
  have bound : W * P.card^4 ≤ C * M^4 * P.card^4 := by
    calc
      _ ≤ W * (M^4 * (C * P.card * (twinPairs U V).card)) := Nat.mul_le_mul_left _ many
      _ = C * M^4 * P.card * (W * (twinPairs U V).card) := by ring
      _ ≤ C * M^4 * P.card * P.card^3 := Nat.mul_le_mul_left _ thin
      _ = _ := by ring
  exact (Nat.not_succ_le_self _) (Nat.le_of_mul_le_mul_right bound
    (pow_pos (show 0 < P.card from hn₁) 4))

#print axioms twin_of_few

end Erdos657.Geometry.Residues
