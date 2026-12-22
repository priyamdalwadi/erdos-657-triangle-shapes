import HyperPairs

/-!
# A heavy joint value on a nonzero product level

Only the direct orientation of the marked counting bound is needed.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {c : F} {g : Turn K} {x y z w u v : Plane K}


private theorem hyper_count {n C e d f s : ℕ} (hn : 0 < n) (hd : d ≤ C * n)
    (he : n ^ 2 ≤ 2 * e) (hf : e ^ 2 ≤ d * f) (hs : f ≤ 2 * s)
    (ht : (8 * C + 1) * s ≤ n ^ 3) : False := by
  have h : n ^ 3 ≤ 8 * C * s := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n * n ^ 3 = (n ^ 2) ^ 2 := by ring
      _ ≤ (2 * e) ^ 2 := Nat.pow_le_pow_left he 2
      _ = 4 * e ^ 2 := by ring
      _ ≤ 4 * (d * f) := Nat.mul_le_mul_left _ hf
      _ ≤ 4 * (C * n * (2 * s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hd hs)
      _ = _ := by ring
  rw [add_mul,one_mul] at ht
  have z : s = 0 := by omega
  rw [z,mul_zero] at h
  exact (Nat.not_lt_of_ge h) (pow_pos hn 3)

theorem hyperbola_of_few (hf : Few (@spin)) : Hyperbola := by
  intro C
  obtain ⟨J,n₀,count⟩ := hf C (8 * C + 1)
  refine ⟨J+4,n₀+1,?_⟩
  intro K P hn hp hd F inst X Y rules c hc level
  by_contra light
  have small : ¬ Heavy P X Y J := by
    rintro ⟨x,hx,h⟩
    exact light ⟨x,hx,h.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
  have mark : ∀ x ∈ P, ∀ z ∈ P, ∀ w ∈ P, (x,z) ∈ P ×ˢ P → (x,w) ∈ P ×ˢ P →
      hyperMark X (x,z) = hyperMark X (x,w) → X z = X w ∧ Y z = Y w := by
    intro x hx z hz w hw _ _ e
    exact Prod.mk.inj (level_joint hc level hz hw (mul_left_cancel₀ (level_ne_zero hc level hx) e))
  have ht := count K P (by omega) hp hd F X Y small (P ×ˢ P) (by exact fun _ h => h)
    (hyperMark X) mark (hyperPairs P X) hyperPairs_sub hyperPairs_matches
    (fun _ h => (mem_filter.mp h).2) (hyperPairs_two hc level rules)
  exact hyper_count (by omega) hd (hyperEdges_size (by omega) light hc level)
    (couples_lower hyperEdges_sub hyperEdges_ne) (hyperPairs_half hc level rules) ht

#print axioms hyperbola_of_few

end Erdos657.Geometry.Residues
