import AxisMotion

/-!
# A heavy joint residue on a pair of axes

The marked comparison bound applies on the union of the two axes.
The lower bound counts all ordered comparisons between the axes
using the original set of distances.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {g : Turn K} {x y z w u v : Plane K}


private theorem axis_count {n C M a b d s : ℕ} (hn : 0 < n) (hd : d ≤ C * n)
    (ha : n ≤ M * a) (hb : n ≤ M * b) (hs : (a*b)^2 ≤ d * s)
    (small : (C * M^4 + 1) * s ≤ n ^ 3) : False := by
  have h : n ^ 3 ≤ C * M^4 * s := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n * n ^ 3 = (n * n) ^ 2 := by ring
      _ ≤ (M * a * (M * b)) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) 2
      _ = M ^ 4 * (a * b) ^ 2 := by ring
      _ ≤ M ^ 4 * (C * n * s) :=
        Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_right _ hd))
      _ = _ := by ring
  rw [add_mul,one_mul] at small
  have z : s = 0 := by omega
  rw [z,mul_zero] at h
  exact (Nat.not_lt_of_ge h) (pow_pos hn 3)

theorem axes_of_few (hf : Few (@spin)) : Axes := by
  intro C M
  obtain ⟨D,n₀,count⟩ := hf (C * M) (C * M^4 + 1)
  refine ⟨D,M*n₀+1,?_⟩
  intro K P hn hp hd F inst X Y rules U hu V hv ha hb vert horiz
  by_contra small
  have sub : U ∪ V ⊆ P := union_subset hu hv
  have size : P.card ≤ M * (U ∪ V).card :=
    ha.trans (Nat.mul_le_mul_left _ (card_le_card subset_union_left))
  have large : n₀ ≤ (U ∪ V).card := by
    by_contra h
    have h' := size.trans (Nat.mul_le_mul_left M (le_of_not_ge h))
    omega
  have proper : Proper (U ∪ V) :=
    fun x hx y hy z hz => hp x (sub hx) y (sub hy) z (sub hz)
  have dist : (distances (U ∪ V)).card ≤ C * M * (U ∪ V).card := by
    have d : distances (U ∪ V) ⊆ distances P := by
      intro v hv'
      obtain ⟨ne,h⟩ := mem_erase.mp hv'
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨e,product_subset_product sub sub he,rfl⟩⟩
    rw [mul_assoc]
    exact (card_le_card d).trans (hd.trans (Nat.mul_le_mul_left _ size))
  have cyc : cycles U V ⊆ cycles (U ∪ V) (U ∪ V) := by
    have inc : U ×ˢ V ⊆ (U ∪ V) ×ˢ (U ∪ V) :=
      product_subset_product subset_union_left subset_union_right
    exact filter_subset_filter _ (product_subset_product inc inc)
  have upper := count K (U ∪ V) large proper dist F X Y small (axisLinks U V)
    axisLinks_sub (axisMark X Y) (fun _ _ _ _ _ _ => axisMark_inj vert horiz)
    (cycles U V) cyc (axisMatches vert horiz) (axisMark_eq hu hv rules vert horiz)
    (axis_two hu hv rules vert horiz)
  exact axis_count (by omega) hd ha hb (cycles_lower hu hv (axis_ne vert horiz))
    (upper.trans (Nat.pow_le_pow_left (card_le_card sub) _))

#print axioms axes_of_few

end Erdos657.Geometry.Residues
