import VFlowBridge
import VFlowRatio

/-!
# Ruling out bounded scalar degrees on an entire large subconfiguration
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

open Core

theorem controlled_size (pack : Core.Packing) (charts : Derivative.RegularCharts)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes)
    (C m : ℕ) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
      (Shapes.distances P).card ≤ C * P.card → ∀ s : ℝ, 0 < s →
      (∀ x ∈ P, ∀ y ∈ P, SmallValue (s*d x y) m) → False := by
  obtain ⟨M,n₁,get⟩ := coded_charts pack charts C
  let b := 2 * (M * (m*m)^M)
  obtain ⟨B,hu⟩ := arith b
  obtain ⟨n₂,lower⟩ := many (2*C) b
  let cap := ((24^3 + 64*B)*(2*C)^8)^10
  refine ⟨n₁+2*n₂+2*cap+16,?_⟩
  intro P hn hp hd s hs good
  obtain ⟨G,sub,big,rich⟩ := Core.select (by omega) hp hd
  obtain ⟨o,ho,e,he,hne⟩ := one_lt_card.mp (show 1 < G.card by omega)
  let u : G := ⟨o,ho⟩
  let v : G := ⟨e,he⟩
  have hv : v ≠ u := fun h => hne (congrArg Subtype.val h.symm)
  have few : FewValues (Core.array u v) (m*m) := by
    apply few_of_roots
    intro i j
    have nz : d v u ≠ 0 := d_ne (fun a => hv (Subtype.ext a))
    rw [(eq_div_iff nz).mpr (Core.scale hv i j)]
    have h := ((good i (sub i.2) j (sub j.2)).div (good v (sub v.2) u (sub u.2))).poly
    rwa [mul_div_mul_left _ _ hs.ne'] at h
  obtain ⟨T,bound,samples,code,inj⟩ := get P (by omega) hp hd G sub big rich u v hv
  obtain ⟨fin,deg⟩ := degree_of_few (by positivity) bound samples inj few
  have real := real_degree fin deg
  obtain ⟨S,hproper,hcard,hq⟩ := transfer sub hp hv
  have hq' : (Shapes.distances S).card ≤ (2*C)*S.card := by
    have h := Nat.mul_le_mul_left C (by omega : P.card ≤ 2*S.card)
    exact (hq.trans hd).trans (h.trans_eq (by ring))
  have lo := lower _ real S (by omega) hproper hq'
  have hi : S.card ≤ cap := Reduction.field_size_cap (hu _ real) S hq' lo
  omega

#print axioms controlled_size
end Erdos657.Velocity.Flux
