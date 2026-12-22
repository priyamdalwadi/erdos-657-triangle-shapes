import CodeCross

/-!
# Local coordinates obey the comparison and motion rules

Every pair of spread radii provides integral coordinates after centering
and division by attained displacements. Their residues have the required
equality classes. This argument needs neither an alphabet bound nor any
exclusion of terminal populations.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open Erdos657.Geometry.Arrays
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {U : Finset (Plane K)} {F : Type} [Field F]

variable [NumberField (complexField K)] {p : Prime K} {r s : ℤᵐ⁰} {M : ℕ}
  {π : complexField K → F} {Z W : Plane K → complexField K} {c d : complexField K}

theorem reduced_rules (red : ReductionMap p π)
    (hz : ∀ x ∈ U, p.valuation _ (Z x) ≤ 1)
    (hw : ∀ x ∈ U, p.valuation _ (W x) ≤ 1)
    (sz : ∀ x y, Z x - Z y = c * complexCode (x-y))
    (sw : ∀ x y, W x - W y = d * complexCode (mirror (x-y))) :
    Rules U (π ∘ Z) (π ∘ W) := by
  have idAct (a b c d : Plane K)
      (h : complexCode a * complexCode b = complexCode c * complexCode d) := h
  have revAct (a b c d : Plane K)
      (h : complexCode a * complexCode b = complexCode c * complexCode d) := code_conjugate h
  constructor
  · intro x hx y hy z hz' w hw' e
    have label (i j : Plane K) :
        (Z i-Z j)*(W i-W j) = c*d*complexCode (len (i,j),0) := by
      rw [← neg_sub (Z j),← neg_sub (W j),neg_mul_neg,sz,sw,len,
        ← norm_product,complexCode_cmul]
      ring
    refine reduce_products red (hz x hx) (hz y hy) (hw x hx) (hw y hy)
      (hz z hz') (hz w hw') (hw z hz') (hw w hw') ?_
    rw [label,label,e]
  · exact reduced_parallel red id complexCode idAct hz hz sz sz
  · exact reduced_parallel red id (complexCode ∘ mirror) revAct hw hw sw sw
  · refine reduced_parallel (c := d) red mirror complexCode idAct hw hz ?_ sz
    intro x y
    rw [← mirror_sub]
    exact sw x y
  · refine reduced_parallel (c := c) red mirror (complexCode ∘ mirror) revAct hz hw ?_ sw
    intro x y
    rw [← mirror_sub,Function.comp_apply,mirror_involutive (x-y)]
    exact sz x y

private theorem digit_component (f : Plane K → complexField K)
    (sub : ∀ x y, f (x-y) = f x - f y)
    (h : SpreadAt U (fun v => p.valuation (complexField K) (f v)) r M)
    {o : Plane K} (ho : o ∈ U) :
    ∃ (Z : Plane K → complexField K) (c : complexField K),
      (∀ x ∈ U, p.valuation (complexField K) (Z x) ≤ 1) ∧
      (∀ x y, Z x - Z y = c * f (x-y)) ∧
      (∀ x y, p.valuation (complexField K) (Z x - Z y) < 1 ↔
        p.valuation (complexField K) (f (x-y)) < r) := by
  have n : 0 < U.card := card_pos.mpr ⟨o,ho⟩
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (n.trans_le (h.2.2 o ho)))
  have level : p.valuation (complexField K) (f (w-o)) = r := (mem_filter.mp hw).2
  let Z := fun x => f (x-o) / f (w-o)
  have gap (x y : Plane K) : Z x - Z y = f (x-y) / f (w-o) := by
    unfold Z
    rw [← sub_div,← sub,sub_sub_sub_cancel_right]
  refine ⟨Z,(f (w-o))⁻¹,?_,?_,?_⟩
  · intro x hx
    unfold Z
    rw [Valuation.map_div,level,div_le_one₀ h.1]
    exact h.2.1 o ho x hx
  · intro x y
    rw [gap,div_eq_mul_inv,mul_comm]
  intro x y
  rw [gap,Valuation.map_div,level,div_lt_one₀ h.1]

theorem residue_rules (hu : U.Nonempty)
    (ha : SpreadAt U (radius p) r M) (hb : SpreadAt U (radius p ∘ mirror) s M) :
    ∃ (F : Type) (_ : Field F) (X Y : Plane K → F), Rules U X Y ∧
      ∀ x ∈ U, ∀ y ∈ U, (X x = X y ↔ radius p (x-y) < r) ∧
        (Y x = Y y ↔ (radius p ∘ mirror) (x-y) < s) := by
  obtain ⟨o,ho⟩ := hu
  obtain ⟨Z,c,hz,sz,rz⟩ := digit_component (p := p) complexCode complexCode_sub ha ho
  have sub (x y : Plane K) : complexCode (mirror (x-y)) =
      complexCode (mirror x) - complexCode (mirror y) := by rw [mirror_sub,complexCode_sub]
  obtain ⟨W,d,hw,sw,rw⟩ := digit_component (p := p) (complexCode ∘ mirror) sub hb ho
  obtain ⟨F,hF,_,_,π,zero,ops⟩ := lift_residue p
  let _ : Field F := hF
  have red : ReductionMap p π := ⟨zero,ops⟩
  refine ⟨F,hF,π ∘ Z,π ∘ W,reduced_rules red hz hw sz sw,?_⟩
  intro x hx y hy
  exact ⟨(red.eq (hz x hx) (hz y hy)).trans (rz x y),
    (red.eq (hw x hx) (hw y hy)).trans (rw x y)⟩

#print axioms reduced_rules
#print axioms residue_rules

end Erdos657.Geometry.Residues
