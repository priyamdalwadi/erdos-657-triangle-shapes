import ZoomNet

/-!
# Rescaling the captured affine piece

The two rescalings are independent. Horizontal sparsity transfers
at every radius, with a loss given by the mass fraction alone.
-/

noncomputable section
namespace Erdos657.Geometry.Zoom
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Derivative
open Erdos657.Geometry.Residues Erdos657.Geometry.Grid Erdos657.Geometry.Tube
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {σ : complexField K →+* ℂ} {s t : Vec}
  {U T : Finset (Plane K)} {X Z : Plane K → ℂ} {D : ℕ} {a η : ℝ} {o : Plane K}

theorem rescale_sparse (sub : T ⊆ U) (size : U.card ≤ D*T.card)
    (ha : 0 < a) (eq : ∀ x, Z x = (X x-X o)/a)
    {H : ℕ} {ρ : ℝ} (sp : Sparse U X (ρ*a) (D*H)) : Sparse T Z ρ H := by
  rcases D.eq_zero_or_pos with h|h
  · rw [h,zero_mul] at size
    intro x hx
    exact ((Nat.not_lt_of_ge size) (card_pos.mpr ⟨x,sub hx⟩)).elim
  intro x hx
  apply Nat.le_of_mul_le_mul_left _ h
  rw [← mul_assoc]
  refine le_trans ?_ ((sp x (sub hx)).trans size)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  rw [eq,eq,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ha,div_le_iff₀ ha] at e
  exact mem_filter.mpr ⟨sub hy,by linarith only [e]⟩

theorem transfer (h₁ : s.1 ≠ 0) (h₂ : s.2 ≠ 0) (ha : 0 < a)
    (box : ∀ x ∈ U, ‖horizontal σ s t x-horizontal σ s t o‖ ≤ a)
    (mass : MassTube U (horizontal σ s t) (vertical σ s t) (5*(η*a)) D) :
    ∃ T ⊆ U, U.card ≤ D*T.card ∧ ∃ s' t' : Vec, s'.1 ≠ 0 ∧ s'.2 ≠ 0 ∧
      (∀ x ∈ T, ‖horizontal σ s' t' x‖ ≤ 1) ∧
      (∀ x ∈ T, ‖vertical σ s' t' x-horizontal σ s' t' x‖ ≤ 5*η) ∧
      Osc T (horizontal σ s' t') (vertical σ s' t') (10*η) ∧
      ∀ (H : ℕ) (ρ : ℝ), Sparse U (horizontal σ s t) (ρ*a) (D*H) →
        Sparse T (horizontal σ s' t') ρ H := by
  obtain ⟨c,b,hc,sz⟩ := mass
  let X := horizontal σ s t
  let Y := vertical σ s t
  let T := U.filter fun x => ‖Y x-(c*X x+b)‖ ≤ ‖c‖*(5*(η*a))
  let s' : Vec := (s.1/a,s.2/(c*a))
  let t' : Vec := ((t.1-X o)/a,((t.2-b)/c-X o)/a)
  have nz := Complex.ofReal_ne_zero.mpr ha.ne'
  have eq (x) : horizontal σ s' t' x = (X x-X o)/a := by
    unfold horizontal
    change s.1/(a:ℂ)*σ (complexCode x)+(t.1-X o)/a =
      (s.1*σ (complexCode x)+t.1-X o)/a
    ring
  have fit (x) (hx : x ∈ T) : ‖vertical σ s' t' x-horizontal σ s' t' x‖ ≤ 5*η := by
    have e : vertical σ s' t' x-horizontal σ s' t' x =
        (Y x-(c*X x+b))/(c*a) := by
      rw [eq]
      change s.2/(c*a)*σ (complexCode (mirror x))+((t.2-b)/c-X o)/a-(X x-X o)/a =
        (s.2*σ (complexCode (mirror x))+t.2-(c*X x+b))/(c*a)
      field_simp
      ring
    rw [e,norm_div,div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero hc nz)),
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact (mem_filter.mp hx).2.trans_eq (by ring)
  refine ⟨T,filter_subset _ _,sz,s',t',div_ne_zero h₁ nz,div_ne_zero h₂ (mul_ne_zero hc nz),
    ?_,fit,?_,fun _ _ => rescale_sparse (filter_subset _ _) sz ha eq⟩
  · intro x hx
    rw [eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_le_one ha]
    exact box _ (mem_filter.mp hx).1
  intro x hx y hy
  rw [show (vertical σ s' t' y-vertical σ s' t' x)-
      (horizontal σ s' t' y-horizontal σ s' t' x) =
      (vertical σ s' t' y-horizontal σ s' t' y)-
      (vertical σ s' t' x-horizontal σ s' t' x) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add (fit y hy) (fit x hx)).trans_eq (by ring))

#print axioms transfer
end Erdos657.Geometry.Zoom
