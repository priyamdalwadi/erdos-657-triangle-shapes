import AdaptiveNormalize

/-!
# Recentering at a dense affine subpopulation

Two sufficiently distant points in the subpopulation keep its slope
close to one. Rescaling and translating the vertical coordinate leaves
the horizontal projection fixed and rescales all residuals uniformly.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Derivative
open Erdos657.Reduction Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U : Finset (Plane K)} {X Y : Plane K → ℂ}
  {I : ℕ} {B d δ tol : ℝ} {a b : ℂ}

private theorem sparse_ends (hi : 0 < I) (hn : 0 < P.card) (sp : Sparse P X d (2*I))
    (su : U ⊆ P) (hu : P.card ≤ I*U.card) :
    ∃ x ∈ U, ∃ y ∈ U, 4*d < ‖X y - X x‖ := by
  have pos : 0 < U.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hu
    exact hn.not_ge hu
  obtain ⟨x,hx⟩ := card_pos.mp pos
  refine ⟨x,hx,?_⟩
  by_contra! h
  have sub : U ⊆ P.filter fun y => ‖X y-X x‖ ≤ 4*d :=
    fun y hy => mem_filter.mpr ⟨su hy,h y hy⟩
  have t := ((Nat.mul_le_mul_left (2*I) (card_le_card sub)).trans (sp _ (su hx))).trans hu
  rw [mul_assoc] at t
  exact (Nat.mul_pos hi pos).not_ge (by omega)

private theorem control_affine (hi : 0 < I) (hd : 0 < d) (ht : 0 < tol)
    (small : δ ≤ min (d/2) (tol*d/(2*(3*d+2*B)))) (hb : 0 < B) (hn : 0 < P.card)
    (box : ∀ x ∈ P, ‖X x‖ ≤ B) (sp : Sparse P X d (2*I))
    (line : Tube.Tube P X Y 1 0 δ) (su : U ⊆ P) (hu : P.card ≤ I*U.card)
    (localLine : Tube.Tube U X Y a b δ) :
    1/2 ≤ ‖a‖ ∧ ∀ z ∈ P, ‖Y z-a*X z-b‖ ≤ tol * ‖a‖ := by
  obtain ⟨x,hx,y,hy,sep⟩ := sparse_ends hi hn sp su hu
  let M (z : Plane K) := (1-a)*X z-b
  have near (z : Plane K) (hz : z ∈ U) : ‖M z‖ ≤ 2*δ := by
    have t := (norm_sub_le _ _).trans (add_le_add (localLine z hz) (line z (su hz)))
    rw [show (Y z-a*X z-b)-(Y z-1*X z-0) = M z by unfold M; ring] at t
    exact t.trans_eq (two_mul _).symm
  have span (z : Plane K) : M z - M x = (1-a)*(X z-X x) := by unfold M; ring
  have bound : ‖1-a‖ * d ≤ δ := by
    have e := (norm_sub_le _ _).trans (add_le_add (near y hy) (near x hx))
    rw [span,norm_mul] at e
    linarith only [e,mul_le_mul_of_nonneg_left sep.le (norm_nonneg (1-a))]
  obtain ⟨tiny,sm⟩ := le_min_iff.mp small
  have ha : 1/2 ≤ ‖a‖ := by
    have e := norm_add_le (1-a) a
    rw [sub_add_cancel,norm_one] at e
    have c : ‖1-a‖ ≤ 1/2 := le_of_mul_le_mul_right (by linarith only [bound,tiny]) hd
    linarith only [e,c]
  refine ⟨ha,?_⟩
  intro z hz
  have t : ‖M z-M x‖ ≤ ‖1-a‖*(2*B) := by
    rw [span,norm_mul,two_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (box _ hz) (box _ (su hx)))) (norm_nonneg _)
  have u := (norm_add_le _ _).trans (add_le_add t (near x hx))
  rw [sub_add_cancel] at u
  have v := (norm_add_le _ _).trans (add_le_add (line z hz) u)
  rw [show Y z-1*X z-0+M z = Y z-a*X z-b by unfold M; ring] at v
  refine v.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ha ht.le))
  have sm' := (le_div_iff₀ (by positivity : 0 < 2*(3*d+2*B))).mp sm
  apply le_of_mul_le_mul_right _ hd
  linarith only [sm',mul_le_mul_of_nonneg_right bound hb.le]

theorem recenter (I : ℕ) (B d tol : ℝ) (hi : 0 < I) (hb : 0 < B)
    (hd : 0 < d) (ht : 0 < tol) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ τ →
    ∀ K : Subfield ℝ, ∀ (P : Finset (Plane K)) (σ : complexField K →+* ℂ) (s t : Vec),
    0 < P.card → s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    (∀ x ∈ P, ‖X x‖ ≤ B) → Sparse P X d (2*I) → Tube.Tube P X Y 1 0 δ →
    ∀ U ⊆ P, P.card ≤ I*U.card → ∀ a b : ℂ, Tube.Tube U X Y a b δ →
    ∃ s' t' : Vec, s'.1*s'.2 ≠ 0 ∧ horizontal σ s' t' = X ∧
      Tube.Tube P X (vertical σ s' t') 1 0 tol ∧
      ∃ k : ℝ, 0 < k ∧ ∀ x, ‖transverse σ s' t' x‖ = k * ‖Y x-a*X x-b‖ := by
  refine ⟨min (d/2) (tol*d/(2*(3*d+2*B))),by positivity,?_⟩
  intro δ _ small K P σ s t hn hs X Y box sp line U su hu a b localLine
  obtain ⟨ha,h⟩ := control_affine hi hd ht small hb hn box sp line su hu localLine
  have pos : 0 < ‖a‖ := lt_of_lt_of_le (by norm_num) ha
  have nz := norm_pos_iff.mp pos
  let s' := normalize_y a s
  let t' : Vec := (t.1,(t.2-b)/a)
  have eq (x : Plane K) : transverse σ s' t' x = (Y x-a*X x-b)/a := by
    change s.2 / a * σ (complexCode (mirror x)) + (t.2-b)/a - X x =
      (s.2 * σ (complexCode (mirror x)) + t.2-a*X x-b)/a
    field_simp
    ring
  refine ⟨s',t',mul_ne_zero (left_ne_zero_of_mul hs)
    (div_ne_zero (right_ne_zero_of_mul hs) nz),rfl,?_,1/‖a‖,by positivity,?_⟩
  · intro x hx
    rw [one_mul,sub_zero]
    change ‖transverse σ s' t' x‖ ≤ _
    rw [eq,norm_div,div_le_iff₀ pos]
    exact h x hx
  intro x
  rw [eq,norm_div]
  ring

#print axioms recenter
end Erdos657.Geometry.Grid
