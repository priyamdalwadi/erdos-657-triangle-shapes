import ZoomForce

/-!
# A common bound on resolution for horizontal disks
-/

noncomputable section
namespace Erdos657.Geometry.Zoom
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Derivative
open Erdos657.Geometry.Residues Erdos657.Geometry.Grid Erdos657.Geometry.Tube
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {a d h η : ℝ} {o : Plane K}

theorem disk_net (η : ℝ) (he : 0 < η) :
    ∃ N : ℕ, ∀ {ι : Type} (P : Finset ι) (X : ι → ℂ) (z : ℂ) (a : ℝ),
    0 < a → (∀ x ∈ P, ‖X x-z‖ ≤ a) →
    ∃ q : ι → ℂ, ∃ u : ℂ → ℂ, (P.image q).card ≤ N ∧ ∀ x ∈ P, ‖X x-u (q x)‖ ≤ η*a := by
  obtain ⟨T,_,fin,cov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : ℂ) 1).totallyBounded η he
  refine ⟨fin.toFinset.card,?_⟩
  intro ι P X z a ha box
  have get (x) (hx : x ∈ P) : ∃ t ∈ T, ‖X x-(t*a+z)‖ ≤ η*a := by
    have bound : (X x-z)/a ∈ Metric.closedBall (0:ℂ) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos ha,div_le_one ha]
      exact box _ hx
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (cov bound)
    obtain ⟨ht,h⟩ := Set.mem_iUnion.mp ht
    rw [Metric.mem_ball,dist_eq_norm] at h
    refine ⟨t,ht,?_⟩
    have nz : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [show X x-(t*a+z) = ((X x-z)/a-t)*a by field_simp; ring,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right h.le ha.le
  choose! q hq h using get
  refine ⟨q,fun t => t*a+z,card_le_card ?_,h⟩
  exact image_subset_iff.mpr fun x hx => fin.mem_toFinset.mpr (hq x hx)

theorem slide_close (box : ∀ x ∈ P, ‖X x-X o‖ ≤ a) (hd : 0 < d)
    (hh : 0 ≤ h) (sm : 2*h ≤ d*η) {p : Quad K}
    (hp : p ∈ cycles P P) (sl : Sliding X p d h) : Close X (η*a) p := by
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_product.mp (mem_filter.mp hp).1).1
  have le : ‖sourceGap X p‖ ≤ 2*a := by
    unfold sourceGap
    rw [← sub_sub_sub_cancel_right (X p.1.2) (X p.1.1) (X o),two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (box _ hy) (box _ hx))
  unfold Close
  rw [show (X p.2.2-X p.1.1)-(X p.2.1-X p.1.2) = -(targetGap X p-sourceGap X p)
    by unfold sourceGap targetGap; ring,norm_neg]
  apply le_of_mul_le_mul_left _ hd
  exact le_trans sl ((mul_le_mul_of_nonneg_left le hh).trans
    (by linarith only [mul_le_mul_of_nonneg_right sm ((norm_nonneg _).trans (box _ hy))]))

def MassTube (P : Finset (Plane K)) (X Y : Plane K → ℂ) (r : ℝ) (D : ℕ) :=
  ∃ c b : ℂ, c ≠ 0 ∧ P.card ≤ D * (P.filter fun x =>
    ‖Y x-(c*X x+b)‖ ≤ ‖c‖*r).card

theorem slow_tube (C D : ℕ) (η : ℝ) (he : 0 < η) :
    ∃ A n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1 ≠ 0 → s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ (a d h τ : ℝ) (o : Plane K), 0 < a → 0 < d → 0 < τ → τ ≤ η →
    0 ≤ h → 2*h ≤ d*τ →
    (∀ x ∈ P, ‖X x-X o‖ ≤ a) → Sparse P X (τ*a) A →
    P.card^3 ≤ D * (slow P X Y d h).card →
    MassTube P X Y (5*(η*a)) (2*(4*D)^2) := by
  obtain ⟨N,net⟩ := disk_net η he
  obtain ⟨A,n,test⟩ := force C D N
  refine ⟨A,n,?_⟩
  intro K P hn hp hc σ s t h₁ h₂ X Y a d h τ o ha hd ht fine hh sm box sp many
  obtain ⟨q,u,sz,ap⟩ := net P X (X o) a ha box
  refine test K P hn hp hc σ s t h₁ h₂ (η*a) (τ*a) (mul_pos ht ha)
    (mul_le_mul_of_nonneg_right fine ha.le) sp ℂ q u sz ap
    _ (filter_subset _ _) many (fun _ h => (mem_filter.mp h).2.1) ?_
  intro p h
  obtain ⟨h,_,sl,_⟩ := mem_filter.mp h
  exact slide_close box hd hh sm h sl

#print axioms slow_tube
end Erdos657.Geometry.Zoom
