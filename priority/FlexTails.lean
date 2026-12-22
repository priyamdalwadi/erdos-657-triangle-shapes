import FlexEnergy

/-!
# The two-order estimate for arrays
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {E : Finset (PairSite K)} {C N : ℕ} {R ε ρ : ℝ}

def Tails : Prop :=
  ∀ C : ℕ, ∀ R η β : ℝ, 1 ≤ R → 0 < η → 0 < β →
  ∃ H : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ U : Finset (Plane K),
    n₀ ≤ U.card → U.Nonempty → Proper U → (distances U).card ≤ C * U.card →
    ∀ I : Finset (Plane K → Vec), I.Nonempty →
    (∀ X ∈ I, Admissible U R X) →
    Selected U I ε →
    mass U I (noise I first) ≤ ε * I.card * (U.card : ℝ)^2 →
    mass U I (noise I second) ≤ ε * I.card * (U.card : ℝ)^2 →
    ∀ t : ℝ, 0 < t → t ≤ cutoff R η → t⁻¹ ≤ cutoff R η →
    let u := stretch t (noise I first)
    let v := stretch t⁻¹ (noise I second)
    let D := adjusted I u v (allowance (height R η) η)
    let X : Plane K → Plane K := id
    ∀ E, Marked U X I u v D (tol η) E → (∀ e ∈ E, e.swap ∈ E) →
      ((twice E H).card : ℝ) ≤ β * U.card^3

set_option maxHeartbeats 1000000 in
theorem tails : Tails := by
  intro C R η β hR he hb
  have hc : 0 < tol η := by unfold tol; positivity
  obtain ⟨N,hn,ε,hε,ρ,hr,hr',hs⟩ := choose_tail R (mul_pos hc hb)
  refine ⟨(N+1)^2,ε,hε,0,?_⟩
  intro K U _ _ hp _ I hi ha _ ma mb t ht _ _ u v D X E hm symm
  let B : Plane K → Plane K := id
  have inv : Function.LeftInverse B X := fun _ => rfl
  have inj : Function.Injective X := Function.injective_id
  have pr : Proper (U.image X) := by simpa [X] using hp
  have sub := hm.sub (P := U.image X) (fun _ hx => mem_image_of_mem X hx)
  have total := array_energy hR hε.le ha ma mb sub pr inv (hm.ne inj) symm hn hr hr'
  have hd (x : Plane K) : 0 ≤ D x := by
    have h := allowance_pos (height R η) he
    unfold D adjusted Geometry.weight intensity
    positivity
  have im : 0 < (I.card : ℝ) := by exact_mod_cast card_pos.mpr hi
  let S := twice E ((N+1)^2)
  have low (p) (h : p ∈ S) : tol η * I.card ≤
      tensorSq I (noise I first) (noise I second) (B p.1.1) (B p.1.2) := by
    have h₁ : p.1 ∈ E := (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    obtain ⟨x,_,y,_,_,ex,ey,strong⟩ := hm _ h₁
    rw [← ex,← ey,inv x,inv y]
    apply le_of_mul_le_mul_left _ im
    have htensor : tensorSq I u v x y = tensorSq I (noise I first) (noise I second) x y := by
      simp only [tensorSq,u,v,stretch_tensor ht]
    rw [Strong,htensor] at strong
    exact le_trans (by ring_nf; exact le_rfl : (I.card : ℝ) * (tol η * I.card) ≤
      tol η * I.card^2) ((le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (mul_nonneg (hd x) (hd y)))).trans strong)
  have lo := sum_le_sum low
  rw [sum_const,nsmul_eq_mul] at lo
  apply le_of_mul_le_mul_right _ (mul_pos hc im)
  exact (lo.trans total).trans (calc
    _ ≤ tol η * β * I.card * (U.card : ℝ)^3 := by gcongr
    _ = _ := by ring)

#print axioms tails
end Erdos657.Geometry.Arrays
