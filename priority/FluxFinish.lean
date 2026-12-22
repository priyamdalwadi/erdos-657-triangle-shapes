import FluxFit

/-!
# A certificate criterion for uniform rigidity

The input requires only matrices of coefficients of equal-length
comparisons. The weighted squared residual and coefficient cost
are computed directly from the normalized point array.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}


theorem Certificate.gap (h : Certificate U D d X κ B)
    (hn : U.Nonempty) (labels : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D)
    (hx : Centered U X) (hk : 0 < κ) (hc : Coercive U U X κ)
    (hv : Centered U V) (ho : Orthogonal U X V) (one : meanEnergy U V = 1)
    (small : τ^2 * (2*B+1) ≤ κ) : ¬ Defect U d X V τ := by
  intro sv
  obtain ⟨a,b,w,res,fee⟩ := h
  have n : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have lo := variation_coercive hx hv hc ho.2
  rw [(div_eq_one_iff_eq n.ne').mp one] at lo
  have hi := projected_bound (D := D) hn hv ho one sv a b w
  have mid := energy_le_projected labels sv
  have gap : 0 < κ * (U.card : ℝ)^2 := by positivity
  linarith only [lo,hi,mid,mul_le_mul_of_nonneg_left res n.le,
    mul_le_mul_of_nonneg_left fee (sq_nonneg τ),gap,
    mul_le_mul_of_nonneg_right small (sq_nonneg (U.card : ℝ)),
    mul_nonneg (sq_nonneg τ) (sq_nonneg (U.card : ℝ))]

def Certificates : Prop :=
  ∀ C : ℕ, ∀ R α κ : ℝ, 0 < α → 0 < κ → ∃ n₀ : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → 2 * Uᶜ.card < Selection.cutoff C P.card →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec),
    let X := Core.row Q f s t
    Core.Normalized U R X → Regular U Q X α κ →
    Certificate U (insert 0 (Shapes.distances P)) (fun x y => Core.d x y) X κ B

theorem velocity_of_certificates (h : Certificates) : VelocityRigidity := by
  intro C R α κ ha hk
  obtain ⟨N,B,hB,cert⟩ := h C R α κ ha hk
  let τ := Real.sqrt (κ / (2*B+1))
  have ht : 0 < τ := by unfold τ; positivity
  have hs : τ^2 * (2*B+1) ≤ κ := by
    unfold τ
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  refine ⟨N,τ,ht,?_⟩
  intro P hn hp hd G sub big rich o e he U size cut Q f s t V X hx reg cent orth one sv
  have pos : U.Nonempty := by
    rw [card_compl,Fintype.card_coe] at size
    exact card_pos.mp (by omega)
  have labels (x) (_ : x ∈ U) (y) (_ : y ∈ U) :
      Core.d x y ∈ insert 0 (Shapes.distances P) := by
    by_cases h : Core.d x y = 0
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h,mem_image.mpr
      ⟨(x.val,y.val),mem_product.mpr ⟨sub x.2,sub y.2⟩,rfl⟩⟩))
  have a := cert P hn hp hd G sub big rich o e he U size cut f s t hx reg
  apply a.gap pos labels ⟨hx.1,hx.2.1⟩ hk (regular_coercive pos hk reg) cent orth one hs
  intro i hi j hj k hq l hl eq
  exact sv i hi j hj k hq l hl ((Core.split_eq he i j k l).mpr eq)

#print axioms Certificate.gap
#print axioms velocity_of_certificates

end Erdos657.Velocity.Flux
