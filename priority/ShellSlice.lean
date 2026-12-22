import ShellPins

/-! # Extracting a positive annulus without losing the choice of center -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}


open Real in
theorem marked_width {v : ℝ} (hv : 0 < v) {j : ℤ} (he : ⌊log v⌋ = j) :
    exp j ≤ v ∧ v ≤ 3*exp j := by
  subst j
  have lo := exp_le_exp.mpr (Int.floor_le (log v))
  have hi := exp_lt_exp.mpr (Int.lt_floor_add_one (log v))
  rw [exp_log hv] at lo
  rw [exp_log hv,exp_add] at hi
  exact ⟨lo,hi.le.trans (by rw [mul_comm]; gcongr; exact exp_one_lt_three.le)⟩

theorem pinned_slice (hc : 0 < P.card) (hs : S ⊆ P) (ho : o ∈ P) (no : o ∉ S)
    (hm : P.card ≤ I*S.card) {f : P → ℂ} (inj : Function.Injective f)
    (bins : Charts.PinnedBins f (I+1) J)
    {a b : ℂ} (ha : a ≠ 0) (eq : ∀ i : P, X i.val = a*f i+b) :
    ∃ T ⊆ S, P.card ≤ J*T.card ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ T, r ≤ ‖X x-X o‖ ∧ ‖X x-X o‖ ≤ 3*r := by
  let A := univ.filter fun i : P => i.val ∈ S
  let u : P := ⟨o,ho⟩
  have e : A.image Subtype.val = S := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      exact mem_image.mpr ⟨⟨x,hs h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have hn : 0 < S.card := by
    by_contra! hl
    rw [show S.card = 0 by omega,mul_zero] at hm
    omega
  have cut : (univ : Finset P).card < A.card * (I+1) := by
    rw [card_univ,Fintype.card_coe,← card_image_of_injective A Subtype.val_injective,e,
      mul_comm,add_mul,one_mul]
    omega
  obtain ⟨j,hj⟩ := bins u A (subset_univ _) cut
  let B := A.filter fun i => Charts.mark f i u = j
  refine ⟨B.image Subtype.val,?_,?_,‖a‖*Real.exp j,by positivity,?_⟩
  · rw [← e]
    exact image_mono _ (filter_subset _ _)
  · rw [card_image_of_injective _ Subtype.val_injective,mul_comm]
    rw [card_univ,Fintype.card_coe] at hj
    exact hj
  intro x h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hi',hj'⟩ := mem_filter.mp hi
  have ne : u ≠ i := by
    intro h
    apply no
    change u.val ∈ S
    rw [h]
    exact (show i.val ∈ S from (mem_filter.mp hi').2)
  have h := marked_width (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne))) hj'
  rw [norm_sub_rev,eq i,show X o = _ from eq u,add_sub_add_right_eq_sub,
    ← mul_sub,norm_mul,mul_left_comm (3 : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (norm_nonneg _),mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)⟩

#print axioms pinned_slice
end Erdos657.Geometry.Shells
