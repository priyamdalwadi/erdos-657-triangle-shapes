import ZoomCover

/-!
# Reversing matches incident to one source

Every edge with small horizontal displacement error gives an
approximate affine relation in the sources. Quantile coverage
allows the partition energy to bound all the slopes at once.
-/

noncomputable section
namespace Erdos657.Geometry.Zoom
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Derivative
open Erdos657.Geometry.Residues Erdos657.Geometry.Grid Erdos657.Geometry.Tube
open scoped Classical

variable {ι α : Type} {P D : Finset ι} {q : ι → α} {X Y : ι → ℂ}
  {u : α → ℂ} {m J : ℕ} {r : ℝ}

def Thin (P : Finset ι) (q : ι → α) (X Y : ι → ℂ) (r : ℝ) (m J : ℕ) :=
  ∀ c b : ℂ, c ≠ 0 → J^2 * ((P.filter fun x => ‖Y x-(c*X x+b)‖ ≤ ‖c‖*(5*r)).card +
    4*(P.image q).card*step P m) ≤ P.card

theorem star_bill (sub : D ⊆ P) (hn : 0 < P.card)
    (ap : ∀ x ∈ P, ‖X x-u (q x)‖ ≤ r) (h : Thin P q X Y r m J)
    {c : ℂ} (hc : c ≠ 0) (b : ℂ) :
    (D.card : ℝ) * ((J : ℝ) * (D.filter fun x => ‖Y x-(c*X x+b)‖ ≤ ‖c‖*r).card) ≤
      cost P (code P q Y m) D := by
  let L := code P q Y m
  let A := meet P q X Y r m c b
  let T := D.filter fun x => ‖Y x-(c*X x+b)‖ ≤ ‖c‖*r
  have incl : T ⊆ D.filter fun x => A (L x) := by
    intro x hx
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,x,sub hx,rfl,e⟩
  have sz : (J:ℝ)^2 * (P.filter fun x => A (L x)).card ≤ (P.card : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left _ (cover (Y := Y) ap m c b)).trans (h c b hc)
  have le : ((J : ℝ) * T.card)^2 ≤ cost P L D := by
    have hi : (T.card : ℝ) ≤ (D.filter fun x => A (L x)).card :=
      Nat.cast_le.mpr (card_le_card incl)
    apply le_of_mul_le_mul_left _ (show 0 < (P.card:ℝ) from Nat.cast_pos.mpr hn)
    rw [mul_pow,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2)
        (Nat.cast_nonneg _)).trans (support_mass sub L A)) (sq_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right sz (cost_nonneg _ _ _))
  change (D.card:ℝ) * ((J:ℝ) * T.card) ≤ cost P L D
  linarith only [sq_nonneg ((D.card:ℝ) - (J:ℝ) * T.card),le,cost_lower sub L]

variable {K : Subfield ℝ} {σ : complexField K →+* ℂ} {s t : Vec}
  {S : Finset (Quad K)} {U : Finset (Plane K)} {g : Turn K}

theorem reverse_line {p : Quad K} (nz : s.1 ≠ 0) (hp : p ∈ cycles U U)
    (ne : p.1.1 ≠ p.1.2) (h : Close (horizontal σ s t) r p) :
    let c := reverse_coef σ s (revSpin p)
    let X := horizontal σ s t
    let Y := vertical σ s t
    ‖Y p.1.2 - (c*X p.1.2 + (Y p.1.1-c*X p.1.1))‖ ≤ ‖c‖*r := by
  intro c X Y
  obtain ⟨a,b⟩ := revSpin_hits p ne
  have law : c*(X p.2.1-X p.2.2) = Y p.1.2 - Y p.1.1 :=
    (reverse_coord σ s t nz (reverse_action.unit hp ne) a b).1
  rw [show Y p.1.2 - (c*X p.1.2 + (Y p.1.1-c*X p.1.1)) =
    -c*((X p.2.2-X p.1.1) - (X p.2.1-X p.1.2)) by linear_combination -law,
    norm_mul,norm_neg]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem fiber_bill {q : Plane K → α} (h₁ : s.1 ≠ 0) (h₂ : s.2 ≠ 0)
    (hn : 0 < U.card) (ap : ∀ x ∈ U, ‖horizontal σ s t x-u (q x)‖ ≤ r)
    (thin : Thin U q (horizontal σ s t) (vertical σ s t) r m J)
    (sub : S ⊆ cycles U U) (ne : ∀ p ∈ S, p.1.1 ≠ p.1.2)
    (close : ∀ p ∈ S, Close (horizontal σ s t) r p)
    (unit : ‖(g.1 : ℂ)‖ = 1) :
    (J:ℝ) * (S.filter fun p => revSpin p = g).card ≤
      cost U (code U q (vertical σ s t) m) (sites U mirror g) := by
  let D := sites U mirror g
  let T := S.filter fun p => revSpin p = g
  let X := horizontal σ s t
  let Y := vertical σ s t
  let c := reverse_coef σ s g
  let b (x : Plane K) := Y x-c*X x
  have hc : c ≠ 0 := div_ne_zero h₂ (mul_ne_zero h₁
    ((map_ne_zero σ).mpr (by intro he; simp [he] at unit)))
  have sites_p (p) (hp : p ∈ T) :
      p.1.1 ∈ D ∧ p.1.2 ∈ D ∧ frame U mirror g p.1 = p := by
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    unfold D
    rw [← eq]
    exact comparison_sites reverse_action (sub hp) (ne p hp)
  let F (x) := T.filter fun p => p.1.1 = x
  let A (x) := D.filter fun y => ‖Y y-(c*X y+b x)‖ ≤ ‖c‖*r
  have bound (x) : (F x).card ≤ (A x).card := by
    apply card_le_card_of_injOn fun p => p.1.2
    · intro p hp
      obtain ⟨hp,e⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨(sites_p _ hp).2.1,?_⟩
      obtain ⟨hp,eq⟩ := mem_filter.mp hp
      unfold b c
      rw [← e,← eq]
      exact reverse_line h₁ (sub hp) (ne p hp) (close p hp)
    intro p hp z hz e
    obtain ⟨hp,pe⟩ := mem_filter.mp hp
    obtain ⟨hz,ze⟩ := mem_filter.mp hz
    have eq : p.1 = z.1 := Prod.ext (pe.trans ze.symm) e
    exact (sites_p _ hp).2.2.symm.trans ((congrArg (frame U mirror g) eq).trans
      (sites_p _ hz).2.2)
  have maps : Set.MapsTo (fun p : Quad K => p.1.1) (T : Set (Quad K)) D :=
    fun p hp => (sites_p p hp).1
  let L := code U q Y m
  rcases D.eq_empty_or_nonempty with he|hd
  · have et : T = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      have e := (sites_p p hp).1
      simp [he] at e
    change (J:ℝ)*T.card ≤ cost U L D
    rw [et,card_empty,Nat.cast_zero,mul_zero]
    exact cost_nonneg _ _ _
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hd) : 0 < (D.card:ℝ))
  rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum,mul_sum,mul_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => ?_
  have h : ((F x).card:ℝ) ≤ (A x).card := Nat.cast_le.mpr (bound x)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg J))
    (Nat.cast_nonneg _)).trans (star_bill (sites_sub _ _ _) hn ap thin hc (b x))

#print axioms fiber_bill
end Erdos657.Geometry.Zoom
