import ZoomStar
import TubeSupport

/-!
# Many almost-translations force an affine tube

The horizontal coordinate only needs a finite net and a small ball
bound. No scale or diameter hypotheses are imposed on the vertical
coordinate. The fraction of points captured is independent of the
resolution of the net.
-/

noncomputable section
namespace Erdos657.Geometry.Zoom
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Derivative
open Erdos657.Geometry.Residues Erdos657.Geometry.Grid Erdos657.Geometry.Tube
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {σ : complexField K →+* ℂ} {s t : Vec}
  {S : Finset (Quad K)} {P : Finset (Plane K)}
  {α : Type} {q : Plane K → α} {u : α → ℂ} {m J L : ℕ} {r : ℝ}

theorem heavy_bill (h₁ : s.1 ≠ 0) (h₂ : s.2 ≠ 0) (hp : Proper P)
    (hn : 0 < P.card) (ap : ∀ x ∈ P, ‖horizontal σ s t x-u (q x)‖ ≤ r)
    (thin : Thin P q (horizontal σ s t) (vertical σ s t) r m J)
    (sub : S ⊆ cycles P P) (ne : ∀ p ∈ S, p.1.1 ≠ p.1.2)
    (close : ∀ p ∈ S, Close (horizontal σ s t) r p)
    (hl : 0 < L) (cells : (P.image q).card*(m+1)^4 ≤ L) :
    J * (S \ low revSpin (L^2) S).card ≤ 2 * P.card^3 := by
  let T := S \ low revSpin (L^2) S
  let G := T.image revSpin
  let Y := vertical σ s t
  let B := code P q Y m
  have unit (g) (hg : g ∈ G) : ‖(g.1 : ℂ)‖ = 1 := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hg
    have h := (mem_sdiff.mp hp').1
    exact reverse_action.unit (sub h) (ne _ h)
  have big (g) (hg : g ∈ G) : (L:ℝ)+1 ≤ ((sites P mirror g).card : ℝ) := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hg
    obtain ⟨h,e⟩ := mem_sdiff.mp hp'
    have a : (S.filter fun p' => revSpin p' = revSpin p).card ≤
        (sites P mirror (revSpin p)).card^2 := by
      rw [sq,← card_product]
      have w (z) (hz : z ∈ S.filter fun p' => revSpin p' = revSpin p) :
          z.1.1 ∈ sites P mirror (revSpin p) ∧ z.1.2 ∈ sites P mirror (revSpin p) ∧
          frame P mirror (revSpin p) z.1 = z := by
        obtain ⟨hz,eq⟩ := mem_filter.mp hz
        rw [← eq]
        exact comparison_sites reverse_action (sub hz) (ne _ hz)
      apply card_le_card_of_injOn Prod.fst
      · exact fun z hz => mem_product.mpr ⟨(w z hz).1,(w z hz).2.1⟩
      intro i hi j hj eq
      exact (w i hi).2.2.symm.trans ((congrArg (frame P mirror (revSpin p)) eq).trans
        (w j hj).2.2)
    have b : L < (sites P mirror (revSpin p)).card := lt_of_not_ge fun le =>
      e (mem_filter.mpr ⟨h,a.trans (Nat.pow_le_pow_left le _)⟩)
    exact_mod_cast (show L+1 ≤ _ from b)
  have pos : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
  have bound := budget (actions reverse_action unit) (fun x hx => proper_label hp x hx) pos big B
  have le : ((P.image B).card:ℝ) / L ≤ 1 :=
    (div_le_one pos).mpr (by exact_mod_cast (code_card P q Y m).trans cells)
  have maps : Set.MapsTo revSpin (T : Set (Quad K)) G := fun _ h => mem_image_of_mem _ h
  have hs : T ⊆ S := sdiff_subset
  have total : (J:ℝ)*T.card ≤ 2*(P.card:ℝ)^3 := by
    rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum,mul_sum]
    refine le_trans (sum_le_sum fun g hg => fiber_bill h₁ h₂ hn ap thin (hs.trans sub)
      (fun _ h => ne _ (hs h)) (fun _ h => close _ (hs h)) (unit g hg)) ?_
    have e : 1 + ((P.image B).card:ℝ) / L ≤ 2 :=
      (add_le_add (le_refl (1:ℝ)) le).trans_eq (by norm_num)
    refine bound.trans ?_
    convert mul_le_mul_of_nonneg_right e (show 0 ≤ (P.card:ℝ)^3 by positivity) using 1
    congr! 9
  exact_mod_cast total

theorem force (C D N : ℕ) :
    ∃ A n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1 ≠ 0 → s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ r ξ : ℝ, 0 < ξ → ξ ≤ r → Sparse P X ξ A →
    ∀ (α : Type) (q : Plane K → α) (u : α → ℂ),
    (P.image q).card ≤ N → (∀ x ∈ P, ‖X x-u (q x)‖ ≤ r) →
    ∀ S ⊆ cycles P P, P.card^3 ≤ D * S.card →
      (∀ p ∈ S, p.1.1 ≠ p.1.2) → (∀ p ∈ S, Close X ξ p) →
      ∃ c b : ℂ, c ≠ 0 ∧ P.card ≤ 2*(4*D)^2 *
        (P.filter fun x => ‖Y x-(c*X x+b)‖ ≤ ‖c‖*(5*r)).card := by
  let J := 4*D
  let m := 16*J^2*N
  let L := N*(m+1)^4+1
  let W := 16*D*L^2+1
  obtain ⟨A,n,inc⟩ := rev_marked_image C W
  refine ⟨A,n+m+1,?_⟩
  intro K P hn hp hd σ s t h₁ h₂ X Y r ξ hr fine sp α q u nq ap S sub many ne close
  by_contra! bad
  have size : 0 < P.card := by omega
  have cost : 2*J^2*(4*(P.image q).card*step P m) ≤ P.card := by
    have e := (step_bounds P m).2
    have l : m * step P m ≤ 2*P.card := by rw [mul_add,mul_one,mul_comm] at e; omega
    have t := Nat.mul_le_mul_right (step P m) (Nat.mul_le_mul_left (16*J^2) nq)
    change 16*J^2*N*step P m ≤ 2*P.card at l
    linarith only [l,t]
  have thin : Thin P q X Y r m J := by
    intro c b hc
    have t : 2*J^2*(P.filter fun x => ‖Y x-(c*X x+b)‖ ≤ ‖c‖*(5*r)).card < P.card :=
      bad c b hc
    linarith only [t,cost]
  have coarse (p) (h : p ∈ S) : Close X r p := le_trans (close p h) fine
  have heavy := heavy_bill h₁ h₂ hp size ap thin sub ne coarse (show 0 < L by unfold L; omega)
    ((Nat.mul_le_mul_right _ nq).trans (Nat.le_succ _))
  have pairings : Matches S (P ×ˢ P) := by
    intro p h
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (sub h)).1
    obtain ⟨x,y⟩ := mem_product.mp a
    obtain ⟨w,z⟩ := mem_product.mp b
    exact ⟨ne p h,mem_product.mpr ⟨x,z⟩,mem_product.mpr ⟨y,w⟩⟩
  have img := close_image (op := @revSpin) (C := C) (J := A) (N := n) inc
    (by omega) hp hd hr sp sub pairings close
  have small : W * (low revSpin (L^2) S).card ≤ L^2*(4*P.card^3) := by
    refine (Nat.mul_le_mul_left W (low_card _ _ _)).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ img
  have split : S.card ≤ (S \ low revSpin (L^2) S).card + (low revSpin (L^2) S).card :=
    card_le_card_sdiff_add_card
  have cost' : 16*D*L^2 < 2*W := by unfold W; omega
  have less := Nat.mul_lt_mul_of_pos_right cost' (pow_pos size 3)
  change 4*D*(S \ low revSpin (L^2) S).card ≤ 2*P.card^3 at heavy
  linarith only [Nat.mul_le_mul_left (4*W) many,Nat.mul_le_mul_left (4*D*W) split,
    Nat.mul_le_mul_left W heavy,Nat.mul_le_mul_left (4*D) small,less]

#print axioms force
end Erdos657.Geometry.Zoom
