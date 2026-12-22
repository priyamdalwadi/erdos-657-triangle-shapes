import ShellHeavy

/-! # A positive subdisk strictly away from the central point -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


variable {f : ℕ → ℝ}

theorem satellite (C I : ℕ) (hf : ∀ j, 0 < f j) :
    ∃ N n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      let X := horizontal σ s t
      let Y := vertical σ s t
      ∃ J ≤ N, ∃ x ∈ U, ∃ r : ℝ, 0 < r ∧
        P.card ≤ J*(ball X Y U x (f J*r)).card ∧
        5*(ball X Y U x (r/3)).card ≤ 4*U.card := by
  obtain ⟨H,m,get⟩ := shell C (I*2)
  obtain ⟨N,n,τ,hτ,rule⟩ := joint_chunk C (I+H) (f := fun j => f j/3)
    (fun j => div_pos (hf j) (by norm_num))
  refine ⟨N,n+m+I+1,min (τ/12) (1/2),by positivity,?_⟩
  intro K P U V σ s t o e a b d w X Y
  have big := w.large
  have pos : 0 < P.card := by omega
  have su : 2 ≤ U.card := by
    by_contra! h
    have h' := w.mass.trans (Nat.mul_le_mul_left I (show U.card ≤ 1 by omega))
    omega
  obtain ⟨c,hc,cent⟩ := heavy_center X Y (U := U) (card_pos.mp (by omega))
  have cut : P.card ≤ I*2*(U.erase c).card := by
    rw [card_erase_of_mem hc,mul_assoc]
    exact w.mass.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨S,sub,hm,r,hr,shells⟩ := get K P (U.erase c) (by omega) w.proper w.few
    ((erase_subset _ _).trans w.left) cut c (w.left hc) (notMem_erase _ _) σ s t w.fst w.snd
  have hs := sub.trans (erase_subset _ _)
  have le : 3*r ≤ 6*a := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by
      by_contra! h
      rw [show S.card = 0 by omega,mul_zero] at hm
      omega)
    have u := (shells z hz).1.trans (gap_in_box w.box (hs hz) hc)
    linarith only [u]
  have box : Disk X Y S c (3*r) := fun z hz => max_le_iff.mp (shells z hz).2
  have win := w.recenter (N := n) (J := I+H) (τ := τ) (by omega)
    (by linarith only [min_le_left (τ/12) (1/2 : ℝ)]) (min_le_right _ _)
    (Nat.le_add_right _ _) hc hs (hm.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    (by positivity : 0 < 3*r) le box
  obtain ⟨J,hJ,x,hx,T,ht,mt,disc⟩ := rule win
  refine ⟨J,hJ,x,hs hx,r,hr,mt.trans (Nat.mul_le_mul_left _ (card_le_card ?_)),
    cent x (hs hx) _ ((show 2*(r/3) < r by linarith).trans_le (shells x hx).1)⟩
  intro z hz
  refine mem_filter.mpr ⟨hs (ht hz),?_⟩
  exact (max_le (disc z hz).1 (disc z hz).2).trans_eq (by ring)

#print axioms satellite
end Erdos657.Geometry.Shells
