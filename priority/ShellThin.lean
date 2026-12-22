import ShellMany

/-! # A small subdisk meeting a prescribed population and avoiding large ambient disks -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


theorem Banded.choose {T : Finset (Plane K)} (h : Banded X Y S T) (ne : T.Nonempty) :
    ∃ o ∈ T, ∃ r : ℝ, 0 < r ∧ Disk X Y S o (3*r) ∧
      ∀ x ∈ S, ∀ c ∈ T, r ≤ gap X Y x c := by
  choose! R hR bound using h
  obtain ⟨o,ho,least⟩ := exists_min_image T R ne
  exact ⟨o,ho,R o,hR o ho,fun y hy => max_le_iff.mp (bound o ho y hy).2,
    fun y hy c hc => (least c hc).trans (bound c hc y hy).1⟩

variable {f : ℕ → ℝ}

theorem thin_disk (C I H : ℕ) (hf : ∀ j, 0 < f j) :
    ∃ N n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      let X := horizontal σ s t
      let Y := vertical σ s t
      ∀ S ⊆ U, P.card ≤ I*S.card →
      ∃ J ≤ N, ∃ x ∈ S, ∃ r : ℝ, 0 < r ∧
        P.card ≤ J*(ball X Y S x (f J*r)).card ∧
        H*(ball X Y U x (r/3)).card ≤ U.card := by
  obtain ⟨L,m,get⟩ := many_shells C I (H+1)
  obtain ⟨N,n,τ,hτ,rule⟩ := joint_chunk C (I+L) (f := fun j => f j/3)
    (fun j => div_pos (hf j) (by norm_num))
  refine ⟨N,n+m+1,min (τ/12) (1/2),by positivity,?_⟩
  intro K P U V σ s t o e a b d w X Y S ss sm
  have big := w.large
  have pos : 0 < P.card := by omega
  have ne {J : ℕ} {W : Finset (Plane K)} (h : P.card ≤ J*W.card) : W.Nonempty := by
    apply card_pos.mp
    by_contra! l
    rw [show W.card = 0 by omega,mul_zero] at h
    omega
  obtain ⟨p,hp⟩ := ne w.mass
  obtain ⟨T,ts,tm,guarded⟩ := guard_net X Y U H
  have plus := insert_subset hp ts
  obtain ⟨W,ws,wm,bands⟩ := get K P S (insert p T) (by omega) w.proper w.few
    (ss.trans w.left) sm (plus.trans w.left) ((card_insert_le _ _).trans (by omega))
    σ s t w.fst w.snd
  obtain ⟨c,hc,r,hr,box,far⟩ := bands.choose (insert_nonempty _ _)
  have cu := plus hc
  have sub := ws.trans ss
  have le : 3*r ≤ 6*a := by
    obtain ⟨z,hz⟩ := ne wm
    have u := (far z hz c hc).trans (gap_in_box w.box (sub hz) cu)
    linarith only [u]
  have win := w.recenter (N := n) (J := I+L) (τ := τ) (by omega)
    (by linarith only [min_le_left (τ/12) (1/2 : ℝ)]) (min_le_right _ _)
    (Nat.le_add_right _ _) cu sub (wm.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    (by positivity : 0 < 3*r) le box
  obtain ⟨J,hJ,x,hx,A,ha,ma,disc⟩ := rule win
  refine ⟨J,hJ,x,ws hx,r,hr,ma.trans (Nat.mul_le_mul_left _ (card_le_card ?_)),?_⟩
  · intro z hz
    refine mem_filter.mpr ⟨ws (ha hz),?_⟩
    exact (max_le (disc z hz).1 (disc z hz).2).trans_eq (by ring)
  exact guarded x (sub hx) _ fun v hv =>
    (show 2*(r/3) < r by linarith).trans_le (far x hx v (mem_insert_of_mem hv))

#print axioms thin_disk
end Erdos657.Geometry.Shells
