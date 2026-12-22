import ShellIsolate

/-! # Finitely many centers detect every disk above a given mass -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


def Guards (X Y : Plane K → ℂ) (U T : Finset (Plane K)) (H : ℕ) : Prop :=
  ∀ x ∈ U, ∀ r : ℝ, (∀ o ∈ T, 2*r < gap X Y x o) →
    H*(ball X Y U x r).card ≤ U.card

theorem guard_net (X Y : Plane K → ℂ) (U : Finset (Plane K)) (H : ℕ) :
    ∃ T ⊆ U, T.card ≤ H ∧ Guards X Y U T H := by
  let R (p : Plane K × Plane K) := gap X Y p.2 p.1
  let B (p : Plane K × Plane K) := ball X Y U p.1 (R p)
  let A := (U ×ˢ U).filter fun p => U.card < H*(B p).card
  have ne (p) (h : p ∈ A) : (B p).Nonempty := by
    have e : U.card < H*(B p).card := (mem_filter.mp h).2
    apply card_pos.mp
    by_contra! l
    rw [show (B p).card = 0 by omega,mul_zero] at e
    omega
  obtain ⟨D,sub,pw,cover⟩ := Grid.greedy_disks A R B ne
  have size : D.card ≤ H := by
    rcases D.eq_empty_or_nonempty with hd|hd
    · simp [hd]
    obtain ⟨p,hp⟩ := hd
    have pos := card_pos.mpr ((ne p (sub hp)).mono (show B p ⊆ U from ball_subset))
    have ru : D.biUnion B ⊆ U := biUnion_subset.mpr fun _ _ => ball_subset
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      D.card*U.card = ∑ _ ∈ D, U.card := by simp
      _ ≤ ∑ q ∈ D, H*(B q).card := sum_le_sum fun q hq => (mem_filter.mp (sub hq)).2.le
      _ = H*(D.biUnion B).card := by rw [← mul_sum,card_biUnion pw]
      _ ≤ H*U.card := Nat.mul_le_mul_left _ (card_le_card ru)
  refine ⟨D.image Prod.fst,image_subset_iff.mpr (fun p hp =>
    (mem_product.mp (mem_filter.mp (sub hp)).1).1),card_image_le.trans size,?_⟩
  intro x hx r far
  by_contra! rich
  have zpos : 0 < (ball X Y U x r).card := by
    by_contra! l
    rw [show (ball X Y U x r).card = 0 by omega,mul_zero] at rich
    omega
  obtain ⟨y,hy,h⟩ := exists_max_image _ (fun y => gap X Y y x) (card_pos.mp zpos)
  have inA : (x,y) ∈ A :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx,ball_subset hy⟩,rich.trans_le
      (Nat.mul_le_mul_left _ (card_le_card fun z hz => mem_filter.mpr ⟨ball_subset hz,h z hz⟩))⟩
  obtain ⟨p,hp,small,z,hz,hz'⟩ := cover _ inA
  have le : R (x,y) ≤ r := (mem_filter.mp hy).2
  exact (far p.1 (mem_image_of_mem _ hp)).not_ge
    ((gap_triangle X Y x z p.1).trans (by
      rw [two_mul,gap_comm X Y x z]
      exact add_le_add ((mem_filter.mp hz').2.trans le) ((mem_filter.mp hz).2.trans
        (small.trans le))))

#print axioms guard_net
end Erdos657.Geometry.Shells
