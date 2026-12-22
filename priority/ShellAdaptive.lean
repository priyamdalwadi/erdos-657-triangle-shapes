import ShellTypical

/-! # The dense neighborhood selection at prescribed resolutions -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}
  {T : Finset (Plane K)} {A : Finset (Plane K × ℝ)} {p q : Plane K × ℝ}


theorem antitone_minorant {g : ℕ → ℝ} (hg : ∀ i, 0 < g i) :
    ∃ f : ℕ → ℝ, Antitone f ∧ (∀ i, 0 < f i) ∧ ∀ i, f i ≤ g i := by
  let r (i : ℕ) := range (i+1)
  have inc (i : ℕ) : i ∈ r i := mem_range.mpr (Nat.lt_succ_self _)
  let f (i) := (r i).inf' ⟨i,inc i⟩ g
  refine ⟨f,?_,?_,fun i => inf'_le _ (inc i)⟩
  · intro i j h
    exact le_inf' _ _ fun a ha => inf'_le g ((range_mono (Nat.succ_le_succ h)) ha)
  intro i
  obtain ⟨j,_,eq⟩ := exists_min_image (r i) g ⟨i,inc i⟩
  exact (hg j).trans_le (le_inf' _ _ eq)

theorem reaches {i : ℕ} (hi : i < P.card) (h₁ : s.1 ≠ 0)
    (hx : x ∈ frequent (horizontal σ s t) (vertical σ s t) P U T r i) :
    0 < reach (horizontal σ s t) (vertical σ s t) T x := by
  let X := horizontal σ s t
  let Y := vertical σ s t
  by_contra! l
  have eq : reach X Y T x = 0 := le_antisymm l (reach_pos _ _ _ _)
  have sub : localBall X Y U T r x ⊆ {x} := by
    intro y hy
    have e : gap X Y y x ≤ r*reach X Y T x := (mem_filter.mp hy).2
    rw [eq,mul_zero] at e
    exact mem_singleton.mpr (Classical.byContradiction fun ne =>
      (gap_positive σ h₁ t ne).not_ge e)
  have le := ((mem_filter.mp hx).2.trans (Nat.mul_le_mul_left i (card_le_card sub)))
  rw [card_singleton,mul_one] at le
  exact hi.not_ge le

variable {f : ℕ → ℝ}

theorem adaptive_centers (C I H D : ℕ) (hf : ∀ i, 0 < f i) :
    ∃ M n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      let X := horizontal σ s t
      let Y := vertical σ s t
      ∃ i ≤ M, ∃ t : ℝ, 0 < t ∧ t ≤ f i ∧
        ∃ T : Finset (Plane K), T.Nonempty ∧ Guards X Y U T H ∧
        ∃ S ⊆ U, U.Nonempty ∧ D*(U \ S).card ≤ U.card ∧
          (∀ x ∈ S, 0 < reach X Y T x) ∧
          ∀ x ∈ S, U.card ≤ i*(localBall X Y U T t x).card := by
  obtain ⟨g,dec,pg,sm⟩ := antitone_minorant hf
  obtain ⟨M,n,η,hη,test⟩ := typical_scale C I (H+1) D pg dec
  refine ⟨M,n+M+1,η,hη,?_⟩
  intro K P U V σ s t o e a b d w X Y
  have large := w.large
  have pos : 0 < I*U.card := (show 0 < P.card by omega).trans_le w.mass
  have hI : 0 < I := Nat.pos_of_mul_pos_right pos
  have hu : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  obtain ⟨p,hp⟩ := hu
  obtain ⟨T,sub,cnt,guarded⟩ := guard_net X Y U H
  obtain ⟨i,hi,loss⟩ := test
    (w.reduce (by omega) le_rfl (Subset.refl _) w.mass le_rfl)
    (insert p T) (insert_subset hp sub) (insert_nonempty _ _) ((card_insert_le _ _).trans (by omega))
  let S := frequent X Y P U (insert p T) (g i) i
  refine ⟨i,hi,g i,pg _,sm _,insert p T,insert_nonempty _ _,
    fun x hx r far => guarded x hx r (fun z hz => far z (mem_insert_of_mem hz)),
    S,filter_subset _ _,⟨p,hp⟩,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hI
    rw [← mul_assoc]
    exact loss.le.trans w.mass
  · exact fun _ hx => reaches (by omega) w.fst hx
  exact fun _ hx => (card_le_card w.left).trans (mem_filter.mp hx).2

#print axioms adaptive_centers
end Erdos657.Geometry.Shells
