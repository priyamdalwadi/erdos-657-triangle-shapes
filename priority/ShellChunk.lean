import ShellWindow

/-! # Concentration at a resolution prescribed as a function of the mass bound -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


def Chunk (P U : Finset (Plane K)) (X : Plane K → ℂ) (a : ℝ)
    (f : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ J ≤ N, ∃ x ∈ U, ∃ S ⊆ U, P.card ≤ J*S.card ∧ ∀ y ∈ S, ‖X y-X x‖ ≤ f J*a

variable {f : ℕ → ℝ}

theorem chunk_of_dense (ha : 0 < a) (hm : P.card ≤ I*U.card)
    (hc : I*J ≤ N) (hr : 4*r ≤ f (I*J)) (hs : ¬ Sparse U X (r*a) J) :
    Chunk P U X a f N := by
  unfold Sparse at hs
  push Not at hs
  obtain ⟨x,hx,h⟩ := hs
  let S := U.filter fun y => ‖X y-X x‖ ≤ 4*(r*a)
  refine ⟨I*J,hc,x,hx,S,filter_subset _ _,?_,?_⟩
  · rw [mul_assoc]
    exact hm.trans (Nat.mul_le_mul_left _ h.le)
  intro y hy
  exact (mem_filter.mp hy).2.trans (by rw [← mul_assoc]; gcongr)

theorem horizontal_chunk (C I : ℕ) (hf : ∀ i, 0 < f i) :
    ∃ N n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d → Chunk P U (horizontal σ s t) a f N := by
  obtain ⟨F,first⟩ := Bands.island_concentration C I
  let ρ := f (I*F)/4
  have hρ : 0 < ρ := div_pos (hf _) (by norm_num)
  obtain ⟨L,second⟩ := first ρ hρ
  let h := min ρ (f (I*L))/4
  have hh : 0 < h := div_pos (lt_min hρ (hf _)) (by norm_num)
  have ms (j) : 4*(min ρ (f j)/4) ≤ min ρ (f j) := by linarith
  obtain ⟨J,third⟩ := second h hh ((ms _).trans (min_le_left _ _))
  let r := min ρ (f (I*J))/4
  have hr : 0 < r := div_pos (lt_min hρ (hf _)) (by norm_num)
  obtain ⟨A,n,η,hη,last⟩ := third r hr ((ms _).trans (min_le_left _ _))
  let τ := min η (f (I*A)/4)
  have ht : 0 < τ := lt_min hη (div_pos (hf _) (by norm_num))
  refine ⟨I*F + I*L + I*J + I*A,n,τ,ht,?_⟩
  intro K P U V σ s t o e a b d w
  by_contra bad
  refine last K P U V w.large w.proper w.few w.left w.right w.apart w.mass w.other σ s t
    w.fst w.snd o e a b d τ w.rad w.rad' w.sep ht (min_le_left _ _) w.small
    w.box w.box' w.dx w.dy ?_ ?_ ?_ ?_
  · exact of_not_not fun l => bad (chunk_of_dense w.rad w.mass (by omega)
      (by unfold ρ; linarith) l)
  · exact of_not_not fun l => bad (chunk_of_dense w.rad w.mass (by omega)
      ((ms _).trans (min_le_right _ _)) l)
  · exact of_not_not fun l => bad (chunk_of_dense w.rad w.mass (by omega)
      ((ms _).trans (min_le_right _ _)) l)
  · exact of_not_not fun l => bad (chunk_of_dense w.rad w.mass (by omega)
      (by linarith only [show τ ≤ f (I*A)/4 from min_le_right _ _]) l)

#print axioms horizontal_chunk
end Erdos657.Geometry.Shells
