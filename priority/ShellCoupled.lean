import ShellAdaptive
import GuardMerge

/-! # Separation can depend on the bound for the number of disks -/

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


variable {f : ℕ → ℝ}

theorem adaptive_disks (C I H D : ℕ) (hf : ∀ i, 3 ≤ f i) :
    ∃ M n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      ∃ i ≤ M, Split (horizontal σ s t) (vertical σ s t) U (f i) H D i := by
  obtain ⟨M,n,η,hη,rule⟩ := adaptive_centers C I H D
    (f := fun i => mergeScale (f i) i) (fun i => mergeScale_pos (hf i) i)
  refine ⟨M,n,η,hη,?_⟩
  intro K P U V σ s t o e a b d w
  obtain ⟨i,hi,u,hu,small,T,nt,g,S,ss,ne,loss,pos,dense⟩ := rule w
  exact ⟨i,hi,S,guard_merge_at (hf i) hu small nt g ss ne loss pos dense⟩

theorem Split.weaken (h : Split X Y U B H D M) (hb : ε ≤ B) (hm : M ≤ N) :
    Split X Y U ε H D N := by
  obtain ⟨S,A,c⟩ := h
  refine ⟨S,A,c.sub,c.loss,c.count.trans hm,c.valid,c.separate,c.cover,?_⟩
  intro y hy p hp hout
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb (c.valid p hp).2.1.le)
    (c.away y hy p hp hout)

theorem adaptive_pair (C I H D : ℕ) (hf : ∀ i, 3 ≤ f i) :
    ∃ M n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      let X := horizontal σ s t
      let Y := vertical σ s t
      ∃ i ≤ M, Split X Y U (f i) H D i ∧ Split X Y V (f i) H D i := by
  choose A m δ pos second using fun i : ℕ =>
    adaptive_disks C I H D (f := fun j => f (i+j)) (fun _ => hf _)
  have major (i) : ∃ r : ℝ, 3 ≤ r ∧ ∀ j ≤ A i, f (i+j) ≤ r := by
    obtain ⟨k,_,bound⟩ := exists_max_image (range (A i+1)) (fun j => f (i+j)) (by simp)
    exact ⟨f (i+k),hf _,fun j hj => bound j (mem_range.mpr (by omega))⟩
  choose g hg ge using major
  obtain ⟨L,n,τ,hτ,first⟩ := adaptive_disks C I H D hg
  obtain ⟨N,hN⟩ := max_prefix A L
  obtain ⟨M,hM⟩ := max_prefix m L
  obtain ⟨η,hη,h⟩ := min_prefix pos L
  refine ⟨L+N,n+M,min η τ,lt_min hη hτ,?_⟩
  intro K P U V σ s t o e a b d w X Y
  obtain ⟨i,hi,one⟩ := first
    (w.reduce (by omega) (min_le_right _ _) (Subset.refl _) w.mass le_rfl)
  obtain ⟨j,hj,two⟩ := second i (w.exchange.reduce
    ((hM i hi).trans (Nat.le_add_left _ _)) ((min_le_left _ _).trans (h i hi))
    (Subset.refl _) w.other le_rfl)
  exact ⟨i+j,Nat.add_le_add hi (hj.trans (hN i hi)),one.weaken (ge i j hj) (Nat.le_add_right _ _),
    two.weaken le_rfl (Nat.le_add_left _ _)⟩

#print axioms adaptive_pair
end Erdos657.Geometry.Shells
