import ShellDisjoint

/-! # Bounded covers by separated disks of arbitrarily small relative population -/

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


structure Clusters (X Y : Plane K → ℂ) (U S : Finset (Plane K))
    (B : ℝ) (H D N : ℕ) (A : Finset (Plane K × ℝ)) : Prop where
  sub : S ⊆ U
  loss : D*(U \ S).card ≤ 2*U.card
  count : A.card ≤ N
  valid : ∀ p ∈ A, piece X Y U H p
  separate : Set.PairwiseDisjoint (A : Set (Plane K × ℝ)) (inside X Y S)
  cover : ∀ x ∈ S, ∃ p ∈ A, x ∈ inside X Y S p
  away : ∀ y ∈ S, ∀ p ∈ A, y ∉ inside X Y S p → B*p.2 < gap X Y y p.1

theorem clustered (hp : 0 < P.card) (hu : U ⊆ P) (hm : P.card ≤ I*U.card)
    (big : 3 ≤ B) (supply : Supply X Y P U B (I+I*D) H D N) :
    ∃ S A, Clusters X Y U S B H D N A := by
  obtain ⟨A,T,_,thin,cnt,loss,ok,cov⟩ := cover_pieces hp supply (Subset.refl U)
  let E := A.biUnion (ringSet X Y U B)
  let S := U \ (T ∪ E)
  have ss : S ⊆ U := sdiff_subset
  have rem : D*T.card ≤ U.card := by
    have hi : 0 < I := by
      by_contra! h
      rw [show I = 0 by omega,zero_mul] at hm
      omega
    apply Nat.le_of_mul_le_mul_left _ hi
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (thin.le.trans hm)
  have clear' : Clear X Y U S B A := by
    intro x hx p hpx h
    exact (mem_sdiff.mp hx).2 (mem_union_right T (mem_biUnion.mpr ⟨p,hpx,h⟩))
  obtain ⟨F,fs,pw,hit⟩ := disjoint_cover clear' ss big ok (fun x hx =>
    cov x (ss hx) (fun xt => (mem_sdiff.mp hx).2 (mem_union_left E xt)))
  refine ⟨S,F,ss,?_,?_,fun p ph => ok p (fs ph),pw,hit,
    fun y hy p ph => outer_gap clear' ss hy (fs ph)⟩
  · have le : U \ S ⊆ T ∪ E := by
      intro x hx
      exact of_not_not (fun n => (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,n⟩))
    refine (Nat.mul_le_mul_left _ ((card_le_card le).trans (card_union_le _ _))).trans ?_
    rw [mul_add,two_mul]
    exact Nat.add_le_add rem loss
  refine (card_le_card fs).trans (Nat.le_of_mul_le_mul_right ?_ hp)
  exact cnt.trans (Nat.mul_le_mul_left _ (card_le_card hu))

theorem separated_disks (C I H D : ℕ) (big : 3 ≤ B) :
    ∃ N n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      ∃ S A, Clusters (horizontal σ s t) (vertical σ s t) U S B H D N A := by
  obtain ⟨N,n,η,hη,get⟩ := isolated_in C (I+I*D) H D (f := fun _ => B) (fun _ => by linarith)
  refine ⟨N,n+1,η,hη,?_⟩
  intro K P U V σ s t o e a b d w
  have hn := w.large
  refine clustered (by omega) w.left w.mass big ?_
  intro S ss sm
  have up := w.reduce (N := n) (by omega) le_rfl (Subset.refl U)
    (w.mass.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ (I*D)))) (Nat.le_add_right _ _)
  obtain ⟨J,hJ,x,hx,r,hr,mass,small,cost⟩ := get up S ss sm
  have le : r ≤ B*r := by nlinarith
  refine ⟨(x,r),⟨ss hx,hr,(Nat.mul_le_mul_left _ (card_le_card (ball_mono le))).trans small⟩,
    mass.trans (Nat.mul_le_mul_right _ hJ),?_⟩
  unfold ringSet inside
  dsimp only
  rw [card_sdiff_of_subset (ball_mono le),Nat.mul_sub]
  omega

#print axioms separated_disks
end Erdos657.Geometry.Shells
