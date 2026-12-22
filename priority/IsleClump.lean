import IsleCount

/-!
# Synchronization of the two pinned projections

If a pinned projection has a heavy fiber at the chosen scale, the
opposite projection also has a heavy fiber at a comparable scale.
The proof uses properness on the original set, including for the
projection on the smaller of the two disks.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open Erdos657.Geometry.Residues
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {X : Plane K → ℂ}
  {C I J : ℕ} {r : ℝ}

def Clump (P U : Finset (Plane K)) (X : Plane K → ℂ) (r : ℝ) (D : ℕ) :=
  ∃ A ⊆ U, P.card ≤ D*A.card ∧ ∀ x ∈ A, ∀ y ∈ A, ‖X x-X y‖ ≤ 9*r

private theorem reverse_shift (h : ∀ p ∈ twinPairs U V, Close X r p) :
    ∀ p ∈ twinPairs V U, Close X r p := by
  intro p hp
  obtain ⟨hx,hy,hz,hw,eq⟩ := twinPairs_mem hp
  let q : Quad K := ((p.1.2,p.1.1),(p.2.2,p.2.1))
  have sym (a : PairSite K) : len a.swap = len a := by
    simp only [len,Prod.fst_swap,Prod.snd_swap,Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring
  have hq : q ∈ twinPairs U V := by
    refine mem_image.mpr ⟨rev q,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hy,hx⟩,mem_product.mpr ⟨hw,hz⟩⟩,?_⟩,rev_rev q⟩
    exact (sym p.1).trans (eq.trans (sym p.2))
  have u := h _ hq
  unfold Close at *
  rw [norm_sub_rev]
  exact u

theorem cross_clump (hp : Proper P) (hd : (distances P).card ≤ C*P.card) (hn : 0 < P.card)
    (hu : U ⊆ P) (hv : V ⊆ P) (su : P.card ≤ I*U.card) (sv : P.card ≤ I*V.card)
    (hr : 0 < r) (h : ∀ p ∈ twinPairs U V, Close X r p) (bad : ¬ Sparse U X r J) :
    let D := I*J + (I*J)*I*(C+1)
    Clump P U X r D ∧ Clump P V X r D := by
  unfold Sparse at bad
  push Not at bad
  obtain ⟨x,hx,s⟩ := bad
  let A := U.filter fun y => ‖X y-X x‖ ≤ 4*r
  have size : P.card ≤ (I*J)*A.card := (su.trans (Nat.mul_le_mul_left I s.le)).trans_eq
    (mul_assoc I J A.card).symm
  have cap (y) (hy : y ∈ A) (z) (hz : z ∈ A) : ‖X y-X z‖ ≤ 8*r := by
    rw [← sub_sub_sub_cancel_right (X y) (X z) (X x)]
    exact (norm_sub_le _ _).trans
      ((add_le_add (mem_filter.mp hy).2 (mem_filter.mp hz).2).trans_eq (by ring))
  obtain ⟨B,sb,sz,t,ht⟩ := island_pins hp hd hn ((filter_subset _ _).trans hu) hv size sv
  refine ⟨⟨A,filter_subset _ _,size.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),?_⟩,
    ⟨B,sb,sz.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),?_⟩⟩
  · intro y hy z hz
    exact (cap y hy z hz).trans (by linarith)
  intro y hy z hz
  obtain ⟨v,hv',ev⟩ := ht y hy
  obtain ⟨w,hw',ew⟩ := ht z hz
  have hp' : ((z,w),(v,y)) ∈ twinPairs V U := by
    refine mem_image.mpr ⟨((z,w),(y,v)),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨sb hz,(mem_filter.mp hw').1⟩,
       mem_product.mpr ⟨sb hy,(mem_filter.mp hv').1⟩⟩,?_⟩,rfl⟩
    exact ew.trans ev.symm
  have close : ‖(X y-X z)-(X v-X w)‖ ≤ r := reverse_shift h _ hp'
  calc
    _ = ‖((X y-X z)-(X v-X w))+(X v-X w)‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans
      ((add_le_add close (cap _ hv' _ hw')).trans_eq (by ring))

theorem cross_alternative (C I H : ℕ) :
    ∃ D n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P U V : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → V ⊆ P → Disjoint U V → P.card ≤ I*U.card → P.card ≤ I*V.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → (∀ p ∈ twinPairs U V, Close X r p) →
    (Clump P U X r D ∧ Clump P V X r D) ∨
    P.card^3 ≤ 2*(I^4*C) * (double H (twinPairs U V)).card := by
  obtain ⟨J,n,high⟩ := cross_double C I H
  refine ⟨I*J + (I*J)*I*(C+1),n+1,?_⟩
  intro K P U V hn hp hd hu hv dis su sv X r hr h
  by_cases a : Sparse U X r J
  · by_cases b : Sparse V X r J
    · exact Or.inr (high K P U V (by omega) hp hd hu hv dis su sv X r hr a b h)
    exact Or.inl (cross_clump hp hd (by omega) hv hu sv su hr (reverse_shift h) b).symm
  exact Or.inl (cross_clump hp hd (by omega) hu hv su sv hr h a)

#print axioms cross_alternative
end Erdos657.Geometry.Tube
