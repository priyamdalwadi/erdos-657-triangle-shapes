import IsleShift

/-!
# Simultaneous high multiplicities across two disks

Work only with matches internal to one of the two populations.
The marked-incidence bound therefore requires dispersion on each
of the two disks separately.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open Erdos657.Geometry.Residues
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {X : Plane K → ℂ}
  {C I J N W : ℕ} {r : ℝ}

theorem cross_mark_size (hu : U ⊆ P) (hv : V ⊆ P) (hr : 0 < r)
    (sp : Sparse U X r (2*J)) (sq : Sparse V X r (2*J)) (b : Offset) (u : ℤ × ℤ) :
    J * (((U ×ˢ U) ∪ (V ×ˢ V)).filter fun p => mark X r b p = u).card ≤ P.card^2 := by
  have a := (mark_size hr sp b u).trans (Nat.pow_le_pow_left (card_le_card hu) _)
  have c := (mark_size hr sq b u).trans (Nat.pow_le_pow_left (card_le_card hv) _)
  rw [filter_union]
  refine (Nat.mul_le_mul_left J (card_union_le _ _)).trans ?_
  linarith only [a,c]

variable {op : ∀ {K : Subfield ℝ}, Quad K → Turn K}

theorem cross_image (inc : Counts (@op) C W J N) (hn : N ≤ P.card)
    (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V) (hr : 0 < r)
    (sp : Sparse U X r (2*J)) (sq : Sparse V X r (2*J))
    (h : ∀ p ∈ twinPairs U V, Close X r p) :
    W * ((twinPairs U V).image op).card ≤ 4 * P.card^3 := by
  let S := twinPairs U V
  let L := (U ×ˢ U) ∪ (V ×ˢ V)
  have sub : L ⊆ P ×ˢ P := union_subset (product_subset_product hu hu)
    (product_subset_product hv hv)
  have m : Matches S L := by
    intro p hp'
    obtain ⟨hx,hy,hz,hw,_⟩ := twinPairs_mem hp'
    refine ⟨?_,mem_union_left _ (mem_product.mpr ⟨hx,hz⟩),
      mem_union_right _ (mem_product.mpr ⟨hy,hw⟩)⟩
    intro e
    exact disjoint_left.mp dis (e ▸ hx) hy
  let B : Finset Offset := univ
  let T := fun b => S.filter fun p => mark X r b (p.1.1,p.2.2) = mark X r b (p.1.2,p.2.1)
  have cover : S.image op ⊆ B.biUnion (fun b => (T b).image op) := by
    intro g hg
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hg
    obtain ⟨b,e⟩ := mesh_close hr (h p hp')
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨hp',e⟩)⟩
  refine (Nat.mul_le_mul_left W ((card_le_card cover).trans card_biUnion_le)).trans ?_
  have size : B.card = 4 := by simp [B,Offset]
  rw [mul_sum,← size,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun b _ => ?_
  refine inc K P hn hp hd L sub _ (mark X r b) ?_ _
    ((filter_subset _ _).trans (twinPairs_sub hu hv)) (fun p h => m p (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  intro u
  convert cross_mark_size hu hv hr sp sq b u using 1
  congr! 4

theorem cross_double (C I H : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P U V : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → V ⊆ P → Disjoint U V → P.card ≤ I*U.card → P.card ≤ I*V.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → Sparse U X r J → Sparse V X r J →
    (∀ p ∈ twinPairs U V, Close X r p) →
    P.card^3 ≤ 2*(I^4*C) * (double H (twinPairs U V)).card := by
  let D := I^4*C
  let W := 16*D*H+1
  obtain ⟨j,n,f⟩ := marked_image C W
  obtain ⟨k,m,g⟩ := rev_marked_image C W
  refine ⟨2*j+2*k,n+m+1,?_⟩
  intro K P U V hn hp hd hu hv dis su sv X r hr sp sq same
  let S := twinPairs U V
  have a : W * (low spin H S).card ≤ 4*H*P.card^3 := by
    have u := cross_image (op := @spin) (C := C) (J := j) (N := n) f (by omega)
      hp hd hu hv dis hr (sparse_mono sp (by omega)) (sparse_mono sq (by omega)) same
    refine (Nat.mul_le_mul_left W (low_card _ _ _)).trans ?_
    rw [mul_left_comm W H,show 4*H*P.card^3 = H*(4*P.card^3) by ring]
    exact Nat.mul_le_mul_left _ u
  have b : W * (low revSpin H S).card ≤ 4*H*P.card^3 := by
    have u := cross_image (op := @revSpin) (C := C) (J := k) (N := m) g (by omega)
      hp hd hu hv dis hr (sparse_mono sp (by omega)) (sparse_mono sq (by omega)) same
    refine (Nat.mul_le_mul_left W (low_card _ _ _)).trans ?_
    rw [mul_left_comm W H,show 4*H*P.card^3 = H*(4*P.card^3) by ring]
    exact Nat.mul_le_mul_left _ u
  have many : P.card^3 ≤ D*S.card := cross_lower hu hv dis hd (by omega) su sv
  have split : S.card ≤ (double H S).card + ((low spin H S).card + (low revSpin H S).card) :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add le_rfl (card_union_le _ _))
  change P.card^3 ≤ 2*D * (double H S).card
  apply Nat.le_of_mul_le_mul_left _ (show 0 < W by unfold W; omega)
  have le : 16*D*H ≤ W := by unfold W; omega
  linarith only [Nat.mul_le_mul_left (2*D) a,Nat.mul_le_mul_left (2*D) b,
    Nat.mul_le_mul_left (2*W) many,Nat.mul_le_mul_left (2*D*W) split,
    Nat.mul_le_mul_right (P.card^3) le]

#print axioms cross_double
end Erdos657.Geometry.Tube
