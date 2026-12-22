import GridJoinedAnchor

/-! # A uniform exceptional set for the reversing orientation -/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


def flips (P : Finset (Plane K)) (X : Plane K → ℂ) (r : ℝ) (H : ℕ) :=
  (aligned P X r).image revSpin |>.filter fun g => H < (sites P mirror g).card

def missed (P : Finset (Plane K)) (X : Plane K → ℂ) (r : ℝ) (H D : ℕ) :=
  low revSpin (H^2) (aligned P X r) ∪
    ((cycles P P).filter fun p => rank P X p.1.1 p.1.2 ≤ P.card / (2*D))

theorem missed_sub : missed P X r H D ⊆ cycles P P :=
  union_subset ((filter_subset _ _).trans aligned_sub) (filter_subset _ _)

theorem flips_unit (h : g ∈ flips P X r H) : ‖(g.1 : ℂ)‖ = 1 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  exact reverse_action.unit (aligned_sub hp) (distinct hp)

theorem flips_cover (pa : p ∈ aligned P X r) (cost : p ∉ missed P X r H D) :
    revSpin p ∈ flips P X r H := by
  refine mem_filter.mpr ⟨mem_image_of_mem _ pa,lt_of_not_ge fun le => cost ?_⟩
  exact mem_union_left _ (mem_filter.mpr ⟨pa,
    (sites_sq reverse_action _).trans (Nat.pow_le_pow_left le _)⟩)

theorem missed_gap (pa : p ∈ aligned P X r) (cost : p ∉ missed P X r H D)
    (sp : Sparse P X r (2*D)) (thin : δ ≤ r) (hD : 0 < D) :
    4*δ ≤ ‖X p.1.2-X p.1.1‖ := by
  by_contra! close
  apply cost
  obtain ⟨a,_⟩ := mem_product.mp (mem_filter.mp (aligned_sub pa)).1
  obtain ⟨hx,_⟩ := mem_product.mp a
  refine mem_union_right _ (mem_filter.mpr ⟨aligned_sub pa,?_⟩)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*D)).mpr
  rw [mul_comm]
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (sp _ hx)
  intro z hz
  obtain ⟨hz,l⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,l.trans (by linarith only [close,thin])⟩

theorem missed_limit (C H D : ℕ) :
    ∃ J n : ℕ, 2*D ≤ J ∧ ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → Sparse P X r J →
    D * (missed P X r H D).card ≤ P.card^3 := by
  let W := 2*D*(4*H^2)
  obtain ⟨j,n,inc⟩ := rev_marked_image C (W+1)
  refine ⟨j+2*D,n,by omega,?_⟩
  intro K P hn hp hd X r hr sp
  let A := low revSpin (H^2) (aligned P X r)
  have low : 2*D*A.card ≤ P.card^3 := by
    have h : (W+1)*A.card ≤ 4*H^2*P.card^3 :=
      low_cost (op := @revSpin) (C := C) (N := n) (J := j) inc hn hp hd hr
        (sparse_mono sp (by omega)) _
    by_cases pos : 0 < 4*H^2
    · apply Nat.le_of_mul_le_mul_left _ pos
      exact le_trans (by unfold W; rw [add_mul]; nlinarith only [Nat.zero_le A.card]) h
    have eq : 4*H^2 = 0 := by omega
    unfold W at h
    rw [eq] at h
    simp at h
    simp [h]
  have high := Nat.mul_le_mul_left (2*D) (small_rank hp X (P.card/(2*D)))
  have cap : 2*D*(P.card/(2*D)*P.card^2) ≤ P.card^3 := by
    rw [← mul_assoc,show P.card^3 = P.card * P.card^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  have split : 2*D*(missed P X r H D).card ≤ _ :=
    (Nat.mul_le_mul_left _ (card_union_le _ _)).trans_eq (mul_add _ _ _)
  have le := split.trans (Nat.add_le_add low (high.trans cap))
  rw [mul_assoc] at le
  omega

#print axioms missed_limit
end Erdos657.Geometry.Grid
