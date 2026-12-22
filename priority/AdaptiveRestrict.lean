import GridJoinedEligible
import AdaptiveSelect

/-! # Passing the fine-scale comparison estimates to a large patch -/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}


variable {S T : Finset (Quad K)} {op : Quad K → Turn K} {f : Plane K → Plane K}
  {q : Plane K → Plane K} {B W H : ℕ} {δ u τ : ℝ}
open Erdos657.Derivative
variable {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}

variable {M : ℕ}

theorem sparse_restrict (sub : A ⊆ P) (hm : 0 < M) (large : P.card ≤ M*A.card)
    (sp : Sparse P X r (M*J)) (le : u ≤ r) : Sparse A X u J := by
  intro x hx
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [← mul_assoc]
  refine le_trans ?_ ((sp x (sub hx)).trans large)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨sub hy,by linarith only [h,le]⟩

theorem sparse_apart (sp : Sparse A X r 2) : Apart A X (8*(r/2)) 2 := by
  intro x hx
  let T := A.filter fun y => ‖X y-X x‖ ≤ 4*r
  have b : 2*T.card ≤ A.card := sp x hx
  have sub : A \ T ⊆ A.filter fun y => 8*(r/2) ≤ ‖X y-X x‖ := by
    intro y hy
    obtain ⟨hy,ht⟩ := mem_sdiff.mp hy
    have h := lt_of_not_ge (fun l => ht (mem_filter.mpr ⟨hy,l⟩))
    exact mem_filter.mpr ⟨hy,by linarith⟩
  have sum := card_sdiff_add_card_eq_card (show T ⊆ A from filter_subset _ _)
  exact le_trans (by omega : A.card ≤ 2*(A \ T).card) (Nat.mul_le_mul_left _ (card_le_card sub))

theorem restrict_distance_bound (sub : A ⊆ P)
    (hd : (distances P).card ≤ C * P.card) (large : P.card ≤ M*A.card) :
    (distances A).card ≤ (C*M+1)*A.card := by
  have d : distances A ⊆ distances P := by
    intro v hv
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨e,product_subset_product sub sub he,rfl⟩⟩
  exact (card_le_card d).trans (hd.trans ((Nat.mul_le_mul_left _ large).trans
    ((mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))))

def toll (C M : ℕ) := 128*(2^2*(C*M+1))

def penalty (C M B : ℕ) :=
  M * ((divisor (32*(2^2*(C*M+1))) (toll C M) B)^2*(toll C M))

set_option maxHeartbeats 1300000 in
theorem width_line (C M H : ℕ) (hm : 0 < M) (hk : 0 < H)
    (pack : PackingLimit (1/4) B) :
    ∃ J n : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    ∀ r δ η τ : ℝ, 0 < r → 0 < δ → δ ≤ r/2 → 0 < η → η ≤ 1/32 → 54*δ ≤ η*r →
    Sparse P X r J → ApproxSquare P X (r/2) → Osc P X (vertical σ s t) δ →
    ∀ A ⊆ P, ∀ (q : Plane K → Plane K) m R, P.card ≤ M*A.card → toll C M*m ≤ A.card →
    (P.image q).card ≤ H → Radii P X m r R → Net P X R η q →
    FiberWidth A (transverse σ s t) q τ →
    ∃ b d : ℂ, P.card ≤ penalty C M B *
      (nearLine P X (transverse σ s t) b d (6*τ+192*η*δ)).card := by
  obtain ⟨J,n,f⟩ := eligible_regular (C*M+1) 2 H hk
  refine ⟨M*(J+2),M*(n+1),?_⟩
  intro K P hn hp hd σ s t nz X r δ η τ hr pos thin hη small fine sp sq osc
    A sub q m R large size width rad net wide
  have hn' := Nat.le_of_mul_le_mul_left (hn.trans large) hm
  have hp' : Proper A := fun x hx y hy z hz => hp x (sub hx) y (sub hy) z (sub hz)
  have hd' := restrict_distance_bound sub hd large
  have sp' : Sparse A X (r/2) J :=
    sparse_mono (sparse_restrict sub hm large sp (show r/2 ≤ r by linarith)) (by omega)
  have ap : Apart A X (8*(r/2)) 2 :=
    sparse_apart (sparse_mono (sparse_restrict sub hm large sp le_rfl) (by omega))
  have sq' : ApproxSquare A X (r/2) :=
    fun x hx y hy z hz w hw => sq x (sub hx) y (sub hy) z (sub hz) w (sub hw)
  have osc' : Osc A X (vertical σ s t) δ :=
    fun x hx y hy => osc x (sub hx) y (sub hy)
  have many := f K A (by omega) hp' hd' X (r/2) (by positivity) sp' sq'
    (8*(r/2)) (by positivity) ap R q ((card_le_card (image_mono _ sub)).trans width)
  obtain ⟨b,d,line⟩ := line_of_regular net rad hη small pack pos fine thin nz
    (card_pos.mp (by omega)) sub hp' osc' size (by positivity) wide many
  refine ⟨b,d,?_⟩
  unfold penalty toll
  rw [mul_assoc]
  refine large.trans (Nat.mul_le_mul_left _ (line.trans (Nat.mul_le_mul_left _ ?_)))
  exact card_le_card (filter_subset_filter _ sub)

#print axioms width_line
end Erdos657.Geometry.Grid
