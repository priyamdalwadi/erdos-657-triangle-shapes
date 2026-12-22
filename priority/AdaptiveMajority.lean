import AdaptiveMinimal
import AdaptiveTube
import TubeExact

/-!
# Improving a nearly minimal tube on a large sample

One sparsity bound gives a lower slope bound on every majority.
The finer sparsity bound permits the relative improvement on that majority.
-/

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

variable {Y : Plane K → ℂ} {a b : ℂ} {d w : ℝ}

theorem small_shift (tube : Tube.Tube A X Y a b w) (hx : x ∈ A) (hy : y ∈ A) :
    ‖(Y y-Y x)-a*(X y-X x)‖ ≤ 2*w := by
  rw [show (Y y-Y x)-a*(X y-X x) = (Y y-a*X y-b)-(Y x-a*X x-b) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add (tube _ hy) (tube _ hx)).trans_eq (two_mul _).symm)

theorem majority_slope (ne : A.Nonempty) (hd : 0 < d)
    (apart : Apart A X d 2) (sm : δ ≤ d/8) (le : w ≤ δ)
    (init : Tube.Tube A X Y 1 0 δ) (tube : Tube.Tube A X Y a b w) :
    1/2 ≤ ‖a‖ := by
  obtain ⟨x,hx⟩ := ne
  have many := apart x hx
  have pos := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.filter fun y => d ≤ ‖X y-X x‖).card by omega)
  obtain ⟨hy,far⟩ := mem_filter.mp hy
  have close : ‖1-a‖ ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ hd
    refine (mul_le_mul_of_nonneg_left far (norm_nonneg _)).trans ?_
    rw [← norm_mul,show (1-a)*(X y-X x) =
      ((Y y-Y x)-a*(X y-X x))-((Y y-Y x)-1*(X y-X x)) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add (small_shift tube hx hy)
      (small_shift init hx hy)).trans (by linarith only [sm,le]))
  have h := norm_add_le (1-a) a
  rw [sub_add_cancel,norm_one] at h
  linarith only [h,close]

theorem majority_apart (sub : A ⊆ P) (many : P.card ≤ 2*A.card)
    (hd : 0 < d) (sp : Sparse P X d 4) : Apart A X d 2 := by
  have sp' : Sparse A X d 2 := sparse_restrict sub (by decide : 0 < 2) many sp le_rfl
  intro x hx
  refine (sparse_apart sp' x hx).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro y hy
  obtain ⟨hy,gap⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,by linarith only [gap,hd]⟩

set_option maxHeartbeats 1600000 in
theorem minimal_gain (C : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ B d η : ℝ, 0 < B → 0 < d → 0 < η → η ≤ 1 →
    ∃ J n : ℕ, ∀ r : ℝ, 0 < r → 4*r ≤ d →
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ τ →
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    (∀ x ∈ P, ‖X x‖ ≤ B) → Sparse P X d 4 → Sparse P X r J → Tube.Tube P X Y 1 0 δ →
    ∃ w : ℝ, 0 < w ∧ w ≤ δ ∧ ∃ c e : ℂ,
      P.card ≤ D*(nearLine P X Y c e (η*w)).card ∧
      2*(nearLine P X Y c e (w/10)).card < P.card := by
  obtain ⟨D,hD,gain⟩ := diffuse_tube (C*2+1) 2
  obtain ⟨n₀,exact_line⟩ := no_exact_tube C
  refine ⟨2*D,by positivity,?_⟩
  intro B d η hb hd he _
  obtain ⟨J,n,κ,hk,f⟩ := gain B d η hb hd he
  refine ⟨2*J,n₀+2*n+1,?_⟩
  intro r hr gap
  let τ := min (d/8) (κ*(1/2)*r^2)
  refine ⟨τ,by unfold τ; positivity,?_⟩
  intro δ _ small K P hn hp hd' σ s t nz X Y box sp sp' init
  have no := exact_line K P (by omega) hp hd' σ s t nz
  obtain ⟨w,pos,le,A,sub,many,a,b,tube,low⟩ :=
    minimal_tube (by decide : 0 < 2) (by omega : 0 < P.card)
      (fun a b V hv sz => no V hv sz a b) init
  have apart := majority_apart sub many hd sp
  have init' : Tube.Tube A X Y 1 0 δ := fun x hx => init _ (sub hx)
  have ha := majority_slope (card_pos.mp (by omega)) hd apart
    (small.trans (min_le_left _ _)) le init' tube
  have wa : w ≤ κ*‖a‖*r^2 := (le.trans (small.trans (min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hk.le) (sq_nonneg _))
  have hp' : Proper A := fun x hx y hy z hz => hp x (sub hx) y (sub hy) z (sub hz)
  have sparse : Sparse A X r J :=
    sparse_restrict sub (by decide : 0 < 2) many sp' le_rfl
  obtain ⟨c,e,large⟩ := f K A (by omega) hp' (restrict_distance_bound sub hd' many)
    σ s t nz r w hr gap pos (fun x hx => box x (sub hx)) apart sparse a b wa tube
  refine ⟨w,pos,le,c,e,?_,?_⟩
  · rw [mul_assoc]
    exact many.trans (Nat.mul_le_mul_left _ (large.trans
      (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub)))))
  · apply lt_of_not_ge
    intro h
    exact low c e _ (filter_subset _ _) h (fun x hx => (mem_filter.mp hx).2)

#print axioms minimal_gain
end Erdos657.Geometry.Grid
