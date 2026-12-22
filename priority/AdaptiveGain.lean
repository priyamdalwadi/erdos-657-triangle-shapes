import AdaptiveRestrict
import GridJoinedWidth

/-!
# Positive line patch in the diffuse case

The proportion retained depends only on the distance and separation
constants. After prescribing the desired relative accuracy, the initial
sparsity threshold and tube width may be chosen accordingly.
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

theorem choose_scales {B d ε : ℝ} (hb : 0 < B) (hd : 0 < d) (he : 0 < ε) :
    ∃ η θ κ : ℝ, 0 < η ∧ 0 < θ ∧ 0 < κ ∧ θ ≤ 1/32 ∧
    16*((10+10*B/d)/η)*θ < 1 ∧
    ∀ r δ : ℝ, 0 < r → 0 < δ → δ ≤ κ*r →
    δ ≤ r/2 ∧ (10*B/d)*δ ≤ r ∧ 54*δ ≤ θ*r ∧
    6*(2*(η*δ))+192*θ*δ ≤ ε*δ := by
  let η := ε/24
  let L := 16*((10+10*B/d)/η)
  have hp : 0 < η := by unfold η; positivity
  have hl : 0 < L := by unfold L; positivity
  let θ := min (min (1/32) (ε/384)) (1/(2*L))
  let D := 10*B/d
  have ht : 0 < θ := by unfold θ; positivity
  have hD : 0 < D := by unfold D; positivity
  let κ := min (min (1/2) (1/D)) (θ/54)
  have lo : θ ≤ min (1/32) (ε/384) := min_le_left _ _
  have hi : θ ≤ 1/(2*L) := min_le_right _ _
  refine ⟨η,θ,κ,hp,ht,by unfold κ; positivity,lo.trans (min_le_left _ _),?_,?_⟩
  · have b := (le_div_iff₀ (by positivity : 0 < 2*L)).mp hi
    change L*θ < 1
    linarith only [b]
  intro r δ hr pos sh
  have k : κ ≤ min (1/2) (1/D) := min_le_left _ _
  have a := sh.trans (mul_le_mul_of_nonneg_right (k.trans (min_le_left _ _)) hr.le)
  have b := sh.trans (mul_le_mul_of_nonneg_right (k.trans (min_le_right _ _)) hr.le)
  have c := sh.trans (mul_le_mul_of_nonneg_right (show κ ≤ θ/54 from min_le_right _ _) hr.le)
  have d := lo.trans (min_le_right _ _)
  refine ⟨by linarith only [a],?_,by linarith only [c],?_⟩
  · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hD] at b
    exact (mul_comm _ _).le.trans b
  unfold η
  linarith only [mul_le_mul_of_nonneg_right d pos.le]

set_option maxHeartbeats 1600000 in
theorem line_patch (C M : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ B d ε : ℝ, 0 < B → 0 < d → 0 < ε →
    ∃ J n : ℕ, ∃ κ : ℝ, 0 < κ ∧
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ r δ : ℝ, 0 < r → 4*r ≤ d → 0 < δ → δ ≤ κ*r →
    (∀ x ∈ P, ‖X x‖ ≤ B) → Apart P X d M → Sparse P X r J →
    ApproxSquare P X (r/2) → Osc P X Y δ →
    ∃ b c : ℂ, P.card ≤ D*(nearLine P X (transverse σ s t) b c (ε*δ)).card := by
  obtain ⟨B₀,pack⟩ := packing_limit (show (0:ℝ) < 1/4 by norm_num)
  let A := 64*(M^2*C)+1
  have ha : 0 < A := Nat.succ_pos _
  refine ⟨penalty C A B₀ + 1,Nat.succ_pos _,?_⟩
  intro B d ε hb hd he
  obtain ⟨η,θ,κ,hη,ht,hk,sm,fine,scale⟩ := choose_scales hb hd he
  obtain ⟨H,j,n,hh,f⟩ := net_graph C M (toll C A) B d η θ hb hd hη ht sm fine
  obtain ⟨k,m,g⟩ := width_line C A H ha hh pack
  refine ⟨j+k,n+m,κ,hk,?_⟩
  intro K P hn hp hd' σ s t nz X Y r δ hr gap pos sh box apart sp sq osc
  obtain ⟨thin,small,tiny,gain⟩ := scale r δ hr pos sh
  have sq' : ApproxSquare P X r := by
    intro x hx y hy z hz w hw e
    exact (sq x hx y hy z hz w hw e).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  obtain ⟨U,sub,q,ℓ,R,large,size,cells,rad,net,wide⟩ := f K P (by omega) hp hd'
    σ s t (left_ne_zero_of_mul nz) r δ hr gap pos (by linarith) small box apart
    (sparse_mono sp (by omega)) sq' osc
  obtain ⟨b,c,line⟩ := g K P (by omega) hp hd' σ s t nz r δ θ (2*(η*δ))
    hr pos thin ht sm tiny (sparse_mono sp (by omega)) sq osc U sub q ℓ R large size
    cells rad net wide
  refine ⟨b,c,line.trans (Nat.mul_le_mul (Nat.le_succ _) (card_le_card ?_))⟩
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,((mem_filter.mp hx).2).trans gain⟩

#print axioms line_patch
end Erdos657.Geometry.Grid
