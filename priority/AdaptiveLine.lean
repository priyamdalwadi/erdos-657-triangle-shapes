import AdaptiveOptions

/-!
# Comparing a direct motion to a reversing representative

A domain with bounded energy reaches a fixed fraction of the local
radius at each source. Its affine height formula therefore varies
little across that source cell. Agreement of target labels and source
labels with a representative forces a common approximate line.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}

variable {q : Plane K → Plane K} {W : ℕ} {Z : Plane K → ℂ}
  {δ τ : ℝ}

theorem domain_reach (net : Net P X R η q) (h : Radii P X m r R)
    (hη : 0 < η) (small : η ≤ 1/32) (ap : A ⊆ P) (sub : D ⊆ A)
    (good : cost A q D ≤ W * (D.card : ℝ)^2) (size : W*m ≤ A.card)
    (hw : 0 < W) (hx : x ∈ D) :
    ∃ y ∈ D, R x ≤ 4*‖X y-X x‖ := by
  by_contra! short
  let S := D.image q
  let V := A.filter fun z => q z ∈ S
  have full : D.filter (fun z => q z ∈ S) = D := by
    ext z
    exact mem_filter.trans ⟨And.left,fun hz => ⟨hz,mem_image_of_mem _ hz⟩⟩
  have pop : A.card ≤ W*V.card := by
    have b := support_density sub q (fun a => a ∈ S) ⟨x,hx⟩ (show (0:ℝ) ≤ 1 by norm_num) good
      (by rw [full,one_mul])
    simp only [one_pow,one_mul] at b
    exact_mod_cast b
  have low := Nat.le_of_mul_le_mul_left (size.trans pop) hw
  have ball : V ⊆ popBall P X x (3/4*R x) := by
    intro z hz
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp e
    have px := h.pos (ap (sub hx))
    have py := h.pos (ap (sub hy))
    have t := h.lipschitz (ap (sub hy)) (ap (sub hx))
    rw [norm_sub_rev] at t
    have g := net.gap h hη (by linarith) (ap (sub hy)) (ap hz) eq
    refine mem_filter.mpr ⟨ap hz,?_⟩
    linarith only [short y hy,px,t,g,mul_le_mul_of_nonneg_right small py.le,
      norm_sub_le_norm_sub_add_norm_sub (X z) (X y) (X x)]
  have le := h.least _ (ap (sub hx)) _ (low.trans (card_le_card ball))
  linarith only [le,h.pos (ap (sub hx))]

def HeightLaw (D : Finset (Plane K)) (X Z : Plane K → ℂ) (a : Plane K → Plane K)
    (b c d : ℂ) : Prop :=
  ∀ x ∈ D, Z (a x) = b*X x + c*Z x + d

def FiberWidth (A : Finset (Plane K)) (Z : Plane K → ℂ)
    (q : Plane K → Plane K) (τ : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, q x = q y → ‖Z x-Z y‖ ≤ τ

variable {a : Plane K → Plane K} {b c d : ℂ}

theorem HeightLaw.gap (law : HeightLaw D X Z a b c d)
    (osc : ∀ x ∈ A, ∀ y ∈ A, ‖Z y-Z x‖ ≤ δ)
    (sub : D ⊆ A) (tgt : ∀ x ∈ D, a x ∈ A) (hc : ‖c‖ ≤ 2)
    (hx : x ∈ D) (hy : y ∈ D) :
    ‖b‖ * ‖X y-X x‖ ≤ 3*δ := by
  rw [← norm_mul,show b*(X y-X x) = (Z (a y)-Z (a x))-c*(Z y-Z x) by
    rw [law _ hy,law _ hx]; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have u := osc _ (sub hx) _ (sub hy)
  have v := osc _ (tgt x hx) _ (tgt y hy)
  linarith only [v,mul_le_mul hc u (norm_nonneg _) (by norm_num)]

theorem HeightLaw.transfer (law : HeightLaw D X Z a b c d)
    (net : Net P X R η q) (h : Radii P X m r R)
    (hη : 0 < η) (small : η ≤ 1/32) (ap : A ⊆ P) (sub : D ⊆ A)
    (good : cost A q D ≤ W * (D.card : ℝ)^2) (size : W*m ≤ A.card)
    (hw : 0 < W) (osc : ∀ x ∈ A, ∀ y ∈ A, ‖Z y-Z x‖ ≤ δ)
    (tgt : ∀ x ∈ D, a x ∈ A) (hc : ‖c‖ ≤ 2) (wide : FiberWidth A Z q τ)
    {z : Plane K} (hy : y ∈ D) (hx : x ∈ A) (hz : z ∈ A)
    (eq : q y = q x) (eq' : q (a y) = q z) :
    ‖Z z - (b*X x+c*Z x+d)‖ ≤ 3*τ + 96*η*δ := by
  obtain ⟨u,hu,g⟩ := domain_reach net h hη small ap sub good size hw hy
  have v := law.gap osc sub tgt hc hy hu
  have t := net.gap h hη (by linarith) (ap (sub hy)) (ap hx) eq
  have l : ‖b‖ * R y ≤ 12*δ := by
    linarith only [mul_le_mul_of_nonneg_left g (norm_nonneg b),v]
  have bound : ‖b*(X x-X y)‖ ≤ 96*η*δ := by
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_left t (norm_nonneg b),
      mul_le_mul_of_nonneg_left l hη.le]
  have err : ‖c*(Z x-Z y)‖ ≤ 2*τ := by
    rw [norm_mul]
    exact mul_le_mul hc (wide _ hx _ (sub hy) eq.symm) (norm_nonneg _) (by norm_num)
  have id : Z z - (b*X x+c*Z x+d) =
      (Z z-Z (a y)) - (b*(X x-X y) + c*(Z x-Z y)) := by rw [law _ hy]; ring
  rw [id]
  exact (norm_sub_le _ _).trans ((add_le_add (wide _ hz _ (tgt y hy) eq'.symm)
    ((norm_add_le _ _).trans (add_le_add bound err))).trans_eq (by ring))

theorem subtract_height {x y z b c d b' c' d' : ℂ} {ε : ℝ}
    (direct : z = b*x + c*y + d) (reverse : ‖z-(b'*x+c'*y+d')‖ ≤ ε)
    (gap : 1 ≤ ‖c-c'‖) :
    ‖y - (b'-b)/(c-c')*x - (d'-d)/(c-c')‖ ≤ ε := by
  have pos : c-c' ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le gap)
  refine (le_mul_of_one_le_left (norm_nonneg _) gap).trans ?_
  rw [← norm_mul,show (c-c')*(y - (b'-b)/(c-c')*x - (d'-d)/(c-c')) =
    z-(b'*x+c'*y+d') by rw [direct]; field_simp; ring]
  exact reverse

#print axioms HeightLaw.transfer
#print axioms subtract_height
end Erdos657.Geometry.Grid
