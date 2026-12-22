import AdaptivePartition
import AdaptiveRepresentative

/-!
# A bounded number of target labels in a common shift class

Keep a source if its radius is no larger than its target's radius.
For motions with nearly equal shifts, all eligible targets of one
source cell lie in a single relative disk with boundedly many labels.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}

variable {q : Plane K → Plane K} {B : ℕ}

theorem Net.gap (net : Net P X R η q) (h : Radii P X m r R)
    (hη : 0 < η) (small : η ≤ 1/8)
    (hx : x ∈ P) (hy : y ∈ P) (eq : q x = q y) :
    ‖X y-X x‖ ≤ 8*η*R x := by
  have a := net.near _ hy
  rw [← eq] at a
  have py := h.pos hy
  have px := h.pos hx
  have ry : R y ≤ 2*R x := by
    have qx : q x ∈ P := net.inside (mem_image_of_mem _ hx)
    linarith only [h.lipschitz hy qx,a,net.down x hx,mul_le_mul_of_nonneg_right small py.le,px]
  rw [norm_sub_rev] at a
  linarith only [norm_sub_le_norm_sub_add_norm_sub (X y) (X (q x)) (X x),a,net.near x hx,
    mul_le_mul_of_nonneg_left ry hη.le,mul_pos hη px]

theorem Net.wide (net : Net P X R η q) (h : Radii P X m r R) (hη : 0 < η)
    (small : η ≤ 1/32) (pack : PackingLimit (1/4) B) (hx : x ∈ P) :
    ((popBall P X x (10*η*R x)).image q).card ≤ B := by
  let T := (popBall P X x (10*η*R x)).image q
  have px := h.pos hx
  have sub : T ⊆ P.image q := image_mono q (filter_subset _ _)
  have close (z) (hz : z ∈ T) : ‖X z-X x‖ ≤ 14*η*R x := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hy,a⟩ := mem_filter.mp hy
    have ry : R y ≤ 2*R x := by
      have b := h.lipschitz hy hx
      rw [norm_sub_rev] at b
      linarith only [b,a,mul_le_mul_of_nonneg_right small px.le,px]
    linarith only [norm_sub_le_norm_sub_add_norm_sub (X (q y)) (X y) (X x),a,net.near y hy,
      mul_le_mul_of_nonneg_left ry hη.le]
  apply pack K T X (2*η*R x) (by positivity)
  · intro y hy z hz
    have a := close y hy
    rw [norm_sub_rev] at a
    linarith only [a,close z hz,norm_sub_le_norm_sub_add_norm_sub (X z) (X x) (X y),
      mul_pos hη px]
  intro y hy z hz ne
  have t := h.lipschitz hx (net.inside (sub hy))
  have b : R x ≤ 2*R y := by
    linarith only [t,close y hy,mul_le_mul_of_nonneg_right small px.le,px]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left b hη.le])
    (net.sep _ (sub hy) _ (sub hz) ne)

def candidates (P : Finset (Plane K)) (X : Plane K → ℂ) (R : Plane K → ℝ)
    (q : Plane K → Plane K) (w : ℂ) (δ : ℝ) (a : Plane K) :=
  (P.filter fun z => ∃ x ∈ P, q x = a ∧ R x ≤ R z ∧ ‖X z-X x-w‖ ≤ δ).image q

theorem candidates_bound (net : Net P X R η q) (h : Radii P X m r R)
    (hη : 0 < η) (small : η ≤ 1/32) (pack : PackingLimit (1/4) B)
    (w : ℂ) (a : Plane K) :
    (candidates P X R q w (η*r) a).card ≤ B := by
  let T := P.filter fun z => ∃ x ∈ P, q x = a ∧ R x ≤ R z ∧ ‖X z-X x-w‖ ≤ η*r
  change (T.image q).card ≤ B
  rcases T.eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp [e]
  obtain ⟨hz,x,hx,ex,sx,dx⟩ := mem_filter.mp hz
  refine (card_le_card (image_mono q ?_)).trans (net.wide h hη small pack hz)
  intro u hu
  obtain ⟨hu,y,hy,ey,_,dy⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨hu,?_⟩
  have d := net.gap h hη (by linarith) hx hy (ex.trans ey.symm)
  have b := norm_sub_le (X u-X y-w) (X z-X x-w)
  have t := norm_add_le ((X u-X y-w)-(X z-X x-w)) (X y-X x)
  rw [show (X u-X y-w)-(X z-X x-w)+(X y-X x) = X u-X z by ring] at t
  have rle : r ≤ R z := by linarith only [h.floor z hz,h.positive]
  linarith only [t,b,dx,dy,d,mul_le_mul_of_nonneg_left sx hη.le,
    mul_le_mul_of_nonneg_left rle hη.le]

variable {γ : Type} {G : Finset γ} {D' : γ → Finset (Plane K)}
    {a : γ → Plane K → Plane K} {W : ℕ}

def eligible (R : Plane K → ℝ) (a : γ → Plane K → Plane K) (g : γ) (x : Plane K) :=
  R x ≤ R (a g x)

def linked (D' : γ → Finset (Plane K)) (q : Plane K → Plane K)
    (a : γ → Plane K → Plane K) (H : Finset γ) (g : γ) (x : Plane K) :=
  ∃ h ∈ H, ∃ y ∈ D' h, q y = q x ∧ q (a h y) = q (a g x)

theorem shifted_representatives (net : Net P X R η q) (h : Radii P X m r R)
    (hη : 0 < η) (small : η ≤ 1/32) (pack : PackingLimit (1/4) B)
    (ne : A.Nonempty) (ap : A ⊆ P) (sub : ∀ g ∈ G, D' g ⊆ A)
    (dest : ∀ g ∈ G, ∀ x ∈ D' g, a g x ∈ A)
    (regular : ∀ g ∈ G, cost A q (D' g) ≤ W * ((D' g).card : ℝ)^2)
    (w : ℂ)
    (close : ∀ g ∈ G, ∀ x ∈ D' g, ‖X (a g x)-X x-w‖ ≤ η*r)
    (k : ℕ) :
    ∃ H ⊆ G, H.card ≤ (W*k^2)*B ∧
      ∀ g ∈ G, k*((D' g).filter fun x => eligible R a g x ∧ ¬ linked D' q a H g x).card ≤
        (D' g).card := by
  let l (g) (x) := q (a g x)
  let opt := candidates P X R q w (η*r)
  have incl : ∀ g ∈ G, ∀ x ∈ D' g, eligible R a g x → l g x ∈ opt (q x) := by
    intro g hg x hx ok
    exact mem_image_of_mem q (mem_filter.mpr ⟨ap (dest g hg x hx),x,
      ap (sub g hg hx),rfl,ok,close g hg x hx⟩)
  obtain ⟨H,sh,b,few⟩ := representatives_good ne opt
    (fun x _ => candidates_bound net h hη small pack w (q x)) incl sub regular k
  refine ⟨H,sh,b,?_⟩
  intro g hg
  refine (Nat.mul_le_mul_left k (card_le_card ?_)).trans (few g hg)
  intro x hx
  obtain ⟨hx,ok,no⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,l g x,⟨x,hx,ok,rfl,rfl⟩,?_⟩
  intro i hi wit
  obtain ⟨y,hy,_,eq,e⟩ := wit
  exact no ⟨i,hi,y,hy,eq,e⟩

#print axioms shifted_representatives

end Erdos657.Geometry.Grid
