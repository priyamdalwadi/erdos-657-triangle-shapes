import GeoTreeDirections
import IslandForceProjection

/-!
# Equal true lengths are near-translations in a visible projection

The coordinates are split coordinates. The scalar rank is computed on
rounded centers after applying the differential of the product along
the chord between sibling clusters.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Lower Erdos657.Reduction Erdos657.Geometry.IslandForce
open scoped Classical

variable {K : Subfield ℝ} {P U V D : Finset (Plane K)}
  {X Y Z F H : Plane K → ℂ} {E : Plane K → ℝ} {ω u v : ℂ} {δ A M : ℝ}
  {x y z w : Plane K} {b : Plane K → Plane K}

theorem projected_difference (h : ‖Y y-Y x-v‖ ≤ δ) (h' : ‖X w-X z-u‖ ≤ δ)
    (eq : (X y-X x)*(Y y-Y x) = (X w-X z)*(Y w-Y z)) :
    ‖(Erdos657.Geometry.IslandForce.proj X Y u v w-Erdos657.Geometry.IslandForce.proj X Y u v y) - (Erdos657.Geometry.IslandForce.proj X Y u v z-Erdos657.Geometry.IslandForce.proj X Y u v x)‖ ≤
      δ*(Erdos657.Geometry.IslandForce.span X Y x z + Erdos657.Geometry.IslandForce.span X Y y w) := by
  rw [norm_sub_rev]
  have id : (Erdos657.Geometry.IslandForce.proj X Y u v z-Erdos657.Geometry.IslandForce.proj X Y u v x) - (Erdos657.Geometry.IslandForce.proj X Y u v w-Erdos657.Geometry.IslandForce.proj X Y u v y) =
      (Y y-Y x-v)*((X w-X y)-(X z-X x))+(X w-X z-u)*((Y w-Y y)-(Y z-Y x)) := by
    unfold Erdos657.Geometry.IslandForce.proj
    linear_combination eq
  rw [id]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hd : 0 ≤ δ := (norm_nonneg _).trans h
  exact (add_le_add (mul_le_mul h (norm_sub_le _ _) (norm_nonneg _) hd)
    (mul_le_mul h' (norm_sub_le _ _) (norm_nonneg _) hd)).trans_eq (by unfold Erdos657.Geometry.IslandForce.span; ring)

theorem scalar_difference (unit : ‖ω‖ ≤ 1) (x z y w : Plane K) :
    |(project ω Z w-project ω Z y)-(project ω Z z-project ω Z x)| ≤
      ‖(Z w-Z y)-(Z z-Z x)‖ := by
  unfold project
  rw [← Complex.sub_re,← Complex.sub_re,← Complex.sub_re,← mul_sub,← mul_sub,← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) unit

private theorem perturbed {s t p q : ℂ} {a b c : ℝ}
    (h : ‖s-p‖ ≤ a) (j : ‖t-q‖ ≤ b) (z : ‖p-q‖ ≤ c) :
    ‖s-t‖ ≤ a+b+c := by
  have l := (norm_sub_le _ _).trans (add_le_add h j)
  have m := (norm_add_le _ _).trans (add_le_add l z)
  rwa [show (s-p)-(t-q)+(p-q) = s-t by ring] at m

theorem visible_shadow (sub : D ⊆ U) (tgt : ∀ x ∈ D, b x ∈ V)
    (su : U ⊆ P) (sv : V ⊆ P) (unit : ‖ω‖ ≤ 1)
    (law : ∀ x ∈ D, ∀ z ∈ D, (X (b x)-X x)*(Y (b x)-Y x) = (X (b z)-X z)*(Y (b z)-Y z))
    (chord : parallel U V X Y u v δ)
    (err : ∀ x ∈ P, 2*‖Erdos657.Geometry.IslandForce.proj X Y u v x-Z x‖ ≤ E x)
    (vis : ∀ x ∈ P, ∀ y ∈ P, 16*δ*Erdos657.Geometry.IslandForce.span X Y x y ≤ E x + E y + |project ω Z y-project ω Z x|) :
    Shadow D b (project ω Z) E := by
  let T := Erdos657.Geometry.IslandForce.proj X Y u v
  have round (x : Plane K) (hx : x ∈ P) (y : Plane K) (hy : y ∈ P) :
      ‖(Z y-Z x)-(T y-T x)‖ ≤ (E x + E y)/2 := by
    rw [norm_sub_rev]
    refine (gap_error T Z x y).trans ?_
    unfold roundError T
    linarith only [err x hx,err y hy]
  intro x hx y hy
  have xt := sv (tgt _ hx)
  have yt := sv (tgt _ hy)
  have xs := su (sub hx)
  have ys := su (sub hy)
  have h := projected_difference (chord _ (sub hx) _ (tgt _ hx)).2
    (chord _ (sub hy) _ (tgt _ hy)).1 (law x hx y hy)
  have bound := (scalar_difference (Z := Z) unit x y (b x) (b y)).trans
    (perturbed (round _ xt _ yt) (round _ xs _ ys) h)
  have tri := abs_sub_le (project ω Z (b y)-project ω Z (b x))
    (project ω Z y-project ω Z x) 0
  rw [sub_zero,sub_zero] at tri
  have nn (x : Plane K) (hx : x ∈ P) : 0 ≤ E x :=
    (mul_nonneg (by norm_num) (norm_nonneg _)).trans (err x hx)
  linarith only [bound,tri,vis x xs y ys,vis _ xt _ yt,nn _ xt,nn _ yt,nn _ xs,nn _ ys,
    abs_nonneg (project ω Z y-project ω Z x)]

def envelope (X Y F H : Plane K → ℂ) (u v : ℂ) (x : Plane K) :=
  2*(1+‖u‖+‖v‖)*(‖X x-F x‖+‖Y x-H x‖)

theorem envelope_error (X Y F H : Plane K → ℂ) (u v : ℂ) (x : Plane K) :
    2*‖Erdos657.Geometry.IslandForce.proj X Y u v x-Erdos657.Geometry.IslandForce.proj F H u v x‖ ≤ envelope X Y F H u v x := by
  rw [show Erdos657.Geometry.IslandForce.proj X Y u v x-Erdos657.Geometry.IslandForce.proj F H u v x =
    v*(X x-F x) + u*(Y x-H x) by unfold Erdos657.Geometry.IslandForce.proj; ring]
  have h := norm_add_le (v*(X x-F x)) (u*(Y x-H x))
  rw [norm_mul,norm_mul] at h
  unfold envelope
  linarith only [h,norm_nonneg (X x-F x),norm_nonneg (Y x-H x),
    mul_nonneg (norm_nonneg u) (norm_nonneg (X x-F x)),
    mul_nonneg (norm_nonneg v) (norm_nonneg (Y x-H x))]

theorem envelope_visibility (sep : separated P (Erdos657.Geometry.IslandForce.proj F H u v) ω A)
    (exposed : ∀ x ∈ P, ∀ y ∈ P, Erdos657.Geometry.IslandForce.span F H x y ≤ M * ‖Erdos657.Geometry.IslandForce.proj F H u v y-Erdos657.Geometry.IslandForce.proj F H u v x‖)
    (hp : 0 ≤ δ) (small : 16*δ ≤ 1) (hm : 0 ≤ M) (fine : 16*δ*M*A ≤ 1)
    (x : Plane K) (hx : x ∈ P) (y : Plane K) (hy : y ∈ P) :
    16*δ*Erdos657.Geometry.IslandForce.span X Y x y ≤ envelope X Y F H u v x + envelope X Y F H u v y +
      |project ω (Erdos657.Geometry.IslandForce.proj F H u v) y - project ω (Erdos657.Geometry.IslandForce.proj F H u v) x| := by
  have l (Z T : Plane K → ℂ) : ‖Z y-Z x‖ ≤ ‖Z x-T x‖+‖Z y-T y‖+‖T y-T x‖ := by
    have h := (norm_add_le _ _).trans (add_le_add (gap_error Z T x y)
      (le_refl ‖T y-T x‖))
    rw [sub_add_cancel] at h
    exact h
  let w := project ω (Erdos657.Geometry.IslandForce.proj F H u v)
  have center : 16*δ*Erdos657.Geometry.IslandForce.span F H x y ≤ |w y-w x| := by
    refine (mul_le_mul_of_nonneg_left ((exposed x hx y hy).trans
      (mul_le_mul_of_nonneg_left (sep x hx y hy) hm)) (by positivity : 0 ≤ 16*δ)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_of_le_one_left (abs_nonneg _) fine
  have err (z : Plane K) : 16*δ*(‖X z-F z‖+‖Y z-H z‖) ≤ envelope X Y F H u v z :=
    mul_le_mul_of_nonneg_right (by linarith only [small,norm_nonneg u,norm_nonneg v])
      (by positivity)
  have s := mul_le_mul_of_nonneg_left (add_le_add (l X F) (l Y H)) (by positivity : 0 ≤ 16*δ)
  unfold Erdos657.Geometry.IslandForce.span at *
  unfold w at center
  linarith only [s,center,err x,err y]

#print axioms visible_shadow
#print axioms envelope_visibility
end Erdos657.Geometry.Tree
