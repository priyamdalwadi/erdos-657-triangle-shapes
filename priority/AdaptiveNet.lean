import AdaptiveRadius

/-!
# A relative net with bounded neighborhood complexity

Each fine cell has small diameter compared with the radius at every
member. A disk of one mesh radius meets only boundedly many cell
labels, with a bound independent of the mesh fraction.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}

def PackingLimit (η : ℝ) (B : ℕ) : Prop :=
  ∀ (K : Subfield ℝ) (A : Finset (Plane K)) (X : Plane K → ℂ) (s : ℝ), 0 < s →
    (∀ x ∈ A, ∀ y ∈ A, ‖X y-X x‖ ≤ 32*s) →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → η*s ≤ ‖X y-X x‖) → A.card ≤ B

theorem packing_limit (hη : 0 < η) : ∃ B : ℕ, PackingLimit η B := by
  obtain ⟨S,_,cov⟩ := (isCompact_closedBall (0 : ℂ) 32).elim_nhds_subcover
    (fun z => Metric.ball z (η/2)) (fun z _ => Metric.ball_mem_nhds z (by positivity))
  refine ⟨S.card,?_⟩
  intro K A X s hs diam sep
  rcases A.eq_empty_or_nonempty with e|⟨o,ho⟩
  · simp [e]
  let f (x : Plane K) := (X x-X o)/(s:ℂ)
  have close : ∀ x ∈ A, ∃ c ∈ S, dist (f x) c < η/2 := by
    intro x hx
    have mem : f x ∈ Metric.closedBall (0 : ℂ) 32 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      simp only [f,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
      exact (div_le_iff₀ hs).mpr (diam _ ho _ hx)
    obtain ⟨c,hc,h⟩ := Set.mem_iUnion₂.mp (cov mem)
    exact ⟨c,hc,Metric.mem_ball.mp h⟩
  choose! c hc hd using close
  apply card_le_card_of_injOn c (fun x hx => hc x hx)
  intro x hx y hy eq
  by_contra ne
  have h := hd _ hy
  rw [← eq] at h
  have lt := (dist_triangle_right (f y) (f x) (c x)).trans_lt (add_lt_add h (hd _ hx))
  rw [add_halves,dist_eq_norm] at lt
  simp only [f,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hs] at lt
  exact ((div_lt_iff₀ hs).mp lt).not_ge (sep _ hx _ hy ne)

structure Net (P : Finset (Plane K)) (X : Plane K → ℂ) (R : Plane K → ℝ)
    (η : ℝ) (q : Plane K → Plane K) : Prop where
  inside : P.image q ⊆ P
  near : ∀ y ∈ P, ‖X (q y)-X y‖ ≤ 2*η*R y
  down : ∀ y ∈ P, R (q y) ≤ R y
  sep : ∀ x ∈ P.image q, ∀ y ∈ P.image q, x ≠ y → η*R x ≤ ‖X y-X x‖

theorem relative_net (h : Radii P X m r R) (hη : 0 < η) :
    ∃ q, Net P X R η q := by
  let U (x) := popBall P X x (η*R x)
  have self (x) (hx : x ∈ P) : x ∈ U x :=
    mem_filter.mpr ⟨hx,by rw [sub_self,norm_zero]; exact (mul_pos hη (h.pos hx)).le⟩
  obtain ⟨D,sub,pw,cover⟩ := greedy_disks P R U (fun x hx => ⟨x,self x hx⟩)
  choose! q c d e using cover
  have incl : P.image q ⊆ D := image_subset_iff.mpr c
  refine ⟨q,incl.trans sub,?_,d,?_⟩
  · intro y hy
    obtain ⟨z,z1,z2⟩ := e y hy
    have a := (mem_filter.mp z1).2
    have b := (mem_filter.mp z2).2
    rw [norm_sub_rev] at a
    exact (norm_sub_le_norm_sub_add_norm_sub _ (X z) _).trans
      ((add_le_add (a.trans (mul_le_mul_of_nonneg_left (d y hy) hη.le)) b).trans_eq (by ring))
  intro x hx y hy ne
  exact le_of_not_ge fun g => disjoint_left.mp (pw (incl hx) (incl hy) ne)
    (mem_filter.mpr ⟨sub (incl hy),g⟩) (self _ (sub (incl hy)))

variable {q : Plane K → Plane K}

theorem Net.locality (net : Net P X R η q) (h : Radii P X m r R) (hη : 0 < η)
    (small : η ≤ 1/8) (hl : 0 < L) (fine : 16*L*η < 1)
    (hx : x ∈ P) (hy : y ∈ P) (eq : q x = q y) :
    (popBall P X x (2*L*‖X y-X x‖)).card < m := by
  have a := net.near _ hy
  rw [← eq] at a
  have py := h.pos hy
  have px := h.pos hx
  have ry : R y ≤ 2*R x := by
    have qx : q x ∈ P := net.inside (mem_image_of_mem _ hx)
    linarith only [h.lipschitz hy qx,a,net.down x hx,mul_le_mul_of_nonneg_right small py.le,px]
  have d : ‖X y-X x‖ ≤ 8*η*R x := by
    rw [norm_sub_rev] at a
    have t := norm_sub_le_norm_sub_add_norm_sub (X y) (X (q x)) (X x)
    linarith only [t,a,net.near x hx,mul_le_mul_of_nonneg_left ry hη.le,mul_pos hη px]
  by_contra! heavy
  have lt : 2*L*‖X y-X x‖ < R x := by
    linarith only [mul_lt_mul_of_pos_right fine px,
      mul_le_mul_of_nonneg_left d hl.le]
  exact lt.not_ge (h.least _ hx _ heavy)

theorem Net.stable (net : Net P X R η q) (h : Radii P X m r R) (hη : 0 < η)
    (small : η ≤ 1/8) {B : ℕ} (pack : PackingLimit 1 B) (hx : x ∈ P) :
    ((popBall P X x (η*R x)).image q).card ≤ B := by
  let T := (popBall P X x (η*R x)).image q
  have px := h.pos hx
  have sub : T ⊆ P.image q := image_mono q (filter_subset _ _)
  have close (z) (hz : z ∈ T) : ‖X z - X x‖ ≤ 4*η*R x := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hy,a⟩ := mem_filter.mp hy
    have ry : R y ≤ (3/2)*R x := by
      have b := h.lipschitz hy hx
      rw [norm_sub_rev] at b
      linarith only [b,a,mul_le_mul_of_nonneg_right small px.le,px]
    linarith only [norm_sub_le_norm_sub_add_norm_sub (X (q y)) (X y) (X x),a,net.near y hy,
      mul_le_mul_of_nonneg_left ry hη.le]
  apply pack K T X (η*R x/2) (by positivity)
  · intro y hy z hz
    have a := close y hy
    rw [norm_sub_rev] at a
    linarith only [a,close z hz,norm_sub_le_norm_sub_add_norm_sub (X z) (X x) (X y),
      mul_pos hη px]
  intro y hy z hz ne
  have t := h.lipschitz hx (net.inside (sub hy))
  have b : R x ≤ 2*R y := by
    linarith only [t,close y hy,mul_le_mul_of_nonneg_right small px.le]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left b hη.le])
    (net.sep _ (sub hy) _ (sub hz) ne)

end Erdos657.Geometry.Grid
