import Erdos657.LocalSitesCross

/-!
# A fixed reverse match controls the forward pinned bins

Only the complex affine form of the matching and the scale rules enter
the estimate. The slope need not be a unit for this conclusion.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {k l : Plane K}

abbrev Turn (K : Subfield ℝ) := complexField K × complexField K
def Hit (g : Turn K) (x z : Plane K) : Prop :=
  complexCode z = g.1 * complexCode x + g.2

theorem Hit.diff {x y z w : Plane K} {g : Turn K} (h : Hit g x z) (j : Hit g y w) :
    complexCode (w-z) = g.1 * complexCode (y-x) := by
  rw [complexCode_sub,complexCode_sub,h,j]
  ring

theorem Hit.unique {x y z w : Plane K} {g g' : Turn K}
    (h : Hit g x z) (j : Hit g y w) (h' : Hit g' x z) (j' : Hit g' y w)
    (e : x ≠ y) : g = g' := by
  have he := mul_right_cancel₀ (complexCode_ne_zero (sub_ne_zero.mpr e.symm))
    ((h.diff j).symm.trans (h'.diff j'))
  unfold Hit at h h'
  rw [he] at h
  exact Prod.ext he (add_left_cancel (h.symm.trans h'))

def Shifts (F : Plane K → Plane K → ℤ) : Prop :=
  ∀ g : Turn K, g.1 ≠ 0 → ∃ t : ℤ,
    ∀ x y z w, x ≠ y → Hit g x z → Hit g y w → |F z w - (F x y + t)| ≤ 1

theorem shifts_infinite (σ : complexField K →+* ℂ) : Shifts (primary (infiniteBin σ)) := by
  intro g hg
  refine ⟨⌊Real.log ‖σ g.1‖⌋,?_⟩
  intro x y z w e h j
  have h₁ := norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hg)
  have h₂ := norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr
    (complexCode_ne_zero (sub_ne_zero.mpr e.symm)))
  dsimp only [primary,infiniteBin]
  rw [h.diff j,map_mul,norm_mul,Real.log_mul h₁ h₂,abs_le]
  have a := Int.le_floor_add (Real.log ‖σ g.1‖) (Real.log ‖σ (complexCode (y-x))‖)
  have b := Int.le_floor_add_floor (Real.log ‖σ g.1‖) (Real.log ‖σ (complexCode (y-x))‖)
  omega

theorem shifts_finite [NumberField (complexField K)] (p : Prime K) :
    Shifts (primary (finiteBin p)) := by
  intro g hg
  let v := p.valuation (complexField K)
  refine ⟨WithZero.log (v g.1),?_⟩
  intro x y z w e h j
  have h₁ : v g.1 ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  have h₂ : v (complexCode (y-x)) ≠ 0 :=
    (Valuation.ne_zero_iff v).mpr (complexCode_ne_zero (sub_ne_zero.mpr e.symm))
  change |WithZero.log (v (complexCode (w-z))) - (WithZero.log (v (complexCode (y-x))) +
    WithZero.log (v g.1))| ≤ 1
  rw [h.diff j, map_mul, WithZero.log_mul h₁ h₂, add_comm]
  simp

def links (U V : Finset (Plane K)) (g : Turn K) :=
  open scoped Classical in U.filter fun x => ∃ z ∈ V, Hit g x z

theorem forward_bins {F : Plane K → Plane K → ℤ} (s : Scale F) (d : Shifts F)
    (ku : k ∉ U) (kv : k ∉ V) (a : Above (fun x => F x k) U V)
    (g : Turn K) (hg : g.1 ≠ 0) (h : (links V U g).Nonempty)
    (x : Plane K) (hx : x ∈ links U V g) (x' : Plane K) (hx' : x' ∈ links U V g) :
    |F x k - F x' k| ≤ 6 := by
  classical
  obtain ⟨y,hy⟩ := h
  obtain ⟨hy,w,hw,hw'⟩ := mem_filter.mp hy
  obtain ⟨t,ht⟩ := d g hg
  have bound (p : Plane K) (hp : p ∈ links U V g) :
      |F p k + t - F w k| ≤ 3 := by
    obtain ⟨hp,z,hz,hz'⟩ := mem_filter.mp hp
    have ha : F y k + 2 < F p k := a p hp y hy
    have hpy : p ≠ y := by rintro rfl; omega
    have h₁ := s.dominant (ne_of_mem_of_not_mem hp ku) (ne_of_mem_of_not_mem hy kv) ha
    have h₂ := s.dominant (ne_of_mem_of_not_mem hw ku) (ne_of_mem_of_not_mem hz kv)
      (a w hw z hz)
    have h₃ := ht p y z w hpy hz' hw'
    rw [s.symm z w] at h₃
    simp only [abs_le] at h₁ h₂ h₃ ⊢
    omega
  have h₁ := bound x hx
  have h₂ := bound x' hx'
  simp only [abs_le] at h₁ h₂ ⊢
  omega


section Counts
open scoped Classical

def len (e : Plane K × Plane K) := Heron.sq (e.2 - e.1)
def cycles (U V : Finset (Plane K)) := ((U ×ˢ V) ×ˢ (U ×ˢ V)).filter
  (fun p => len p.1 = len p.2)

theorem cycles_lower (hu : U ⊆ P) (hv : V ⊆ P)
    (hne : ∀ x ∈ U, ∀ y ∈ V, x ≠ y) :
    (U.card * V.card)^2 ≤ (distances P).card * (cycles U V).card := by
  let D := distances P
  let W := U ×ˢ V
  let f d := W.filter fun e => len e = d
  have ht : Set.MapsTo len (W : Set (Plane K × Plane K)) D := by
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy⟩ := mem_product.mp he
    exact mem_erase.mpr ⟨gap_nonzero (gap_mem (hu hx) (hv hy) (hne x hx y hy)),
      mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hv hy,hu hx⟩,rfl⟩⟩
  have hi : (∑ d ∈ D, (f d).card ^ 2) ≤ (cycles U V).card := by
    have e : (∑ d ∈ D, (f d).card ^ 2) = (D.biUnion fun d => f d ×ˢ f d).card := by
      rw [card_biUnion]
      · simp only [card_product,sq]
      intro x _ y _ hxy
      refine disjoint_left.mpr fun p hx hy => hxy ?_
      exact (mem_filter.mp (mem_product.mp hx).1).2.symm.trans
        (mem_filter.mp (mem_product.mp hy).1).2
    rw [e]
    apply card_le_card
    intro p hp
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hd
    obtain ⟨hx,hx'⟩ := mem_filter.mp h₁
    obtain ⟨hy,hy'⟩ := mem_filter.mp h₂
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hx'.trans hy'.symm⟩
  have cs := sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℕ)) (fun d => (f d).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  rw [← card_product, card_eq_sum_card_fiberwise ht]
  exact cs.trans (Nat.mul_le_mul_left _ hi)

abbrev Quad (K : Subfield ℝ) := (Plane K × Plane K) × (Plane K × Plane K)

def spin (p : Quad K) : Turn K :=
  let a := complexCode (p.2.1-p.2.2) / complexCode (p.1.2-p.1.1)
  (a,complexCode p.2.2 - a * complexCode p.1.1)

def turns (U V : Finset (Plane K)) := (cycles U V).image spin

theorem spin_hits (p : Quad K) (h : p.1.1 ≠ p.1.2) :
    Hit (spin p) p.1.1 p.2.2 ∧ Hit (spin p) p.1.2 p.2.1 := by
  have e : (spin p).1 * complexCode (p.1.2-p.1.1) = complexCode (p.2.1-p.2.2) :=
    div_mul_cancel₀ _ (complexCode_ne_zero (sub_ne_zero.mpr h.symm))
  rw [complexCode_sub,complexCode_sub] at e
  constructor
  · simp [Hit, spin]
  change _ = (spin p).1 * _ + (complexCode p.2.2 - (spin p).1 * complexCode p.1.1)
  linear_combination -e

theorem cycles_upper (hne : ∀ x ∈ U, ∀ y ∈ V, x ≠ y) :
    (cycles U V).card ≤ ∑ g ∈ turns U V, (links U V g).card * (links V U g).card := by
  have ht : Set.MapsTo spin (cycles U V : Set (Quad K)) (turns U V) :=
    fun _ h => mem_image_of_mem spin h
  rw [card_eq_sum_card_fiberwise ht]
  refine sum_le_sum fun g _ => ?_
  rw [← card_product]
  let A := (cycles U V).filter fun p => spin p = g
  have aux (p : Quad K) (h : p ∈ A) :
      p.1 ∈ links U V g ×ˢ links V U g ∧ Hit g p.1.1 p.2.2 ∧ Hit g p.1.2 p.2.1 := by
    obtain ⟨h0,rfl⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp h0).1
    obtain ⟨hx,hy⟩ := mem_product.mp h₁
    obtain ⟨hw,hz⟩ := mem_product.mp h₂
    obtain ⟨a,b⟩ := spin_hits p (hne _ hx _ hy)
    exact ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx,_,hz,a⟩,mem_filter.mpr ⟨hy,_,hw,b⟩⟩,a,b⟩
  apply card_le_card_of_injOn Prod.fst
  · exact fun p hp => (aux p hp).1
  rintro ⟨x,y⟩ h₁ ⟨x',y'⟩ h₂ e
  change x = x' at e
  subst x'
  obtain ⟨_,a,b⟩ := aux _ h₁
  obtain ⟨_,a',b'⟩ := aux _ h₂
  exact Prod.ext rfl (Prod.ext (complexCode_injective (b.trans b'.symm))
    (complexCode_injective (a.trans a'.symm)))

end Counts

theorem turn_norm (hne : ∀ x ∈ U, ∀ y ∈ V, x ≠ y)
    {g : Turn K} (hg : g ∈ turns U V) : ‖(g.1 : ℂ)‖ = 1 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
  obtain ⟨hp,e⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_product.mp hp).1
  have he : Heron.sq (p.2.1-p.2.2) = Heron.sq (p.1.2-p.1.1) := by
    unfold len at e
    rw [e]
    simp only [Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring
  have hh : ‖(complexCode (p.2.1-p.2.2)).val‖ = ‖(complexCode (p.1.2-p.1.1)).val‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [complexCode_sq,complexCode_sq,he]
  have hh' : (complexCode (p.1.2-p.1.1)).val ≠ 0 := fun H =>
    complexCode_ne_zero (sub_ne_zero.mpr (hne _ hx _ hy).symm) (Subtype.ext H)
  change ‖(complexCode (p.2.1-p.2.2)).val / (complexCode (p.1.2-p.1.1)).val‖ = 1
  rw [norm_div,hh,div_self (norm_ne_zero_iff.mpr hh')]

theorem Hit.preserve {g : Turn K} (hg : ‖(g.1 : ℂ)‖ = 1)
    {x y z w : Plane K} (a : Hit g x z) (b : Hit g y w) :
    Heron.sq (w-z) = Heron.sq (y-x) := by
  apply Subtype.ext
  rw [← complexCode_sq, ← complexCode_sq,a.diff b,Subfield.coe_mul,norm_mul,hg,one_mul]

end Erdos657.Lower.LocalSites
