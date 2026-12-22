import TubeLine

/-!
# Choosing a positive transverse width by a finite minimum

For each candidate subset take a chord of maximal horizontal length.
Its affine graph fits the subset within four times the error of any
other affine graph. The minimum of these finitely many errors suffices.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P V : Finset (Plane K)} {X Y : Plane K → ℂ}
  {δ τ : ℝ} {a b : ℂ} {x y : Plane K}

private theorem two_errors (h : Tube.Tube V X Y a b τ)
    (hx : x ∈ V) (hy : y ∈ V) :
    ‖(Y y-Y x)-a*(X y-X x)‖ ≤ 2*τ := by
  rw [show (Y y-Y x)-a*(X y-X x) = (Y y-a*X y-b)-(Y x-a*X x-b) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add (h _ hy) (h _ hx)).trans_eq (two_mul _).symm)

private theorem chord_estimate (hx : x ∈ V) (hy : y ∈ V)
    (long : ∀ z ∈ V, ‖X z-X x‖ ≤ ‖X y-X x‖)
    (h : Tube.Tube V X Y a b τ) :
    let c := (Y y-Y x)/(X y-X x)
    Tube.Tube V X Y c (Y x-c*X x) (4*τ) := by
  intro c z hz
  have step : ‖(c-a)*(X z-X x)‖ ≤ 2*τ := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (long _ hz) (norm_nonneg _)).trans ?_
    by_cases e : X y-X x = 0
    · rw [e,norm_zero,mul_zero]
      exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (h _ hx))
    rw [← norm_mul,sub_mul,show c*(X y-X x) = Y y-Y x from div_mul_cancel₀ _ e]
    exact two_errors h hx hy
  rw [show Y z-c*X z-(Y x-c*X x) =
      ((Y z-Y x)-a*(X z-X x))-(c-a)*(X z-X x) by ring]
  exact (norm_sub_le _ _).trans
    ((add_le_add (two_errors h hx hz) step).trans_eq (by ring))

theorem chord_width (X Y : Plane K → ℂ) (ne : V.Nonempty) :
    ∃ w : ℝ, 0 ≤ w ∧ (∃ a b, Tube.Tube V X Y a b w) ∧
      ∀ c d : ℂ, ∀ τ : ℝ, Tube.Tube V X Y c d τ → w ≤ 4*τ := by
  obtain ⟨p,hp,long⟩ := exists_max_image (V ×ˢ V)
    (fun p => ‖X p.2-X p.1‖) (ne.product ne)
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  let c := (Y p.2-Y p.1)/(X p.2-X p.1)
  let d := Y p.1-c*X p.1
  obtain ⟨z,hz,top⟩ := exists_max_image V (fun u => ‖Y u-c*X u-d‖) ne
  refine ⟨_,norm_nonneg _,⟨c,d,fun u hu => top u hu⟩,?_⟩
  intro a b τ h
  exact chord_estimate hx hy (fun x h => long (p.1,x) (mem_product.mpr ⟨hx,h⟩)) h z hz

theorem minimal_tube {M : ℕ} (hm : 0 < M) (hn : 0 < P.card)
    (no : ∀ a b : ℂ, ∀ V ⊆ P, P.card ≤ M*V.card → ¬ Tube.Tube V X Y a b 0)
    (tube : Tube.Tube P X Y a b δ) :
    ∃ w : ℝ, 0 < w ∧ w ≤ δ ∧ ∃ U ⊆ P, P.card ≤ M*U.card ∧
      ∃ a b : ℂ, Tube.Tube U X Y a b w ∧
        ∀ c d : ℂ, ∀ V ⊆ P, P.card ≤ M*V.card → ¬ Tube.Tube V X Y c d (w/10) := by
  let F := P.powerset.filter fun U => P.card ≤ M*U.card
  have large : P.card ≤ M*P.card := Nat.le_mul_of_pos_left _ hm
  have mem : P ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),large⟩
  have ne (V) (hv : V ∈ F) : V.Nonempty := by
    have h := (mem_filter.mp hv).2
    apply card_pos.mp
    by_contra! eq
    rw [Nat.eq_zero_of_le_zero eq,mul_zero] at h
    exact hn.not_ge h
  have chord (V) (hv : V ∈ F) := chord_width X Y (ne V hv)
  choose! w hw hit bound using chord
  obtain ⟨U,hu,least⟩ := exists_min_image F w ⟨_,mem⟩
  obtain ⟨inc,size⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp inc
  obtain ⟨c,d,h⟩ := hit U hu
  have pos : 0 < w U := (hw U hu).lt_of_ne (fun e =>
    no c d U sub size (by rw [e]; exact h))
  have low (v) (hv : v ≤ w U) (e f : ℂ) (V) (sp : V ⊆ P) (many : P.card ≤ M*V.card)
      (t : Tube.Tube V X Y e f (v/10)) : False := by
    have hV : V ∈ F := mem_filter.mpr ⟨mem_powerset.mpr sp,many⟩
    have s := (least V hV).trans (bound V hV e f _ t)
    linarith
  rcases le_total (w U) δ with h'|h'
  · exact ⟨w U,pos,h',U,sub,size,c,d,h,low _ le_rfl⟩
  have delta : 0 < δ := by linarith only [pos,least P mem,bound P mem a b _ tube]
  exact ⟨δ,delta,le_rfl,P,Subset.refl _,large,a,b,tube,low _ h'⟩

theorem minimal_width (hn : 0 < P.card) (_inj : Function.Injective X)
    (no : ∀ a b : ℂ, ∀ V ⊆ P, P.card ≤ 2*V.card → ¬ Tube.Tube V X Y a b 0)
    (tube : Tube.Tube P X Y 1 0 δ) :
    ∃ w : ℝ, 0 < w ∧ w ≤ δ ∧ ∃ U ⊆ P, P.card ≤ 2*U.card ∧
      ∃ a b : ℂ, Tube.Tube U X Y a b w ∧
        ∀ c d : ℂ, ∀ V ⊆ P, P.card ≤ 2*V.card → ¬ Tube.Tube V X Y c d (w/10) :=
  minimal_tube (by decide) hn no tube

#print axioms minimal_width
end Erdos657.Geometry.Grid
