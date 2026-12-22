import Erdos657.LocalSitesPins

/-!
# Pinning the actual local measurements

Floors of logarithms at infinite places obey the max triangle inequality up
to a loss of one. At finite places the corresponding inequality is exact.
These estimates involve only triples of distinct sites, so the value assigned
to a zero displacement never has to agree with a logarithm.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites

open Finset Erdos657.Reduction Erdos657.Shapes

structure Scale {α : Type*} (F : α → α → ℤ) : Prop where
  symm : ∀ x y, F x y = F y x
  triangle : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → F x y ≤ max (F x z) (F y z) + 1

theorem Scale.compare {α : Type*} {F : α → α → ℤ} (h : Scale F) : PinComparison F := by
  intro x y k hxy hle
  by_cases hx : x = k
  · right
    rw [← hx, h.symm y x]
    simp
  by_cases hy : y = k
  · left
    rw [← hy]
    simp
  have ht := h.triangle x y k hxy hx hy
  have hs := h.triangle y k x hy hxy.symm (Ne.symm hx)
  rw [h.symm y x, h.symm k x, max_eq_left hle] at hs
  rw [abs_le, abs_le]
  omega

variable {K : Subfield ℝ}

private theorem floor_twice {a b : ℝ} (ha : 0 < a) (hab : a ≤ b + b) :
    ⌊Real.log a⌋ ≤ ⌊Real.log b⌋ + 1 := by
  have hb : 0 < b := by linarith
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [← Int.floor_add_one]
  apply Int.floor_mono
  have h := Real.log_le_log ha (show a ≤ 2*b by linarith)
  rw [Real.log_mul (by norm_num) hb.ne'] at h
  linarith

theorem scale_complex {α : Type*} {g : α → ℂ} (hg : Function.Injective g) :
    Scale (fun x y => ⌊Real.log ‖g y - g x‖⌋) := by
  constructor
  · intro x y
    rw [norm_sub_rev]
  intro x y z h _ _
  have ha : 0 < ‖g y - g x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hg.ne h.symm))
  have htr := norm_sub_le_norm_sub_add_norm_sub (g y) (g z) (g x)
  rw [norm_sub_rev (g y) (g z)] at htr
  rcases le_total ‖g z - g x‖ ‖g z - g y‖ with h | h
  · exact (floor_twice ha (htr.trans (add_le_add le_rfl h))).trans
      (add_le_add_left (le_max_right _ _) _)
  · exact (floor_twice ha (htr.trans (add_le_add h le_rfl))).trans
      (add_le_add_left (le_max_left _ _) _)

theorem scale_infinite (σ : complexField K →+* ℂ) :
    Scale (fun x y : Plane K => infiniteBin σ (y-x)) := by
  simpa only [Function.comp_apply, infiniteBin, complexCode_sub, map_sub] using
    scale_complex (σ.injective.comp complexCode_injective)

variable [NumberField (complexField K)]

theorem scale_finite (p : Prime K) :
    Scale (fun x y : Plane K => finiteBin p (y-x)) := by
  constructor
  · intro x y
    unfold finiteBin radius
    rw [complexCode_sub, complexCode_sub, ← neg_sub (complexCode x), Valuation.map_neg]
  intro x y z hxy hxz hyz
  have ne (x y : Plane K) (h : x ≠ y) : radius p (y-x) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (complexCode_ne_zero (sub_ne_zero.mpr h.symm))
  have h : radius p (y-x) ≤ max (radius p (z-x)) (radius p (z-y)) := by
    rw [show y-x = (z-x)-(z-y) by abel]
    unfold radius
    rw [complexCode_sub (z-x) (z-y)]
    exact (p.valuation _).map_sub_le (le_max_left _ _) (le_max_right _ _)
  unfold finiteBin
  have h₀ := ne x y hxy
  rcases le_max_iff.mp h with h | h
  · have hh := (WithZero.log_le_log h₀ (ne _ _ hxz)).mpr h
    omega
  · have hh := (WithZero.log_le_log h₀ (ne _ _ hyz)).mpr h
    omega

def Pinned (P : Finset (Plane K)) (H J : ℕ) : Prop :=
  (∀ σ, ∀ k ∈ P, Clumped P (fun x => infiniteBin σ (k-x)) H J) ∧
  ∀ p, ∀ k ∈ P, Clumped P (fun x => finiteBin p (k-x)) H J

theorem Pinned.concentrated {P : Finset (Plane K)} {H J : ℕ} (hn : 2 ≤ P.card)
    (hp : Pinned P (32*H^2) J) : Concentrated P H (3*J*(8*H^2)) :=
  ⟨fun σ => from_pins _ (scale_infinite σ).compare hn (hp.1 σ),
   fun p => from_pins _ (scale_finite p).compare hn (hp.2 p)⟩

def PinInput : Prop :=
  ∀ C b H : ℕ, ∃ J n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    Pinned P H J

theorem scalar_of_pin (pin : PinInput) : ScalarInput := by
  intro C b H
  obtain ⟨J,n,h⟩ := pin C b (32*H^2)
  refine ⟨3*J*(8*H^2),n+2,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  exact Pinned.concentrated (by omega) (h K hK P (by omega) hp hd)

theorem place_of_pins (cover : CoverInput) (pin : PinInput) : PlaceInput :=
  place_of_local cover (scalar_of_pin pin)

end Erdos657.Lower.LocalSites
