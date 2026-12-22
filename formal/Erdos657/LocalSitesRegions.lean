import Erdos657.LocalSitesThin

/-!
# Bounded local regions suffice for the place construction

Outside one small exceptional set, each pin follows one region for each
large-characteristic place. Partners outside this region are separated
by boundedly many earlier sets. Inside it we need only a size bound or
the two first-digit and ball collision bounds of `Thin`.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P S E : Finset (Plane K)} {C M H : ℕ}
variable {mark : Plane K → Fin M} {I : Finset (Finset (Plane K))}

def distinctRegions (I : Finset (Finset (Plane K))) (f : Plane K → ℤᵐ⁰)
    (x z : Plane K) : Prop :=
  (∃ A ∈ I, x ∈ A ∧ ∀ u ∈ A, f (x-u) < f (z-x)) ∧
  (∃ B ∈ I, z ∈ B ∧ ∀ v ∈ B, f (z-v) < f (z-x))

theorem strict_cells {f : Plane K → ℤᵐ⁰} {x z : Plane K}
    (known : ∀ A ∈ I, Known mark A)
    (sep : distinctRegions I f x z) : cells P mark f (· < ·) x z := by
  obtain ⟨⟨A,ha,hx,h₁⟩,⟨B,hb,hz,h₂⟩⟩ := sep
  exact ⟨fun u _ he => h₁ u (known A ha x hx u he), fun v _ he => h₂ v (known B hb z hz v he)⟩

variable [NumberField (complexField K)] {p : Prime K}

theorem ultra_radius (p : Prime K) : Ultra (radius p) := by
  constructor
  · simp [radius]
  intro a b r ha hb
  rw [radius,complexCode_sub]
  exact (p.valuation _).map_sub_le ha hb

theorem ultra_mirror (p : Prime K) : Ultra (radius p ∘ mirror) := by
  constructor
  · have h : mirror (0 : Plane K) = 0 := by ext <;> simp [mirror]
    rw [Function.comp_apply,h]
    exact (ultra_radius p).zero
  intro a b r ha hb
  rw [Function.comp_apply,mirror_sub]
  exact (ultra_radius p).sub _ _ _ ha hb

theorem radius_product (p : Prime K) (v : Plane K) :
    radius p (Heron.sq v,0) = radius p v * radius p (mirror v) := by
  unfold radius
  rw [← norm_product,complexCode_cmul,map_mul]

def Terminal (S : Finset (Plane K)) (p : Prime K) (C H : ℕ) : Prop :=
  Thin S (radius p) (radius p ∘ mirror) C H ∨
  Thin S (radius p ∘ mirror) (radius p) C H

theorem Terminal.control (term : Terminal S p C H) (sub : S ⊆ P)
    (known : Known mark S) (read : Reads P S C H mark) {x : Plane K} (hx : x ∈ S) :
    (S.filter fun z => ¬ covered P mark p x z).card * H ≤ 2*S.card := by
  let q (d : K) := radius p (d,0)
  rcases term with h|h
  · have h₁ := h.weak_cells sub (ultra_mirror p) (q := q) (radius_product p) known read hx
    refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans h₁
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,
      fun e => (mem_filter.mp hz).2 (Or.inr (Or.inr e))⟩
  · have h₁ := h.weak_cells sub (ultra_radius p) (q := q)
      (fun v => (radius_product p v).trans (mul_comm _ _)) known read hx
    refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans h₁
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,
      fun e => (mem_filter.mp hz).2 (Or.inr (Or.inr e.symm))⟩

/-- Earlier branches distinguish a pin from any partner outside the
terminal population, apart from discarded sites. -/
def Regional (P E : Finset (Plane K)) (I : Finset (Finset (Plane K)))
    (p : Prime K) (x : Plane K) (C : ℕ) : Prop :=
  ∃ S ∈ I, S ⊆ P ∧ x ∈ S ∧
    (20000*S.card ≤ P.card ∨ Terminal S p C 20000) ∧
    ∀ z ∈ P, z ∉ E → z ∉ S → distinctRegions I (radius p) x z ∨
      distinctRegions I (radius p ∘ mirror) x z

private theorem region_size {n e r b : ℕ} (h : r ≤ e + b) (he : e*10000 ≤ n)
    (hb : b*20000 ≤ 2*n) : r * 4000 ≤ n := by
  linarith only [h, he, hb, Nat.zero_le n]

theorem Regional.control {x : Plane K} (reg : Regional P E I p x C)
    (small : E.card*10000 ≤ P.card) (known : ∀ A ∈ I, Known mark A)
    (read : ∀ S ∈ I, S ⊆ P → P.card ≤ 20000*S.card → Reads P S C 20000 mark) :
    (P.filter fun z => ¬ covered P mark p x z).card * 4000 ≤ P.card := by
  obtain ⟨S,hs,sub,hx,stop,sep⟩ := reg
  let bad := S.filter fun z => ¬ covered P mark p x z
  have cov : (P.filter fun z => ¬ covered P mark p x z) ⊆ E ∪ bad := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    by_cases he : z ∈ E
    · exact mem_union_left _ he
    by_cases h : z ∈ S
    · exact mem_union_right _ (mem_filter.mpr ⟨h,hn⟩)
    rcases sep z hz he h with a | b
    · exact (hn (Or.inl (strict_cells known a))).elim
    · exact (hn (Or.inr (Or.inl (strict_cells known b)))).elim
  have bd : bad.card * 20000 ≤ 2*P.card := by
    by_cases h : 20000*S.card ≤ P.card
    · have hb : bad.card ≤ S.card := card_filter_le _ _
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ hb).trans (h.trans (Nat.le_mul_of_pos_left _ (by decide)))
    exact ((stop.resolve_left h).control sub (known S hs)
      (read S hs sub (le_of_not_ge h)) hx).trans (Nat.mul_le_mul_left _ (card_le_card sub))
  have h := (card_le_card cov).trans (card_union_le _ _)
  exact region_size h small bd

def RegionInput : Prop :=
  ∀ C b : ℕ, ∃ B r n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∃ E ⊆ P, E.card*10000 ≤ P.card ∧ ∃ I : Finset (Finset (Plane K)), I.card ≤ B ∧
      ∀ x ∈ P, x ∉ E → ∀ p : Prime K, r ≤ characteristic (complexField K) p →
        Regional P E I p x C

theorem high_of_regions (regions : RegionInput) : HighCoverInput := by
  intro C b
  obtain ⟨B,r,n,h⟩ := regions C b
  refine ⟨labelBound B C 20000,r,n+1,?_,?_⟩
  · unfold labelBound
    exact pow_pos (by decide) _
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  obtain ⟨E,sub,small,I,hI,reg⟩ := h K hK P (by omega) hp hd
  obtain ⟨mark,known,read⟩ := common_mark hp hd (by omega) (show 0 < 20000 by decide) I hI
  exact ⟨mark,E,sub,small,fun x hx he p hr => (reg x hx he p hr).control small known read⟩

theorem place_of_regions (regions : RegionInput) (dual : DualInput) : PlaceInput :=
  place_of_high (high_of_regions regions) dual

end Erdos657.Lower.LocalSites
