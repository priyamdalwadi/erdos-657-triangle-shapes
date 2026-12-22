import Erdos657.LocalSitesTurn
import Erdos657.LocalSitesRich
import Erdos657.LocalSitesLabels

/-!
# Cross comparisons from motions with boundedly many matches

If two large blocks are oppositely ordered and the first coordinate is
dispersed, a positive fraction of comparisons must arise from bounded
match counts. The incidence input only has to treat this regime.
-/
noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes Erdos657.Packing
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {k l : Plane K}
  {F G : Plane K → Plane K → ℤ} {C H J N m : ℕ}

theorem hit_overlap (hp : Proper P) (hv : V ⊆ P) (A : Finset (Turn K))
    (hn : ∀ g ∈ A, ‖(g.1 : ℂ)‖ = 1)
    (x y : Plane K) (he : x ≠ y) :
    (hits A (links U V) x y).card ≤ P.card := by
  have ht : ∀ g ∈ A, ∀ z ∈ links U V g, ∃ z' ∈ V, Hit g z z' :=
    fun _ _ _ hz => (mem_filter.mp hz).2
  choose! f hf hf' using ht
  refine le_trans (cross_overlap (d := lengthLabel) (e := lengthLabel) hf ?_ ?_ ?_ x y he)
    (card_le_card hv)
  · exact fun g hg _ ha _ hb => Hit.preserve (hn g hg) (hf' g hg _ ha) (hf' g hg _ hb)
  · exact fun z hz => (proper_label hp z (hv hz)).mono hv
  intro g hg g' hg' i hi j hj hij hi' hj' e e'
  have a := hf' g hg i hi
  have b := hf' g hg j hj
  rw [e] at a
  rw [e'] at b
  exact a.unique b (hf' g' hg' i hi') (hf' g' hg' j hj') hij

def headCount (U V : Finset (Plane K)) (N : ℕ) : ℝ :=
  ∑ g ∈ (turns U V).filter (fun g => (links U V g).card + (links V U g).card ≤ N),
    ((links U V g).card : ℝ) * (links V U g).card

theorem cycles_cut (hp : Proper P) (hu : U ⊆ P) (hv : V ⊆ P) (s : Scale F)
    (d : Shifts F) (ku : k ∉ U) (kv : k ∉ V) (a : Above (fun x => F x k) U V)
    (ha : ∀ z, (U.filter fun x => F x k = z).card ≤ m) (hN : 2 ≤ N) :
    ((cycles U V).card : ℝ) ≤ headCount U V N +
      4 * (P.card : ℝ)^3 / N + 2 * Real.sqrt (13 * m * (P.card : ℝ)^5) := by
  have ne (x) (hx : x ∈ U) (y) (hy : y ∈ V) : x ≠ y := by
    have h : F y k + 2 < F x k := a x hx y hy
    rintro rfl
    omega
  have hn : ∀ g ∈ turns U V, ‖(g.1 : ℂ)‖ = 1 := fun _ hg => turn_norm ne hg
  have upper : ((cycles U V).card : ℝ) ≤
      ∑ g ∈ turns U V, ((links U V g).card : ℝ) * (links V U g).card := by
    exact_mod_cast cycles_upper ne
  refine upper.trans ?_
  have t := crossed_energy (S := links U V) (T := links V U) (L := 6) (G := turns U V)
    (card_le_card hu) (card_le_card hv)
    (fun _ _ => filter_subset _ _) (fun _ _ => filter_subset _ _)
    (fun x _ y _ => hit_overlap hp hv _ hn x y)
    (fun x _ y _ => hit_overlap hp hu _ hn x y)
    ha (fun g hg h => forward_bins s d ku kv a g (by
      intro he
      have hh := hn g hg
      simp [he] at hh) (card_pos.mp h)) hN
  norm_num only [Nat.cast_ofNat, show (2:ℝ)*6+1=13 by norm_num] at t
  exact t

def cost (C H : ℕ) : ℕ := (C+1)*(H+1)^4

theorem cycles_many (hd : (distances P).card ≤ C * P.card) (hn : 0 < P.card)
    (hu : U ⊆ P) (hv : V ⊆ P) (h₁ : P.card ≤ H*U.card) (h₂ : P.card ≤ H*V.card)
    (a : Above (fun x => F x k) U V) :
    (P.card : ℝ)^3 ≤ cost C H * ((cycles U V).card : ℝ) := by
  have ne (x) (hx : x ∈ U) (y) (hy : y ∈ V) : x ≠ y := by
    have h : F y k + 2 < F x k := a x hx y hy
    rintro rfl
    omega
  suffices P.card^3 ≤ cost C H * (cycles U V).card by exact_mod_cast this
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    P.card * P.card^3 = (P.card * P.card)^2 := by ring
    _ ≤ (H * U.card * (H * V.card))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul h₁ h₂) _
    _ = H^4 * (U.card * V.card)^2 := by ring
    _ ≤ (H+1)^4 * (((C+1)*P.card)*(cycles U V).card) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _)
        ((cycles_lower hu hv ne).trans (Nat.mul_le_mul_right _
          (hd.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))))
    _ = _ := by unfold cost; ring

private theorem cut_large {n b t q m : ℝ} (hn : 0 < n) (hb : 0 < b) (hm : 0 ≤ m)
    (h : n^3 ≤ b*q) (hc : q ≤ t + 4*n^3/(16*b) + 2*Real.sqrt (13*m*n^5))
    (he : 832*b^2*m ≤ n) : n^3 < 4*b*t := by
  have ht : b*(4*n^3/(16*b)) = n^3/4 := by field_simp; ring
  have hu : 8*b*Real.sqrt (13*m*n^5) ≤ n^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ n^5)]
  linarith only [h,mul_le_mul_of_nonneg_left hc hb.le,ht,hu,show 0 < n^3 by positivity]

def headSparse (P : Finset (Plane K)) (F G : Plane K → Plane K → ℤ) (C H J : ℕ) : Prop :=
  ∀ k ∈ P, ∀ l ∈ P, ∀ U ⊆ P, ∀ V ⊆ P,
    k ∉ U → k ∉ V → l ∉ U → l ∉ V → P.card ≤ H * U.card → P.card ≤ H * V.card →
    Above (fun x => F x k) U V → Above (fun x => G x l) V U →
    (∀ z : ℤ, (U.filter fun x => F x k = z).card * J < P.card) →
    4 * (cost C H : ℝ) * headCount U V (16 * cost C H) ≤ (P.card : ℝ)^3

theorem crossed_of_head (hp : Proper P) (hd : (distances P).card ≤ C * P.card)
    (hn : 0 < P.card) (s : Scale F) (d : Shifts F) (h : headSparse P F G C H J) :
    Crossed P F G H (J + 832 * (cost C H)^2) := by
  intro k hk l hl U hu V hv ku kv lu lv hU hV a b
  by_contra! hx
  let B := cost C H
  have hB : 0 < B := by unfold B cost; positivity
  have big := cycles_many hd hn hu hv hU hV a
  let m := P.card / (832 * B^2)
  have hm : ∀ z, (U.filter fun x => F x k = z).card ≤ m := by
    intro z
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 832 * B^2)).mpr
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ J)).trans (hx z).le
  have small := cycles_cut hp hu hv s d ku kv a hm (show 2 ≤ 16*B by omega)
  push_cast at small
  have he : 832*(B : ℝ)^2*m ≤ P.card := by
    exact_mod_cast (Nat.mul_div_le P.card (832*B^2))
  have enough := cut_large (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hB)
    (Nat.cast_nonneg _) big small he
  exact enough.not_ge (h k hk l hl U hu V hv ku kv lu lv hU hV a b
    fun z => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (hx z))


variable [NumberField (complexField K)]

def SparseAll (P : Finset (Plane K)) (C H J : ℕ) : Prop :=
  (∀ σ, headSparse P (primary (infiniteBin σ)) (secondary (infiniteBin σ)) C H J) ∧
   ∀ p, headSparse P (primary (finiteBin p)) (secondary (finiteBin p)) C H J

/-- Only comparisons with at most 16 * (C+1) * (H+1)^4 matches are tested. -/
def SparseInput : Prop :=
  ∀ C b H : ℕ, ∃ J n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    SparseAll P C H J

theorem crossed_of_sparse (sp : SparseInput) : CrossedInput := by
  intro C b H
  obtain ⟨J,n,h⟩ := sp C b H
  refine ⟨J+832*(cost C H)^2,n+1,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  have h' := h K hK P (by omega) hp hd
  exact ⟨fun σ => crossed_of_head hp hd (by omega) (scale_infinite σ)
    (shifts_infinite σ) (h'.1 σ),fun p => crossed_of_head hp hd (by omega)
    (scale_finite p) (shifts_finite p) (h'.2 p)⟩

theorem place_of_sparse (high : HighCoverInput) (sp : SparseInput) : PlaceInput :=
  place_of_crossed high (crossed_of_sparse sp)

end Erdos657.Lower.LocalSites
