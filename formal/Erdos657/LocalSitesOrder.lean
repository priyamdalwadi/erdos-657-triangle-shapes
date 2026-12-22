import Erdos657.LocalSitesDual

/-!
# Finite order reduction for two dispersed pinned radii

On an aligned pair of rectangles the squared length controls the sum
of the two pinned bins at the upper endpoint up to three. On a level set
of that sum the two orders are exactly reversed.
-/
noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)}
variable {F G : Plane K → Plane K → ℤ} {k l : Plane K} {m C H : ℕ}

theorem Scale.dominant (s : Scale F) {x y : Plane K}
    (hx : x ≠ k) (hy : y ≠ k) (h : F y k + 2 < F x k) :
    |F x y - F x k| ≤ 1 := by
  have hxy : x ≠ y := by rintro rfl; omega
  have a := s.triangle x y k hxy hx hy
  have b := s.triangle x k y hx hxy (Ne.symm hy)
  rw [s.symm k y] at b
  rw [abs_le]
  omega

def Above (a : Plane K → ℤ) (U V : Finset (Plane K)) :=
  ∀ x ∈ U, ∀ y ∈ V, a y + 2 < a x

theorem aligned_count (hp : Proper P) (s : Scale F) (r : Scale G)
    (h : Coupled P F G) (hU : U ⊆ P) (hV : V ⊆ P)
    (ku : k ∉ U) (kv : k ∉ V) (lu : l ∉ U) (lv : l ∉ V)
    (a : Above (fun x => F x k) U V) (b : Above (fun x => G x l) U V)
    (hm : ∀ z, (U.filter fun x => F x k + G x l = z).card ≤ m) :
    U.card * V.card ≤ (distances P).card * (7*m) := by
  obtain ⟨q,hq⟩ := h
  let t := fun p : Plane K × Plane K => Heron.sq (p.2-p.1)
  have ne (x) (hx : x ∈ U) (y) (hy : y ∈ V) : x ≠ y := by
    have he : F y k + 2 < F x k := a x hx y hy
    rintro rfl
    omega
  have ht : Set.MapsTo t (↑(U ×ˢ V)) ↑(distances P) := by
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy⟩ := mem_product.mp he
    exact mem_erase.mpr ⟨gap_nonzero (gap_mem (hU hx) (hV hy) (ne x hx y hy)),
      mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hV hy,hU hx⟩,rfl⟩⟩
  rw [← card_product, card_eq_sum_card_fiberwise ht]
  suffices ∀ d ∈ distances P, ((U ×ˢ V).filter fun p => t p = d).card ≤ 7*m by
    exact (sum_le_sum this).trans (by rw [sum_const,smul_eq_mul])
  intro d _
  let W := Icc (q d-3) (q d+3)
  let f := fun x => F x k + G x l
  have hW : W.card = 7 := by unfold W; rw [Int.card_Icc]; omega
  have bound : (U.filter fun x => f x ∈ W).card ≤ 7*m := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact (sum_le_sum fun z (_ : z ∈ W) => hm z).trans (by rw [sum_const,smul_eq_mul,hW])
  refine le_trans ?_ bound
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hxy,he⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    apply mem_filter.mpr
    refine ⟨hx,?_⟩
    change f x ∈ W
    have ha := s.dominant (k := k) (ne_of_mem_of_not_mem hx ku)
      (ne_of_mem_of_not_mem hy kv) (a x hx y hy)
    have hb := r.dominant (k := l) (ne_of_mem_of_not_mem hx lu)
      (ne_of_mem_of_not_mem hy lv) (b x hx y hy)
    have e := hq x (hU hx) y (hV hy) (ne x hx y hy)
    change Heron.sq (y-x) = d at he
    rw [he] at e
    unfold W f
    rw [mem_Icc]
    simp only [abs_le] at ha hb e
    omega
  rintro ⟨x,y⟩ h₁ ⟨z,w⟩ h₂ eq
  change x = z at eq
  subst z
  obtain ⟨h₁,e₁⟩ := mem_filter.mp h₁
  obtain ⟨h₂,e₂⟩ := mem_filter.mp h₂
  obtain ⟨hx,hy⟩ := mem_product.mp h₁
  have hw := (mem_product.mp h₂).2
  exact Prod.ext rfl (hp _ (hU hx) _ (hV hy) _ (hV hw) (ne _ hx _ hy) (ne _ hx _ hw)
    (e₁.trans e₂.symm))

def levelCost (C T : ℕ) := 7 * (C+1) * (T+1)^2

private theorem lower_level {n T d u v : ℕ}
    (hn : 0 < n) (hu : n ≤ T*u) (hv : n ≤ T*v)
    (hd : d ≤ C*n) (he : u*v ≤ d*(7*m)) : n ≤ levelCost C T * m := by
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n*n ≤ (T*u)*(T*v) := Nat.mul_le_mul hu hv
    _ = T^2 * (u*v) := by ring
    _ ≤ (T+1)^2 * ((C+1)*n*(7*m)) := by
      have h := he.trans (Nat.mul_le_mul_right _ hd)
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _)
        (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
    _ = n * (levelCost C T * m) := by unfold levelCost; ring

theorem aligned_level {T : ℕ} (hp : Proper P) (hd : (distances P).card ≤ C * P.card)
    (hn : 0 < P.card) (s : Scale F) (r : Scale G)
    (h : Coupled P F G) (hU : U ⊆ P) (hV : V ⊆ P)
    (hu : P.card ≤ T*U.card) (hv : P.card ≤ T*V.card)
    (ku : k ∉ U) (kv : k ∉ V) (lu : l ∉ U) (lv : l ∉ V)
    (a : Above (fun x => F x k) U V) (b : Above (fun x => G x l) U V) :
    ∃ W ⊆ U, P.card ≤ levelCost C T * W.card ∧
      ∀ x ∈ W, ∀ y ∈ W, F x k + G x l = F y k + G y l := by
  let f := fun x => F x k + G x l
  have hu' : U.Nonempty := card_pos.mp (by
    by_contra! hc
    have h0 : U.card = 0 := by omega
    rw [h0,mul_zero] at hu
    omega)
  let c := fun z => (U.filter fun x => f x = z).card
  obtain ⟨z,_,hz⟩ := exists_max_image (U.image f) c (hu'.image f)
  have he : ∀ d, (U.filter fun x => f x = d).card ≤ c z := by
    intro d
    by_cases e : d ∈ U.image f
    · exact hz d e
    have h' : U.filter (fun x => f x = d) = ∅ := by
      exact filter_eq_empty_iff.mpr fun x hx hxd => e (mem_image.mpr ⟨x,hx,hxd⟩)
    rw [h']
    exact Nat.zero_le _
  refine ⟨U.filter fun x => f x = z,filter_subset _ _,?_,?_⟩
  · exact lower_level hn hu hv hd (aligned_count hp s r h hU hV ku kv lu lv a b he)
  exact fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

end Erdos657.Lower.LocalSites
