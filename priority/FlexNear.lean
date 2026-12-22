import FlexData

/-!
# Approximating all large separated array fibers by a finite family

A nearby representative is chosen in each occupied bin. Away from
the sites of large discrepancy the two arrays induce exactly the same
partition. Only the large fibers of the representatives are recorded.
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {U : Finset (Plane K)}

def Spaced (U : Finset (Plane K)) (μ : ℝ) (X : Plane K → Vec) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, X x ≠ X y → μ ≤ ‖X x - X y‖

def block (U : Finset (Plane K)) (X : Plane K → Vec) (x : Plane K) :=
  U.filter fun y => X y = X x

def largeValues (U : Finset (Plane K)) (X : Plane K → Vec) (H : ℕ) :=
  (U.image X).filter fun v => U.card ≤ (U.filter fun y => X y = v).card * H

def largeBlocks (U : Finset (Plane K)) (X : Plane K → Vec) (H : ℕ) :=
  (largeValues U X H).image fun v => U.filter fun y => X y = v

theorem largeBlocks_bound (hu : 0 < U.card) (X : Plane K → Vec) (H : ℕ) :
    (largeBlocks U X H).card ≤ H := by
  refine card_image_le.trans ?_
  apply Nat.le_of_mul_le_mul_right _ hu
  let V := largeValues U X H
  calc
    _ = ∑ _v ∈ V, U.card := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ v ∈ V, (U.filter fun y => X y = v).card * H :=
      sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ H * U.card := by
      rw [← sum_mul,sum_card_fiberwise_eq_card_filter,mul_comm H]
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem block_mem {X : Plane K → Vec} {H : ℕ} {x : Plane K} (hx : x ∈ U)
    (h : U.card ≤ (block U X x).card * H) : block U X x ∈ largeBlocks U X H :=
  mem_image.mpr ⟨X x,mem_filter.mpr ⟨mem_image_of_mem X hx,h⟩,rfl⟩

variable {X Y : Plane K → Vec} {μ : ℝ} {x z : Plane K} {L H J : ℕ}

private theorem norm_sq_le_energy (w : Vec) : ‖w‖^2 ≤ energy w := by
  rw [Prod.norm_def,energy]
  rcases le_total ‖w.1‖ ‖w.2‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (sq_nonneg _)

def outliers (U : Finset (Plane K)) (μ : ℝ) (X Y : Plane K → Vec) :=
  U.filter fun x => μ/3 ≤ ‖X x - Y x‖

theorem outliers_bound (hu : 0 < U.card) (hm : 0 < μ) (hl : 0 < L)
    (h : Core.gap U X Y < (μ/3)^2 / L) :
    (outliers U μ X Y).card * L ≤ U.card := by
  let D := outliers U μ X Y
  have total : (D.card : ℝ) * (μ/3)^2 ≤ ∑ x ∈ U, energy (X x - Y x) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show D ⊆ U from filter_subset _ _) (fun _ _ _ => by unfold energy; positivity))
    refine sum_le_sum fun x hx => ?_
    exact ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
      ((mem_filter.mp hx).2 : μ/3 ≤ ‖X x-Y x‖)).trans (norm_sq_le_energy _)
  rw [gap_eq,div_lt_div_iff₀ (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hl)] at h
  have b : (D.card : ℝ) * L ≤ U.card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (μ/3)^2)
    rw [← mul_assoc,mul_comm _ (D.card : ℝ)]
    exact (mul_le_mul_of_nonneg_right total (Nat.cast_nonneg _)).trans h.le
  exact_mod_cast b

private theorem transfer_value (hy : Spaced U μ Y)
    (hx : x ∈ U) (hz : z ∈ U) (cx : ‖X x - Y x‖ < μ/3) (cz : ‖X z - Y z‖ < μ/3)
    (e : X x = X z) : Y x = Y z := by
  by_contra ne
  have t := norm_sub_le_norm_sub_add_norm_sub (Y x) (X x) (Y z)
  rw [norm_sub_rev (Y x) (X x)] at t
  rw [← e] at cz
  linarith only [cx,cz,t,hy x hx z hz ne,norm_nonneg (X x - Y x)]

theorem same_outside (a : Spaced U μ X) (b : Spaced U μ Y) (hx : x ∈ U) (hz : z ∈ U)
    (gx : x ∉ outliers U μ X Y) (gz : z ∉ outliers U μ X Y) :
    X x = X z ↔ Y x = Y z := by
  have cx : ‖X x - Y x‖ < μ/3 := lt_of_not_ge fun h => gx (mem_filter.mpr ⟨hx,h⟩)
  have cz : ‖X z - Y z‖ < μ/3 := lt_of_not_ge fun h => gz (mem_filter.mpr ⟨hz,h⟩)
  refine ⟨transfer_value b hx hz cx cz,?_⟩
  rw [norm_sub_rev] at cx cz
  exact transfer_value a hx hz cx cz

theorem near_of_gap (hu : 0 < U.card) (hm : 0 < μ) (hl : 0 < 2*H + J)
    (a : Spaced U μ X) (b : Spaced U μ Y)
    (h : Core.gap U X Y < (μ/3)^2 / ((2*H+J : ℕ) : ℝ))
    (big : U.card ≤ (block U X x).card*H) :
    ∃ A ∈ largeBlocks U Y (2*H), NearBlock U (2*H) J (block U X x) A := by
  let D := outliers U μ X Y
  let V := block U X x \ D
  have err : D.card * (2*H + J) ≤ U.card := outliers_bound hu hm hl h
  have small : D.card * (2*H) ≤ U.card :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans err
  have size : U.card ≤ V.card * (2*H) := by
    have cnt : (block U X x).card ≤ V.card + D.card := by
      have sub : block U X x ⊆ V ∪ D := by
        intro w hw
        by_cases e : w ∈ D
        · exact mem_union_right _ e
        exact mem_union_left _ (mem_sdiff.mpr ⟨hw,e⟩)
      exact (card_le_card sub).trans (card_union_le _ _)
    have up := Nat.mul_le_mul_right (2*H) cnt
    linarith only [big,up,small]
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (hu.trans_le size))
  obtain ⟨h₁,gz⟩ := mem_sdiff.mp hz
  obtain ⟨zU,ez⟩ := mem_filter.mp h₁
  have agree (w : Plane K) (hw : w ∈ U) (gw : w ∉ D) : X w = X x ↔ Y w = Y z := by
    rw [← ez]
    exact same_outside a b hw zU gw gz
  have sub : V ⊆ block U Y z := by
    intro w hw
    obtain ⟨hw,gw⟩ := mem_sdiff.mp hw
    obtain ⟨hw,e⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw,(agree w hw gw).mp e⟩
  have good := size.trans (Nat.mul_le_mul_right _ (card_le_card sub))
  refine ⟨_,block_mem zU good,filter_subset _ _,good,?_⟩
  have misses : block U Y z \ block U X x ⊆ D := by
    intro w hw
    obtain ⟨inY,outX⟩ := mem_sdiff.mp hw
    obtain ⟨hw,e⟩ := mem_filter.mp inY
    by_contra gw
    exact outX (mem_filter.mpr ⟨hw,(agree w hw gw).mpr e⟩)
  exact (Nat.mul_le_mul (card_le_card misses) (Nat.le_add_left _ _)).trans err

theorem array_near (packing : ArrayPacking) (C H J : ℕ) (R μ : ℝ)
    (hH : 0 < H) (hJ : 0 < J) (hm : 0 < μ) :
    ∃ N n₀ : ℕ, ∀ K : Subfield ℝ, ∀ U : Finset (Plane K), n₀ ≤ U.card →
      Proper U → (distances U).card ≤ C*U.card →
      ∃ I : Finset (Finset (Plane K)), I.card ≤ N ∧
        ∀ X, Admissible U R X → Spaced U μ X →
        ∀ x ∈ U, U.card ≤ (block U X x).card*H →
        ∃ A ∈ I, NearBlock U (2*H) J (block U X x) A := by
  have hl : 0 < 2*H + J := add_pos (Nat.mul_pos (by decide) hH) hJ
  obtain ⟨B,n,h⟩ := packing C R ((μ/3)^2 / ((2*H+J : ℕ) : ℝ)) (by positivity)
  refine ⟨B*(2*H),n+1,?_⟩
  intro K U hn hp hd
  have hu : 0 < U.card := by omega
  obtain ⟨bin,hbin⟩ := h K U (by omega) hp hd
  let occupied (i : Fin B) (Y : Plane K → Vec) :=
    Admissible U R Y ∧ Spaced U μ Y ∧ bin Y = i
  let rep (i : Fin B) : Plane K → Vec :=
    if e : ∃ Y, occupied i Y then e.choose else 0
  let family (i : Fin B) := largeBlocks U (rep i) (2*H)
  refine ⟨univ.biUnion family,card_biUnion_le.trans ?_,?_⟩
  · exact (sum_le_sum (fun i (_ : i ∈ univ) => largeBlocks_bound hu (rep i) (2*H))).trans_eq
      (by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul])
  intro X hx hs x _ big
  have occ : ∃ Y, occupied (bin X) Y := ⟨X,hx,hs,rfl⟩
  have hrep : occupied (bin X) (rep (bin X)) := by
    unfold rep
    rw [dite_eq_left occ]
    exact occ.choose_spec
  obtain ⟨hy,sy,byx⟩ := hrep
  obtain ⟨A,ha,near⟩ := near_of_gap hu hm hl hs sy (hbin X _ hx hy byx.symm) big
  exact ⟨A,mem_biUnion.mpr ⟨bin X,mem_univ _,ha⟩,near⟩

#print axioms array_near

end Erdos657.Geometry.Arrays
