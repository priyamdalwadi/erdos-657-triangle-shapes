import Erdos657.LocalSitesScales

/-!
# Passing from simultaneous to individual non-dispersion

If the first pinned radii are dispersed on a set S, the alternative
hypothesis forces the second radii to cluster there, for every center.
The pinning estimate then provides many edges of one second-coordinate
scale. Each such edge either joins two close first-coordinate bins, or
has an endpoint whose first-coordinate bin is known up to bounded error
from the squared length. Properness makes the opposite endpoint unique.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes

section Fibers
variable {α β γ : Type*} [DecidableEq β]
variable {S : Finset α} {f : α → ℤ} {m : ℕ}

omit [DecidableEq β] in
private theorem interval_count (h : ∀ d, (S.filter fun x => f x = d).card ≤ m)
    (a : ℤ) : (S.filter fun x => |f x - a| ≤ 2).card ≤ 5 * m := by
  let I := Finset.Icc (a-2) (a+2)
  have hI : I.card = 5 := by unfold I; rw [Int.card_Icc]; omega
  have e : (S.filter fun x => |f x - a| ≤ 2) = S.filter fun x => f x ∈ I := by
    ext x
    simp only [I,mem_filter,mem_Icc,abs_le]
    apply and_congr_right
    intro _
    omega
  rw [e, ← sum_card_fiberwise_eq_card_filter]
  exact (sum_le_sum (fun d (_ : d ∈ I) => h d)).trans (by rw [sum_const,smul_eq_mul,hI])

private theorem tagged_count (h : ∀ d, (S.filter fun x => f x = d).card ≤ m)
    (T : Finset β) (A : Finset γ) (tag : γ → β) (point : γ → α) (center : β → ℤ)
    (ht : ∀ e ∈ A, tag e ∈ T) (hs : ∀ e ∈ A, point e ∈ S)
    (hc : ∀ e ∈ A, |f (point e) - center (tag e)| ≤ 2)
    (hi : ∀ e ∈ A, ∀ e' ∈ A, tag e = tag e' → point e = point e' → e = e') :
    A.card ≤ T.card * (5 * m) := by
  have maps : Set.MapsTo tag (A : Set γ) (T : Set β) := ht
  rw [card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _t ∈ T, 5 * m := by
      refine sum_le_sum fun t _ => le_trans ?_ (interval_count h (center t))
      apply card_le_card_of_injOn point
      · intro e he
        obtain ⟨ha, rfl⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hs e ha, hc e ha⟩
      intro e he e' he' eq
      obtain ⟨he,he₁⟩ := mem_filter.mp he
      obtain ⟨he',he₂⟩ := mem_filter.mp he'
      exact hi e he e' he' (he₁.trans he₂.symm) eq
    _ = _ := by rw [sum_const,smul_eq_mul]

end Fibers

variable {K : Subfield ℝ} {P S : Finset (Plane K)}
variable {F G : Plane K → Plane K → ℤ} {H J m C : ℕ}

/-- The sum of the two logs is determined up to one by the length. -/
def Coupled (P : Finset (Plane K)) (F G : Plane K → Plane K → ℤ) : Prop :=
  ∃ q : K → ℤ, ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
    |q (Heron.sq (y-x)) - (F x y + G x y)| ≤ 1

private theorem three_cases (s : Scale F) (k x y : Plane K) (hxy : x ≠ y) (z : ℤ)
    (h : |z - F x y| ≤ 1) :
    |F x k - F y k| ≤ 2 ∨ |F x k - z| ≤ 2 ∨ |F y k - z| ≤ 2 := by
  rw [abs_le] at h
  rw [abs_le,abs_le,abs_le]
  by_cases hx : x = k
  · rw [← hx,s.symm y x]
    omega
  by_cases hy : y = k
  · rw [← hy]
    omega
  have a := s.triangle x y k hxy hx hy
  have b := s.triangle x k y hx hxy (Ne.symm hy)
  have c := s.triangle y k x hy hxy.symm (Ne.symm hx)
  rw [s.symm k y] at b
  rw [s.symm y x, s.symm k x] at c
  omega

private theorem sq_swap (x y : Plane K) : Heron.sq (y-x) = Heron.sq (x-y) := by
  rw [← neg_sub x y]
  simp [Heron.sq]
  ring

private theorem edge_count (s : Scale F) (hc : Coupled P F G)
    (hp : Proper P) (hs : S ⊆ P) (k : Plane K)
    (h : ∀ d, (S.filter fun x => F x k = d).card ≤ m) (d : ℤ) :
    (S.offDiag.filter fun e => G e.1 e.2 = d).card ≤
      (S.card + 2*(distances P).card) * (5*m) := by
  obtain ⟨q,hq⟩ := hc
  let U := S.offDiag.filter fun e => G e.1 e.2 = d
  let a (x : Plane K) := F x k
  let t (e : Plane K × Plane K) := Heron.sq (e.2 - e.1)
  let c (r : K) := q r - d
  let A := U.filter fun e => |a e.1 - a e.2| ≤ 2
  let B := U.filter fun e => |a e.1 - c (t e)| ≤ 2
  let D := U.filter fun e => |a e.2 - c (t e)| ≤ 2
  have endpoints (e) (he : e ∈ U) : e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 :=
    mem_offDiag.mp (mem_filter.mp he).1
  have tag (e) (he : e ∈ U) : t e ∈ distances P := by
    obtain ⟨hx,hy,hn⟩ := endpoints e he
    exact mem_erase.mpr ⟨gap_nonzero (gap_mem (hs hx) (hs hy) hn),
      mem_image.mpr ⟨(e.2,e.1),mem_product.mpr ⟨hs hy,hs hx⟩,rfl⟩⟩
  have cover : U ⊆ A ∪ (B ∪ D) := by
    intro e he
    obtain ⟨hx,hy,hn⟩ := endpoints e he
    have heq := hq _ (hs hx) _ (hs hy) hn
    rw [(mem_filter.mp he).2] at heq
    have cases := three_cases s k e.1 e.2 hn (c (t e)) (by
      unfold c t
      rw [sub_sub]
      rwa [add_comm d])
    simp only [A,B,D,a,mem_union,mem_filter,he,true_and]
    exact cases
  have bdA : A.card ≤ S.card * (5*m) := by
    refine tagged_count h S A Prod.snd Prod.fst a
      (fun e he => (endpoints e (mem_filter.mp he).1).2.1)
      (fun e he => (endpoints e (mem_filter.mp he).1).1)
      (fun _ he => (mem_filter.mp he).2) ?_
    exact fun _ _ _ _ ht he => Prod.ext he ht
  have bdB : B.card ≤ (distances P).card * (5*m) := by
    refine tagged_count h _ B t Prod.fst c (fun e he => tag e (mem_filter.mp he).1)
      (fun e he => (endpoints e (mem_filter.mp he).1).1)
      (fun _ he => (mem_filter.mp he).2) ?_
    intro e he e' he' ht heq
    obtain ⟨hx,hy,hn⟩ := endpoints e (mem_filter.mp he).1
    obtain ⟨_,hy',hn'⟩ := endpoints e' (mem_filter.mp he').1
    unfold t at ht
    rw [← heq] at ht hn'
    exact Prod.ext heq (hp _ (hs hx) _ (hs hy) _ (hs hy') hn hn' ht)
  have bdD : D.card ≤ (distances P).card * (5*m) := by
    refine tagged_count h _ D t Prod.snd c (fun e he => tag e (mem_filter.mp he).1)
      (fun e he => (endpoints e (mem_filter.mp he).1).2.1)
      (fun _ he => (mem_filter.mp he).2) ?_
    intro e he e' he' ht heq
    obtain ⟨hx,hy,hn⟩ := endpoints e (mem_filter.mp he).1
    obtain ⟨hx',_,hn'⟩ := endpoints e' (mem_filter.mp he').1
    unfold t at ht
    rw [← heq] at ht hn'
    rw [sq_swap e.1 e.2, sq_swap e'.1 e.2] at ht
    exact Prod.ext (hp _ (hs hy) _ (hs hx) _ (hs hx') hn.symm hn'.symm ht) heq
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  calc
    _ ≤ S.card * (5*m) + ((distances P).card * (5*m) + (distances P).card * (5*m)) :=
      Nat.add_le_add bdA ((card_union_le _ _).trans (Nat.add_le_add bdB bdD))
    _ = _ := by ring

/-- The only dispersion obstruction we need to rule out is *joint*
dispersion on the same set, with possibly different centers. -/
def EitherPinned (P : Finset (Plane K)) (F G : Plane K → Plane K → ℤ) (H J : ℕ) : Prop :=
  ∀ k ∈ P, ∀ l ∈ P, ∀ S ⊆ P, P.card < S.card * H → ∃ z : ℤ,
    P.card ≤ (S.filter fun x => F x k = z).card * J ∨
    P.card ≤ (S.filter fun x => G x l = z).card * J

def individualBound (C H J : ℕ) : ℕ := J + 2*(1+2*C)*5*(3*J*(8*2^2))*H^2

theorem individual (hp : Proper P) (hc : (distances P).card ≤ C * P.card)
    (hn : H ≤ P.card) (s : Scale F) (r : Scale G) (prod : Coupled P F G)
    (alt : EitherPinned P F G (H * (32*2^2)) J) (k : Plane K) (hk : k ∈ P) :
    Clumped P (fun x => F x k) H (individualBound C H J) := by
  intro S hS hs
  have n₂ : 2 ≤ S.card := by
    by_contra! h
    exact hs.not_ge ((Nat.mul_le_mul_right H (show S.card ≤ 1 by omega)).trans
      (by simpa using hn))
  let cnt (d : ℤ) := (S.filter fun x => F x k = d).card
  obtain ⟨x,_,hm⟩ := exists_max_image S (fun x => cnt (F x k)) (card_pos.mp (by omega))
  let m := cnt (F x k)
  have mx (d : ℤ) : (S.filter fun x => F x k = d).card ≤ m := by
    rcases (S.filter fun x => F x k = d).eq_empty_or_nonempty with he|⟨y,hy⟩
    · rw [he,card_empty]; exact Nat.zero_le _
    obtain ⟨hyS, rfl⟩ := mem_filter.mp hy
    exact hm y hyS
  refine ⟨F x k,?_⟩
  by_cases frequent : P.card ≤ m * J
  · exact frequent.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have pin (l : Plane K) (hl : l ∈ S) :
      Clumped S (fun x => G x l) (32*2^2) J := by
    intro T ht ht'
    have big : P.card < T.card * (H * (32*2^2)) := by
      refine hs.trans_le ((Nat.mul_le_mul_right H ht'.le).trans_eq ?_)
      ring
    obtain ⟨z,hz|hz⟩ := alt k hk l (hS hl) T (ht.trans hS) big
    · have sub := (card_le_card (filter_subset_filter (fun x => F x k = z) ht)).trans (mx z)
      exact (frequent (hz.trans (Nat.mul_le_mul_right _ sub))).elim
    · exact ⟨z,(card_le_card hS).trans hz⟩
  have edge := from_pins G r.compare n₂ (H := 2) pin
  have pos : 0 < S.offDiag.card := by rw [offDiag_card]; exact Nat.sub_pos_of_lt (by nlinarith)
  obtain ⟨d,hd⟩ := edge S.offDiag (Subset.refl _) (by omega)
  have ub := edge_count s prod hp hS k mx d
  have sq_le : S.card^2 ≤ 2*S.offDiag.card := by
    rw [offDiag_card,sq]
    nlinarith [Nat.sub_add_cancel (show S.card ≤ S.card*S.card by nlinarith)]
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ⟨k,hk⟩)
  calc
    _ ≤ S.card^2 * H^2 := by rw [← sq, ← mul_pow]; exact Nat.pow_le_pow_left hs.le _
    _ ≤ 2 * S.offDiag.card * H^2 := Nat.mul_le_mul_right _ sq_le
    _ ≤ 2 * (((P.card + 2*(C*P.card)) * (5*m)) * (3*J*(8*2^2))) * H^2 := by
      have ub' := ub.trans (Nat.mul_le_mul_right _
        (Nat.add_le_add (card_le_card hS) (Nat.mul_le_mul_left _ hc)))
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (hd.trans (Nat.mul_le_mul_right _ ub')))
    _ = P.card * (m * (2*(1+2*C)*5*(3*J*(8*2^2))*H^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

/-- The two readings of a displacement are taken on x+iy and x-iy. -/
def primary (f : Plane K → ℤ) (x y : Plane K) := f (y-x)

def secondary (f : Plane K → ℤ) (x y : Plane K) := f (mirror (y-x))

theorem secondary_scale {f : Plane K → ℤ} (s : Scale (primary f)) : Scale (secondary f) := by
  have inj : Function.Injective (mirror (K := K)) := by
    intro x y h
    simpa [mirror] using! congrArg mirror h
  constructor
  · intro x y
    simp only [secondary,mirror_sub]
    exact s.symm (mirror x) (mirror y)
  intro x y z hxy hxz hyz
  simp only [secondary,mirror_sub]
  exact s.triangle _ _ _ (inj.ne hxy) (inj.ne hxz) (inj.ne hyz)

theorem coupled_infinite (σ : complexField K →+* ℂ) :
    Coupled P (primary (infiniteBin σ)) (secondary (infiniteBin σ)) := by
  refine ⟨fun r => infiniteBin σ (r,0),?_⟩
  intro x _ y _ h
  have h₁ := complexCode_ne_zero (sub_ne_zero.mpr h.symm)
  have h₂ : complexCode (mirror (y-x)) ≠ 0 := by
    apply complexCode_ne_zero
    intro he
    have canc (u : Plane K) (hu : mirror u = 0) : u = 0 := by
      simpa [mirror] using! congrArg mirror hu
    have e : y-x = 0 := canc _ he
    exact (sub_ne_zero.mpr h.symm) e
  dsimp only [primary,secondary,infiniteBin]
  rw [← norm_product, complexCode_cmul, map_mul, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr h₁))
    (norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr h₂)),abs_le]
  exact ⟨by have h := Int.le_floor_add (Real.log ‖σ (complexCode (y-x))‖)
               (Real.log ‖σ (complexCode (mirror (y-x)))‖); omega,
    by have h := Int.le_floor_add_floor (Real.log ‖σ (complexCode (y-x))‖)
          (Real.log ‖σ (complexCode (mirror (y-x)))‖); omega⟩

variable [NumberField (complexField K)]

theorem coupled_finite (p : Prime K) :
    Coupled P (primary (finiteBin p)) (secondary (finiteBin p)) := by
  refine ⟨fun r => finiteBin p (r,0),?_⟩
  intro x hx y hy h
  have eq := WithZero.log_mul (radius_ne p (gap_mem hx hy h)) (mirror_ne p (gap_mem hx hy h))
  unfold radius at eq
  dsimp only [primary,secondary,finiteBin,radius]
  rw [← norm_product, complexCode_cmul, map_mul, eq, sub_self,abs_zero]
  decide

def Dual (P : Finset (Plane K)) (H J : ℕ) : Prop :=
  (∀ σ, EitherPinned P (primary (infiniteBin σ)) (secondary (infiniteBin σ)) H J) ∧
   ∀ p, EitherPinned P (primary (finiteBin p)) (secondary (finiteBin p)) H J

theorem Dual.pinned (hp : Proper P) (hc : (distances P).card ≤ C * P.card)
    (hn : H ≤ P.card) (h : Dual P (H * (32*2^2)) J) :
    Pinned P H (individualBound C H J) :=
  ⟨fun σ => individual hp hc hn (scale_infinite σ)
     (secondary_scale (f := infiniteBin σ) (scale_infinite σ))
     (coupled_infinite σ) (h.1 σ),
   fun p => individual hp hc hn (scale_finite p)
     (secondary_scale (f := finiteBin p) (scale_finite p))
     (coupled_finite p) (h.2 p)⟩

/-- For every dense subset of sites, one coordinate has a frequent pinned
bin. The pin of each coordinate may be chosen independently. -/
def DualInput : Prop :=
  ∀ C b H : ℕ, ∃ J n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    Dual P H J

theorem pin_of_dual (dual : DualInput) : PinInput := by
  intro C b H
  obtain ⟨J,n,h⟩ := dual C b (H * (32*2^2))
  refine ⟨individualBound C H J,n+H,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  exact Dual.pinned hp hd (by omega) (h K hK P (by omega) hp hd)

theorem place_of_dual (cover : CoverInput) (dual : DualInput) : PlaceInput :=
  place_of_pins cover (pin_of_dual dual)

end Erdos657.Lower.LocalSites
