import TubeCount

/-!
# Equal lengths with prescribed endpoint labels

For an ordered family of edges, the joint labels record the distance
and both endpoint cells. An upper bound for the number of joint labels
gives many comparisons with both matches within cells. Reversing the
second edge aligns the two matches with the direct motion convention.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {E L : Finset (Plane K × Plane K)}
  {C R H D I : ℕ} {S : Finset (Quad K)} {p : Quad K}
  {α β ι : Type}

variable [DecidableEq α]

def collisions (A : Finset ι) (f : ι → α) :=
  (A ×ˢ A).filter fun p => f p.1 = f p.2

theorem collision_lower (A : Finset ι) (f : ι → α) :
    A.card^2 ≤ (A.image f).card * (collisions A f).card := by
  let T := A.image f
  let F (d) := A.filter fun e => f e = d
  have hit : Set.MapsTo f (A : Set ι) T := fun _ h => mem_image_of_mem _ h
  have hi : (∑ d ∈ T, (F d).card^2) ≤ (collisions A f).card := by
    have e : (∑ d ∈ T, (F d).card^2) = (T.biUnion fun d => F d ×ˢ F d).card := by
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
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℕ)) (fun d => (F d).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  rw [card_eq_sum_card_fiberwise hit]
  exact cs.trans (Nat.mul_le_mul_left _ hi)

theorem collision_upper (A : Finset ι) (f : ι → α)
    (h : ∀ x ∈ A, R*(A.filter fun y => f x = f y).card ≤ A.card) :
    R*(collisions A f).card ≤ A.card^2 := by
  have hit : Set.MapsTo Prod.fst (collisions A f : Set (ι × ι)) A :=
    fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  rw [card_eq_sum_card_fiberwise hit,mul_sum,sq,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => (Nat.mul_le_mul_left R ?_).trans (h x hx)
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp a).2,e ▸ b⟩
  intro p hp q hq e
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e

def joint (q : Plane K → α) (e : Plane K × Plane K) := (len e,q e.1,q e.2)

def block (E : Finset (Plane K × Plane K)) (q : Plane K → α) :=
  (collisions E (joint q)).image rev

variable {q : Plane K → α}

theorem block_spec (h : p ∈ block E q) :
    p.1 ∈ E ∧ p.2.swap ∈ E ∧ len p.1 = len p.2 ∧ q p.1.1 = q p.2.2 ∧ q p.1.2 = q p.2.1 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨h,eq⟩ := mem_filter.mp hp
  obtain ⟨a,b⟩ := mem_product.mp h
  simp only [joint,Prod.mk.injEq] at eq
  exact ⟨a,b,eq.1.trans (by
    simp only [rev,len,Prod.fst_swap,Prod.snd_swap,Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring),eq.2⟩

theorem block_sub (he : E ⊆ P ×ˢ P) : block E q ⊆ cycles P P := by
  intro p h
  obtain ⟨a,b,e,_⟩ := block_spec h
  obtain ⟨hx,hy⟩ := mem_product.mp (he b)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨he a,mem_product.mpr ⟨hy,hx⟩⟩,e⟩

theorem block_matches (he : E ⊆ P ×ˢ P) (ne : ∀ e ∈ E, e.1 ≠ e.2) :
    Matches (block E q) (collisions P q) := by
  intro p h
  obtain ⟨a,b,_,e,f⟩ := block_spec h
  obtain ⟨hx,hy⟩ := mem_product.mp (he a)
  obtain ⟨hz,hw⟩ := mem_product.mp (he b)
  exact ⟨ne _ a,mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,e⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨hy,hw⟩,f⟩⟩

theorem block_lower (E : Finset (Plane K × Plane K)) (q : Plane K → α) :
    E.card^2 ≤ (E.image (joint q)).card * (block E q).card := by
  rw [block,card_image_of_injective _ (Function.LeftInverse.injective (g := rev) rev_rev)]
  exact collision_lower _ _

#print axioms block_lower
#print axioms block_matches
#print axioms collision_upper
end Erdos657.Geometry.IslandForce


/-!
# Direct motions of high multiplicity on a sparse match family

The small-match incidence bound is used at the scale of the match
family. The cutoff on the population is independent of the labels,
the edge family and the multiplicity threshold.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {E L : Finset (Plane K × Plane K)}
  {C R H D I : ℕ} {S : Finset (Quad K)} {p : Quad K}
  {α β ι : Type}

def richPart (S : Finset (Quad K)) (H : ℕ) := S \ low spin H S

theorem richPart_spec (hp : p ∈ richPart S H) :
    p ∈ S ∧ H < (S.filter fun p' => spin p' = spin p).card := by
  obtain ⟨h,a⟩ := mem_sdiff.mp hp
  exact ⟨h,lt_of_not_ge fun bad => a (mem_filter.mpr ⟨h,bad⟩)⟩

theorem low_mult (S : Finset (Quad K)) (H : ℕ) : Multiplicity (low spin H S) H := by
  intro g
  let T := (low spin H S).filter fun p => spin p = g
  rcases T.eq_empty_or_nonempty with e|⟨p,hp⟩
  · exact (show T.card ≤ H by rw [e,card_empty]; omega)
  obtain ⟨hp,e⟩ := mem_filter.mp hp
  rw [← e]
  exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (mem_filter.mp hp).2

theorem sqrt_cost {s n : ℕ} (h : R^2*s ≤ n^2) : R^3*s*Nat.sqrt s ≤ n^3 := by
  have sn : R*Nat.sqrt s ≤ n := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ (Nat.sqrt_le' s)).trans h
  exact (show R^3*s*Nat.sqrt s = R^2*s*(R*Nat.sqrt s) by ring).le.trans
    ((Nat.mul_le_mul h sn).trans_eq (by ring))

theorem localized_low (C R : ℕ) (hr : 0 < R) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ L ⊆ P ×ˢ P, R^2*L.card ≤ P.card^2 →
    ∀ S ⊆ cycles P P, Matches S L → ∀ H : ℕ,
    R^3*(low spin H S).card ≤ 12202417*H*P.card^3 := by
  obtain ⟨n,f⟩ := localized C (R^3) (by positivity)
  refine ⟨n,?_⟩
  intro K P hn hp hd L sub sm S hs h H
  have use := f K P hn hp hd L sub (low spin H S) ((filter_subset _ _).trans hs)
    (fun p hp => h _ (mem_filter.mp hp).1) H (low_mult S H)
  linarith only [use,Nat.mul_le_mul_left H (sqrt_cost sm)]

theorem rich_lower (C R : ℕ) (hr : 0 < R) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ L ⊆ P ×ˢ P, R^2*L.card ≤ P.card^2 →
    ∀ S ⊆ cycles P P, Matches S L → ∀ D H : ℕ, P.card^3 ≤ D*S.card →
    24404834*H*D ≤ R^3 → P.card^3 ≤ 2*D*(richPart S H).card := by
  obtain ⟨n,f⟩ := localized_low C R hr
  refine ⟨n,?_⟩
  intro K P hn hp hd L sub sm S hs h D H many limit
  have few := f K P hn hp hd L sub sm S hs h H
  have split := card_sdiff_add_card_eq_card (show low spin H S ⊆ S from filter_subset _ _)
  have lose : 2*D*(low spin H S).card ≤ P.card^3 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hr 3)
    linarith only [Nat.mul_le_mul_left (2*D) few,Nat.mul_le_mul_right (P.card^3) limit]
  unfold richPart
  linarith only [many,lose,congrArg (fun t => 2*D*t) split]

#print axioms rich_lower
end Erdos657.Geometry.IslandForce


/-!
# A sufficient finite cut for forcing rich direct motions

The cost of a cut is the number of ordered pairs of endpoint labels
remaining possible after fixing a true length. The force estimate
uses that cost, not the product of the two alphabet sizes.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {E L : Finset (Plane K × Plane K)}
  {C R H D I : ℕ} {S : Finset (Quad K)} {p : Quad K}
  {α β ι : Type}

def realized [DecidableEq α] (E : Finset (Plane K × Plane K)) (q : Plane K → α) (d : K) :=
  (E.filter fun e => len e = d).image (fun e => (q e.1,q e.2))

theorem joint_bound [DecidableEq α] (q : Plane K → α)
    (he : E ⊆ P ×ˢ P) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (cost : ∀ d : K, (realized E q d).card ≤ D) :
    (E.image (joint q)).card ≤ D * (distances P).card := by
  have incl : E.image (joint q) ⊆ (distances P).biUnion fun d =>
      (realized E q d).image (fun p => (d,p)) := by
    intro a h
    obtain ⟨e,he',rfl⟩ := mem_image.mp h
    obtain ⟨x,y⟩ := e
    obtain ⟨hx,hy⟩ := mem_product.mp (he he')
    have mem : len (x,y) ∈ distances P :=
      mem_erase.mpr ⟨gap_nonzero (gap_mem hx hy (ne _ he')),
        mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩⟩
    exact mem_biUnion.mpr ⟨_,mem,mem_image.mpr ⟨(q x,q y),
      mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨he',rfl⟩,rfl⟩,rfl⟩⟩
  refine ((card_le_card incl).trans card_biUnion_le).trans ?_
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun d _ => card_image_le.trans (cost d)

theorem cut_count [DecidableEq α] (q : Plane K → α)
    (hn : 0 < P.card) (hd : (distances P).card ≤ C*P.card)
    (he : E ⊆ P ×ˢ P) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (size : P.card^2 ≤ I*E.card) (cost : ∀ d : K, (realized E q d).card ≤ D) :
    P.card^3 ≤ I^2*D*C*(block E q).card := by
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = (P.card^2)^2 := by ring
    _ ≤ (I*E.card)^2 := Nat.pow_le_pow_left size _
    _ = I^2*E.card^2 := mul_pow _ _ _
    _ ≤ I^2*(D*(C*P.card)*(block E q).card) := by
      exact Nat.mul_le_mul_left _ ((block_lower E q).trans (Nat.mul_le_mul_right _
        ((joint_bound q he ne cost).trans (Nat.mul_le_mul_left _ hd))))
    _ = _ := by ring

theorem cut_forces (C R : ℕ) (hr : 0 < R) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (α : Type) [DecidableEq α] (q : Plane K → α),
    R^2*(collisions P q).card ≤ P.card^2 →
    ∀ E ⊆ P ×ˢ P, (∀ e ∈ E, e.1 ≠ e.2) →
    ∀ I D H : ℕ, P.card^2 ≤ I*E.card → (∀ d : K, (realized E q d).card ≤ D) →
    24404834*H*(I^2*D*C) ≤ R^3 →
    P.card^3 ≤ 2*(I^2*D*C)*(richPart (block E q) H).card := by
  obtain ⟨n,f⟩ := rich_lower C R hr
  refine ⟨n+1,?_⟩
  intro K P hn hp hd α inst q sm E he ne I D H size cost limit
  exact f K P (by omega) hp hd _ (filter_subset _ _) sm _ (block_sub he)
    (block_matches he ne) _ _ (cut_count q (by omega) hd he ne size cost) limit

#print axioms cut_forces
end Erdos657.Geometry.IslandForce
