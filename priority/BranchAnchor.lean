import RichJoined

/-!
# A radial anchor inside a large terminal population

Many pairs at one ultrametric radius give a site with many neighbors of
large degree at that radius. An external pin sees all these neighbors at
the larger radius. An internal pin sees either the neighbors themselves
or all neighbors of one closer site at the specified radius.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

section Counting
variable {α : Type*} {T : Finset α} {n J : ℕ}

private theorem row_card (T : Finset α) (D : α → α → Prop) [DecidableRel D] :
    ((T ×ˢ T).filter fun p => D p.1 p.2).card =
      ∑ x ∈ T, (T.filter fun y => D x y).card := by
  have h : (∑ p ∈ T ×ˢ T, if D p.1 p.2 then (1 : ℕ) else 0) =
      ∑ x ∈ T, ∑ y ∈ T, if D x y then (1 : ℕ) else 0 := sum_product _ _ _
  simpa only [sum_boole,Nat.cast_id] using h

private theorem many_neighbors (D : α → α → Prop) [DecidableRel D] (sym : ∀ x y, D x y → D y x)
    (hn : 0 < n) (ht : T.card ≤ n)
    (hd : n^2 ≤ ((T ×ˢ T).filter fun p => D p.1 p.2).card * J) :
    ∃ o ∈ T, n ≤ (T.filter fun y => D o y ∧
      n ≤ (T.filter fun z => D y z).card * (4*J)).card * (4*J) := by
  let A (x : α) := n ≤ (T.filter fun z => D x z).card * (4*J)
  let high (x y : α) := D x y ∧ A y
  let low (x y : α) := D x y ∧ ¬ A x
  let pairs (R : α → α → Prop) [DecidableRel R] := (T ×ˢ T).filter fun p => R p.1 p.2
  have bound (R : α → α → Prop) [DecidableRel R]
      (h : ∀ x ∈ T, (T.filter (R x)).card * (4*J) ≤ n) :
      (pairs R).card * (4*J) ≤ n^2 := by
    unfold pairs
    rw [row_card, sum_mul]
    refine (sum_le_sum h).trans ?_
    rw [sum_const,smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ ht
  have hl : (pairs low).card * (4*J) ≤ n^2 := by
    refine bound low ?_
    intro x _
    by_cases hx : A x
    · simp [low,hx]
    have sub : T.filter (low x) ⊆ T.filter (D x) := fun _ h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (le_of_not_ge hx)
  have cover : pairs D ⊆ pairs high ∪ (pairs low).image Prod.swap := by
    intro p h
    obtain ⟨h,e⟩ := mem_filter.mp h
    by_cases hy : A p.2
    · exact mem_union_left _ (mem_filter.mpr ⟨h,e,hy⟩)
    obtain ⟨hx,hz⟩ := mem_product.mp h
    exact mem_union_right _ (mem_image.mpr ⟨p.swap,mem_filter.mpr
      ⟨mem_product.mpr ⟨hz,hx⟩,sym _ _ e,hy⟩,rfl⟩)
  have cnt : (pairs D).card ≤ (pairs high).card + (pairs low).card :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
  by_contra! fail
  have hh := bound high (fun x hx => (fail x hx).le)
  change n^2 ≤ (pairs D).card * J at hd
  have h := Nat.mul_le_mul_right (4*J) cnt
  rw [add_mul] at h
  linarith only [hd, h, hl, hh, pow_pos hn 2]

end Counting

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {g : Plane K → ℤᵐ⁰}
  {J : ℕ} {b : ℤᵐ⁰}

theorem Ultra.swap (h : Ultra g) (x y : Plane K) : g (x-y) = g (y-x) := by
  have aux (u v : Plane K) : g (u-v) ≤ g (v-u) := by
    simpa only [zero_sub,neg_sub] using h.sub 0 (v-u) (g (v-u))
      (h.zero.le.trans zero_le) le_rfl
  exact le_antisymm (aux x y) (aux y x)

theorem Ultra.tri (h : Ultra g) (x y z : Plane K) :
    g (x-y) ≤ max (g (x-z)) (g (y-z)) := by
  simpa only [sub_sub_sub_cancel_right] using
    h.sub (x-z) (y-z) _ (le_max_left _ _) (le_max_right _ _)

theorem Ultra.long_side (h : Ultra g) {x y z : Plane K}
    (lt : g (y-z) < g (x-z)) : g (x-y) = g (x-z) := by
  refine le_antisymm ((h.tri x y z).trans (max_eq_left lt.le).le) ?_
  have h' := h.tri x z y
  rw [h.swap z y] at h'
  exact (le_max_iff.mp h').resolve_right lt.not_ge

theorem anchor_of_many (h : Ultra g) (hn : 0 < P.card) (ht : T ⊆ P)
    (many : P.card^2 ≤ ((T ×ˢ T).filter fun e => g (e.1-e.2) = b).card * J) :
    ∃ o ∈ T, ∀ x : Plane K,
      P.card ≤ (T.filter fun y => g (x-y) = max b (g (x-o))).card * (4*J) := by
  obtain ⟨o,ho,large⟩ := many_neighbors (fun u v => g (u-v) = b)
    (fun u v e => (h.swap v u).trans e) hn (card_le_card ht) many
  refine ⟨o,ho,?_⟩
  intro x
  rcases lt_or_ge b (g (x-o)) with far | near
  · rw [max_eq_right far.le]
    refine large.trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    intro y hy
    obtain ⟨hy,eq,_⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,h.long_side (by rw [h.swap y o,eq]; exact far)⟩
  rw [max_eq_left near]
  by_cases close : ∃ y ∈ T, g (x-y) < b ∧
      P.card ≤ (T.filter fun z => g (y-z) = b).card * (4*J)
  · obtain ⟨y,_,lt,hy⟩ := close
    refine hy.trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    intro z hz
    obtain ⟨hz,eq⟩ := mem_filter.mp hz
    have e := (h.swap z y).trans eq
    exact mem_filter.mpr ⟨hz,(h.swap x z).trans ((h.long_side (lt.trans_eq e.symm)).trans e)⟩
  refine large.trans (Nat.mul_le_mul_right _ (card_le_card ?_))
  intro y hy
  obtain ⟨hy,eq,dy⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hy,le_antisymm ((h.tri x y o).trans ?_) ?_⟩
  · exact max_le near ((h.swap y o).trans eq).le
  exact le_of_not_gt fun lt => close ⟨y,hy,lt,dy⟩


section Secondary
variable {F G : Plane K → Plane K → ℤ} {H : ℕ}

theorem Coupled.swap (h : Coupled P F G) : Coupled P G F := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q,fun x hx y hy he => by rw [add_comm]; exact hq x hx y hy he⟩

theorem EitherPinned.swap (h : EitherPinned P F G H J) : EitherPinned P G F H J := by
  intro k hk l hl S hs hS
  obtain ⟨z,hz⟩ := h l hl k hk S hs hS
  exact ⟨z,hz.symm⟩

theorem secondary_clumped (C bdeg H : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K bdeg, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      let _ : NumberField (complexField K) := complexField_numberField hK
      ∀ p : Prime K, Clumped P.offDiag
        (fun e => secondary (finiteBin p) e.1 e.2) H J := by
  have dual := dual_of_crossed (crossed_of_sparse (sparse_of_incidence Geometry.small_incidence))
  obtain ⟨J,n,h⟩ := dual C bdeg ((32*H^2)*(32*2^2))
  refine ⟨3 * individualBound C (32*H^2) J * (8*H^2),n + 32*H^2 + 2,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ p
  have both := (h K hK P (by omega) hp hd).2 p
  have sec := secondary_scale (f := finiteBin p) (scale_finite p)
  exact from_pins _ sec.compare (by omega) (individual hp hd (by omega)
    sec (scale_finite p) (coupled_finite p).swap both.swap)

end Secondary

private theorem diag_estimate {α : Type*} [DecidableEq α] {A : Finset α} (h : 2 ≤ A.card) :
    A.card^2 ≤ 2*A.offDiag.card := by
  rw [offDiag_card,sq]
  nlinarith [Nat.sub_add_cancel (show A.card ≤ A.card*A.card by nlinarith)]

private theorem many_pairs {H : ℕ} (h : H*2 ≤ P.card) (hT : P.card ≤ H*T.card)
    (hn : 2 ≤ P.card) :
    P.offDiag.card < T.offDiag.card * (2*H^2+1) := by
  have hH : 0 < H := Nat.pos_of_mul_pos_right ((by omega : 0 < P.card).trans_le hT)
  have h₂ : 2 ≤ T.card := Nat.le_of_mul_le_mul_left (h.trans hT) hH
  have pos : 0 < T.offDiag.card := by rw [offDiag_card]; exact Nat.sub_pos_of_lt (by nlinarith)
  calc
    _ ≤ P.card^2 := by rw [offDiag_card,sq]; exact Nat.sub_le _ _
    _ ≤ (H*T.card)^2 := Nat.pow_le_pow_left hT 2
    _ = T.card^2 * H^2 := by rw [mul_pow,mul_comm]
    _ ≤ (2*T.offDiag.card) * H^2 := Nat.mul_le_mul_right _ (diag_estimate h₂)
    _ = T.offDiag.card * (2*H^2) := by ring
    _ < T.offDiag.card * (2*H^2+1) := Nat.mul_lt_mul_of_pos_left (by omega) pos

theorem anchor_of_secondary [NumberField (complexField K)] {H : ℕ} (p : Prime K)
    (hn : 2 ≤ P.card) (h : H*2 ≤ P.card) (ht : T ⊆ P) (hT : P.card ≤ H*T.card)
    (hc : Clumped P.offDiag (fun e => secondary (finiteBin p) e.1 e.2) (2*H^2+1) J) :
    ∃ o ∈ T, ∃ b : ℤᵐ⁰, 0 < b ∧ ∀ x ∈ P,
      P.card ≤ (T.filter fun y =>
        (radius p ∘ mirror) (x-y) = max b ((radius p ∘ mirror) (x-o))).card * (4*(2*J)) := by
  have sub : T.offDiag ⊆ P.offDiag := by
    intro e he
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp he
    exact mem_offDiag.mpr ⟨ht hx,ht hy,ne⟩
  obtain ⟨d,hd⟩ := hc _ sub (many_pairs h hT hn)
  let g := radius p ∘ mirror
  let A := T.offDiag.filter fun e => secondary (finiteBin p) e.1 e.2 = d
  have pairs : P.card^2 ≤ A.card * (2*J) :=
    (diag_estimate hn).trans ((Nat.mul_le_mul_left _ hd).trans_eq (by unfold A; ring))
  have pos : 0 < P.card := by omega
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_mul_pos_right ((pow_pos pos 2).trans_le pairs))
  let b := g (w.2-w.1)
  have nz (e : Plane K × Plane K) (he : e ∈ A) : g (e.2-e.1) ≠ 0 := by
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp (mem_filter.mp he).1
    exact mirror_ne p (gap_mem hx hy ne)
  have hb : 0 < b := lt_of_le_of_ne zero_le (Ne.symm (nz _ hw))
  have same : A ⊆ (T ×ˢ T).filter fun e => g (e.1-e.2) = b := by
    intro e he
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp he).1
    have eq : WithZero.log (g (e.2-e.1)) = WithZero.log b :=
      (mem_filter.mp he).2.trans (mem_filter.mp hw).2.symm
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,((ultra_mirror p).swap e.1 e.2).trans ?_⟩
    exact le_antisymm ((WithZero.log_le_log (nz e he) hb.ne').mp eq.le)
      ((WithZero.log_le_log hb.ne' (nz e he)).mp eq.ge)
  obtain ⟨o,ho,hx⟩ := anchor_of_many (ultra_mirror p) pos ht
    (pairs.trans (Nat.mul_le_mul_right _ (card_le_card same)))
  exact ⟨o,ho,b,hb,fun x _ => hx x⟩

theorem branch_anchor (C bdeg : ℕ) :
    ∃ J n₀ : ℕ, 0 < J ∧ ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K bdeg,
    ∀ P : Finset (Plane K), n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ p : Prime K, ∀ T ⊆ P, P.card ≤ 20000*T.card →
    ∃ o ∈ T, ∃ b : ℤᵐ⁰, 0 < b ∧ ∀ x ∈ P,
      P.card ≤ (T.filter fun y =>
        (radius p ∘ mirror) (x-y) = max b ((radius p ∘ mirror) (x-o))).card * J := by
  obtain ⟨J,n,h⟩ := secondary_clumped C bdeg (2*20000^2+1)
  refine ⟨4*(2*J)+1,n+40000,Nat.succ_pos _,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ p T ht hT
  obtain ⟨o,ho,b,hb,hx⟩ := anchor_of_secondary (H := 20000) p (by omega) (by omega) ht hT
    (h K hK P (by omega) hp hd p)
  exact ⟨o,ho,b,hb,fun x hxp =>
    (hx x hxp).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

#print axioms anchor_of_many
#print axioms secondary_clumped
#print axioms branch_anchor

end Erdos657.Lower.LocalSites
