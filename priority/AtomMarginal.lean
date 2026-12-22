import AtomScale

/-!
# A nonterminal prime forces a large value of each leading digit

If all classes of f were small, a violation of the second thinness
condition would give two separated large balls in g. Read g at the
distance between their centers and f at its original scale on the union.
The parallel-fiber estimate gives a large f class, a contradiction.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

variable {f g : Plane K → ℤᵐ⁰} {r s : ℤᵐ⁰} {J H : ℕ}

def LargeAt (P : Finset (Plane K)) (f : Plane K → ℤᵐ⁰) (r : ℤᵐ⁰) (D : ℕ) :=
  ∃ x ∈ P, P.card ≤ D * (P.filter fun y => f (y-x) < r).card

theorem marginal (ht : Twin) (C J H : ℕ) :
    ∃ D n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ J*P.card →
    ∀ f g : Plane K → ℤᵐ⁰, Models P f g → Ultra g →
    ∀ r M, SpreadAt P f r M → ¬ Thin P f g C H → LargeAt P f r D := by
  let A := 2 * errorFactor (C*H+1) H
  let L := A+H+1
  obtain ⟨d,n,twin⟩ := ht (J*L) L
  let D := L*(d+1)
  refine ⟨D,L*n,?_⟩
  intro K P hn hp hd f g models hg r M hr nt
  by_contra light
  have la : A ≤ L := by unfold L; omega
  have lh : H ≤ L := by unfold L; omega
  have ld : L ≤ D := by unfold D; rw [mul_add,mul_one]; omega
  have small (x) (hx : x ∈ P) :
      D * (P.filter fun y => f (y-x) < r).card < P.card :=
    lt_of_not_ge fun e => light ⟨x,hx,e⟩
  apply nt
  refine ⟨r,hr.1,hr.2.1,?_,?_⟩
  · intro x hx
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (la.trans ld)).trans (small _ hx).le
  intro x hx s big y hy far
  by_contra bad
  let U := ball P g x s
  let V := ball P g y s
  let T := U ∪ V
  have iu : U ⊆ T := subset_union_left
  have iv : V ⊆ T := subset_union_right
  have tx : x ∈ T := iu (closed_center hg hx s)
  have ty : y ∈ T := iv (closed_center hg hy s)
  have sub : T ⊆ P := union_subset (filter_subset _ _) (filter_subset _ _)
  have u : P.card ≤ L*U.card := big.trans (Nat.mul_le_mul_right _ lh)
  have v : P.card ≤ L*V.card := (le_of_not_ge bad).trans
    (by rw [mul_comm]; exact Nat.mul_le_mul_right _ la)
  have size : P.card ≤ L*T.card := u.trans (Nat.mul_le_mul_left _ (card_le_card iu))
  have large : n ≤ T.card := Nat.le_of_mul_le_mul_left (hn.trans size)
    (show 0 < L by unfold L; omega)
  have first : SpreadAt T f r T.card := by
    refine attained hr.1 (fun a ha b hb => hr.2.1 _ (sub ha) _ (sub hb)) ?_
    intro z hz
    by_contra! all
    have incl : T ⊆ P.filter fun w => f (w-z) < r :=
      fun w hw => mem_filter.mpr ⟨sub hw,all w hw⟩
    exact (small _ (sub hz)).not_ge (size.trans (Nat.mul_le_mul ld (card_le_card incl)))
  obtain ⟨hs,second⟩ := gap_scale hg hx hy far
  obtain ⟨F,field,X,Y,h,e⟩ := models T sub ⟨x,tx⟩ r _ first second
  have diff : Y x ≠ Y y := by
    intro b
    exact lt_irrefl _ ((e y ty x tx).2.mp b.symm)
  obtain ⟨z,hz,atom⟩ := twin K T large (sub_proper hp sub) (sub_distances hd sub size)
    F Y X h.swap U iu V iv ((card_le_card sub).trans u) ((card_le_card sub).trans v)
    _ _ diff (fun w hw => (e _ (iu hw) x tx).2.mpr ((mem_filter.mp hw).2.trans_lt hs))
    (fun w hw => (e _ (iv hw) y ty).2.mpr ((mem_filter.mp hw).2.trans_lt hs))
  apply (small _ (sub hz)).not_ge
  refine (size.trans (Nat.mul_le_mul_left _ atom)).trans ?_
  rw [← mul_assoc]
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) (card_le_card ?_)
  intro w hw
  obtain ⟨hw,_,he⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨sub hw,(e w hw z hz).1.mp he⟩

#print axioms marginal
end Erdos657.Geometry.Residues
