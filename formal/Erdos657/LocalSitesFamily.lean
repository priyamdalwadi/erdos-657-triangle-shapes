import Erdos657.LocalSitesCost

/-!
# A finite approximate cover for events with a margin

Each row encodes the labels seen by a pin. On a set distinguished by an
event in label space, the event sum has a gap. A mistaken prediction costs
at least one row length in squared error. Updating all mistaken rows adds
at most a factor of three to the number of distinct rows. The resulting
uniform templates work for any number of events simultaneously.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset
open scoped Classical

section Approximate
variable {α β : Type*}

/-- An event on labels separates members of A from nonmembers. The gap
on both sides is at least the number of labels, after rescaling the rows. -/
def Margin (P : Finset α) (D : Finset β) (h : α → β → ℤ) (A : Finset α) : Prop :=
  ∃ T ⊆ D, ∃ u : ℤ, ∀ x ∈ P,
    (x ∈ A → u + D.card ≤ ∑ d ∈ T, h x d) ∧
    (x ∉ A → (∑ d ∈ T, h x d) + D.card ≤ u)

def rowError (D : Finset β) (h f : β → ℤ) := ∑ d ∈ D, (h d - f d)^2

def mistakes (P A U : Finset α) := P.filter fun x => ¬ (x ∈ A ↔ x ∈ U)

private def shift (T : Finset β) (f : β → ℤ) (z : ℤ) (d : β) : ℤ :=
  f d + if d ∈ T then z else 0

private theorem update_error {T D : Finset β} (ht : T ⊆ D) (h f : β → ℤ) (z : ℤ) :
    rowError D h (shift T f z) + 2 * z * ((∑ d ∈ T, h d) - ∑ d ∈ T, f d) =
      rowError D h f + T.card * z^2 := by
  have diff : rowError D h (shift T f z) - rowError D h f =
      ∑ d ∈ T, (z^2 - 2*z*(h d-f d)) := by
    unfold rowError
    rw [← sum_sub_distrib]
    symm
    calc
      _ = ∑ d ∈ T, ((h d - shift T f z d)^2 - (h d-f d)^2) := by
        refine sum_congr rfl fun d hd => ?_
        rw [shift, if_pos hd]
        ring
      _ = _ := sum_subset ht fun d _ hd => by simp [shift,hd]
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at diff
  linarith only [diff]

private def improve (A U : Finset α) (T : Finset β) (f : α → β → ℤ) (x : α) : β → ℤ :=
  if x ∈ A then if x ∈ U then f x else shift T (f x) 1
  else if x ∈ U then shift T (f x) (-1) else f x

private theorem improve_card (P A U : Finset α) (T : Finset β) (f : α → β → ℤ) :
    (P.image (improve A U T f)).card ≤ (P.image f).card * 3 := by
  let F := P.image f
  let g (z : ℤ) := F.image (fun v => shift T v z)
  have sub : P.image (improve A U T f) ⊆ F ∪ (g 1 ∪ g (-1)) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have hv : f x ∈ F := mem_image_of_mem _ hx
    have go (z : ℤ) : shift T (f x) z ∈ g z := mem_image_of_mem _ hv
    simp only [mem_union, improve]
    split_ifs <;> aesop
  calc
    _ ≤ F.card + ((g 1).card + (g (-1)).card) := (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    _ ≤ F.card + (F.card + F.card) := Nat.add_le_add_left (Nat.add_le_add
      card_image_le card_image_le) _
    _ = _ := by unfold F; ring

private theorem improve_error {P A U : Finset α} {D T : Finset β} {u : ℤ}
    {h f : α → β → ℤ} (ht : T ⊆ D)
    (sep : ∀ x ∈ P, (x ∈ A → u + D.card ≤ ∑ d ∈ T, h x d) ∧
      (x ∉ A → (∑ d ∈ T, h x d) + D.card ≤ u))
    (pred : ∀ x ∈ P, x ∈ U ↔ u ≤ ∑ d ∈ T, f x d) :
    (∑ x ∈ P, rowError D (h x) (improve A U T f x)) +
      ((mistakes P A U).card : ℤ) * D.card ≤ ∑ x ∈ P, rowError D (h x) (f x) := by
  have hs : ((mistakes P A U).card : ℤ) * D.card =
      ∑ x ∈ P, if ¬ (x ∈ A ↔ x ∈ U) then (D.card : ℤ) else 0 := by
    rw [← sum_filter, sum_const,nsmul_eq_mul]
    rfl
  rw [hs, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have htd : (T.card : ℤ) ≤ D.card := by exact_mod_cast card_le_card ht
  by_cases ha : x ∈ A <;> by_cases hu : x ∈ U
  · simp [improve,ha,hu]
  · have herr := update_error ht (h x) (f x) 1
    simp [improve,ha,hu]
    linarith only [herr,htd,(sep x hx).1 ha,not_le.mp (mt (pred x hx).mpr hu)]
  · have herr := update_error ht (h x) (f x) (-1)
    simp [improve,ha,hu]
    linarith only [herr,htd,(sep x hx).2 ha,(pred x hx).mp hu]
  · simp [improve,ha,hu]

def templates (P : Finset α) (f : α → β → ℤ) :=
  (P.image f).powerset.image fun S => P.filter fun x => f x ∈ S

private theorem predict (P : Finset α) (f : α → β → ℤ) (T : Finset β) (u : ℤ) :
    ∃ U ∈ templates P f, ∀ x ∈ P, x ∈ U ↔ u ≤ ∑ d ∈ T, f x d := by
  let S := (P.image f).filter fun v => u ≤ ∑ d ∈ T, v d
  refine ⟨P.filter fun x => f x ∈ S,mem_image.mpr
    ⟨S,mem_powerset.mpr (filter_subset _ _),rfl⟩,?_⟩
  intro x hx
  simp only [S,mem_filter,hx,mem_image_of_mem f hx,true_and]

def templateBound (M R : ℕ) := 2^(3^(M*R+1))

theorem approximate (P : Finset α) (D : Finset β) (h : α → β → ℤ) (M R : ℕ)
    (hp : 0 < P.card) (hd : 0 < D.card)
    (hm : (∑ x ∈ P, rowError D (h x) 0) ≤ (M : ℤ)*P.card*D.card) :
    ∃ B : Finset (Finset α), B.card ≤ templateBound M R ∧
      ∀ A : Finset α, Margin P D h A → ∃ U ∈ B, (mistakes P A U).card * R ≤ P.card := by
  by_contra! fail
  let E (f : α → β → ℤ) := ∑ x ∈ P, rowError D (h x) (f x)
  have run (k : ℕ) (hk : k ≤ M*R+1) :
      ∃ f : α → β → ℤ, (P.image f).card ≤ 3^k ∧
        (R:ℤ)*E f + k*P.card*D.card ≤ (R:ℤ)*(M*P.card*D.card) := by
    induction k with
    | zero =>
      refine ⟨fun _ => 0, ?_, ?_⟩
      · simp [image_const,card_pos.mp hp]
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg R)
    | succ k ih =>
      obtain ⟨f,hf,he⟩ := ih (by omega)
      have bd : (templates P f).card ≤ templateBound M R := by
        refine card_image_le.trans ?_
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) (hf.trans
          (Nat.pow_le_pow_right (by decide) (by omega)))
      obtain ⟨A,⟨T,ht,u,hs⟩,hbad⟩ := fail (templates P f) bd
      obtain ⟨U,hU,pr⟩ := predict P f T u
      refine ⟨improve A U T f, (improve_card _ _ _ _ _).trans ?_,?_⟩
      · rw [pow_succ]; exact Nat.mul_le_mul_right _ hf
      have drop : E (improve A U T f) + ((mistakes P A U).card:ℤ)*D.card ≤ E f :=
        improve_error ht hs pr
      have big : (P.card:ℤ) ≤ ((mistakes P A U).card:ℤ)*R := by
        exact_mod_cast (hbad U hU).le
      rw [Nat.cast_succ]
      linarith only [he,mul_le_mul_of_nonneg_left drop (Int.natCast_nonneg R),
        mul_le_mul_of_nonneg_right big (Int.natCast_nonneg D.card)]
  obtain ⟨f,_,he⟩ := run (M*R+1) le_rfl
  have pos : 0 ≤ E f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  push_cast at he
  have hpd : (0:ℤ) < (P.card:ℤ)*D.card := by positivity
  linarith only [hpd,he,mul_nonneg (Int.natCast_nonneg R) pos]

end Approximate
end Erdos657.Lower.LocalSites
