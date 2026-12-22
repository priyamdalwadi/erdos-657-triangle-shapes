import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Selecting a core with many rich neighbors

Finite part of `structure/PHYSICAL.md`, §3. Instead of running the deletion
algorithm, minimize its truncated potential plus a penalty per deleted site.
The count uses ordered pairs, and the diagonal never contributes.
-/

namespace Erdos657.Selection
open Finset

variable {X D : Type*} [DecidableEq X] [DecidableEq D]

def edges (d : X → X → D) (H : Finset X) (r : D) : Finset (X × X) :=
  H.offDiag.filter fun e => d e.1 e.2 = r

def potential (d : X → X → D) (S : Finset D) (m : ℕ) (H : Finset X) : ℕ :=
  ∑ r ∈ S, min m (edges d H r).card

def RichRows (d : X → X → D) (m : ℕ) (G : Finset X) : Prop :=
  ∀ x ∈ G, ∃ J : Finset X, J ⊆ G ∧ 3 * G.card ≤ 4 * J.card ∧
    ∀ y ∈ J, m ≤ (edges d G (d x y)).card

private theorem loss {d : X → X → D} {S : Finset D} {H : Finset X} {x : X} {m : ℕ}
    (hx : x ∈ H) (hinj : Set.InjOn (d x) (H.erase x : Finset X))
    (hS : ∀ y ∈ H.erase x, d x y ∈ S) :
    potential d S m (H.erase x) +
      ((H.erase x).filter fun y => (edges d H (d x y)).card < m).card ≤
      potential d S m H := by
  let B := (H.erase x).filter fun y => (edges d H (d x y)).card < m
  let T := B.image (d x)
  have hT : T ⊆ S := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hr
    exact hS y (mem_filter.mp hy).1
  have hcard : T.card = B.card :=
    card_image_iff.mpr (hinj.mono (show (B : Set X) ⊆ ↑(H.erase x) from filter_subset _ _))
  have hsub (r : D) : edges d (H.erase x) r ⊆ edges d H r :=
    filter_subset_filter _ (offDiag_mono (erase_subset _ _))
  have hcount : (∑ r ∈ S, if r ∈ T then 1 else 0) = B.card := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hT, hcard, Nat.cast_id]
  change potential d S m (H.erase x) + B.card ≤ _
  rw [← hcount, potential, potential, ← sum_add_distrib]
  apply sum_le_sum
  intro r _
  split
  next hr =>
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hr
    obtain ⟨hy', hsmall⟩ := mem_filter.mp hy
    have hstrict : edges d (H.erase x) (d x y) ⊂ edges d H (d x y) := by
      refine ⟨hsub _, fun h => ?_⟩
      have hm : (x, y) ∈ edges d H (d x y) := mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨hx, (mem_erase.mp hy').2, (mem_erase.mp hy').1.symm⟩, rfl⟩
      exact notMem_erase x H (mem_offDiag.mp (mem_filter.mp (h hm)).1).1
    have := card_lt_card hstrict
    omega
  next => simpa using min_le_min_left m (card_le_card (hsub r))

/-- The integer cutoff is a fixed positive fraction of `n` up to rounding. -/
def cutoff (C n : ℕ) : ℕ := n / (128 * (C + 1))

theorem select_core (P : Finset X) (d : X → X → D) (S : Finset D) (C : ℕ)
    (hn : 16 ≤ P.card) (hcount : S.card ≤ C * P.card)
    (hproper : ∀ x ∈ P, Set.InjOn (d x) (P.erase x : Finset X))
    (hS : ∀ x ∈ P, ∀ y ∈ P.erase x, d x y ∈ S) :
    ∃ G ⊆ P, 7 * P.card ≤ 8 * G.card ∧ RichRows d (cutoff C P.card) G := by
  let n := P.card
  let m := cutoff C n
  let cost (H : Finset X) := n * (n - H.card) + 16 * potential d S m H
  obtain ⟨G, hG, hmin⟩ := exists_min_image P.powerset cost ⟨P, mem_powerset.mpr Subset.rfl⟩
  have hGP := mem_powerset.mp hG
  have hcut : 128 * (C + 1) * m ≤ n := Nat.mul_div_le n _
  have hpot : 128 * potential d S m P ≤ n * n := by
    calc
      _ ≤ 128 * (∑ _r ∈ S, m) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => min_le_left _ _)
      _ = 128 * (S.card * m) := by simp
      _ ≤ 128 * (((C + 1) * n) * m) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hcount.trans
          (Nat.mul_le_mul_right _ (Nat.le_succ C))))
      _ = 128 * (C + 1) * m * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right _ hcut
  have hsize : 7 * n ≤ 8 * G.card := by
    have hcmp := hmin P (mem_powerset.mpr Subset.rfl)
    change n * (n - G.card) + 16 * potential d S m G ≤
      n * (n - n) + 16 * potential d S m P at hcmp
    rw [Nat.sub_self, Nat.mul_zero] at hcmp
    have hdel : n * (8 * (n - G.card)) ≤ n * n := by
      rw [← Nat.mul_assoc, Nat.mul_comm n 8, Nat.mul_assoc]
      omega
    have := Nat.le_of_mul_le_mul_left hdel (show 0 < n by unfold n; omega)
    omega
  refine ⟨G, hGP, hsize, ?_⟩
  intro x hx
  have hs : G.erase x ⊆ P.erase x := erase_subset_erase x hGP
  have hlose := loss (d := d) (m := m) hx
    ((hproper x (hGP hx)).mono (show (G.erase x : Set X) ⊆ ↑(P.erase x) from hs))
    (fun y hy => hS x (hGP hx) y (hs hy))
  have hcmp := hmin (G.erase x) (mem_powerset.mpr ((erase_subset _ _).trans hGP))
  have he : (G.erase x).card + 1 = G.card := card_erase_add_one hx
  have hcard : n - (G.erase x).card = n - G.card + 1 := by
    have : G.card ≤ n := card_le_card hGP
    omega
  unfold cost at hcmp
  rw [hcard, Nat.mul_add, Nat.mul_one] at hcmp
  let bad (y : X) := (edges d G (d x y)).card < m
  refine ⟨(G.erase x).filter (fun y => ¬ bad y),
    (filter_subset _ _).trans (erase_subset _ _), ?_, fun y hy =>
      le_of_not_gt (mem_filter.mp hy).2⟩
  have hsplit := card_filter_add_card_filter_not (s := G.erase x) bad
  change potential d S m (G.erase x) + ((G.erase x).filter bad).card ≤ _ at hlose
  change 16 ≤ n at hn
  omega

end Erdos657.Selection
