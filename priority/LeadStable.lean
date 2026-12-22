import LeadDepth
import LeadClump
import LeadShell

/-!
# Stability of a high quantile of the gap radius
A strict change in every time window would exhibit an increasing
sequence of exterior layers. The mass at a later index can be arbitrarily
small as a function of the index.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

def Growth (m : ℕ → ℕ) := (∀ i, 3 ≤ m i) ∧ (∀ i, 2*m i ≤ m (i+1))

theorem Growth.mono {m : ℕ → ℕ} (h : Growth m) : Monotone m :=
  monotone_nat_of_le_succ fun i => le_trans (by omega : m i ≤ 2*m i) (h.2 i)

theorem leading_stable (C b : ℕ) (m : ℕ → ℕ) (hm : Growth m) :
    ∃ L n₀ : ℕ, ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ p : Prime K, ∃ i < L, ∃ r : ℤᵐ⁰,
      Quantile P (radius p) (m i) r ∧ Quantile P (radius p) (m (i+1)) r := by
  choose d n clump using fun i : ℕ => lead_clump C b (2*m (2*i+1))
  obtain ⟨L,n₁,stop⟩ := rising_limit C b d
  refine ⟨2*L,n₁ + (range L).sup n + 3,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ p
  have pos : 0 < P.card := by omega
  choose R q using fun i : ℕ => quantile_exists (radius p) (m i) (card_pos.mp pos)
  have inc : Monotone R := fun i j le => (q i).mono (q j) (hm.mono le)
  by_contra fail
  have strict (i) (hi : i < 2*L) : R i < R (i+1) :=
    lt_of_le_of_ne (inc (Nat.le_succ i))
      (fun e => fail ⟨i,hi,R i,q i,e.symm ▸ q (i+1)⟩)
  obtain ⟨o,ho,hT⟩ := (q 0).1
  let T := ball P (radius p) o (R 0)
  have sub : T ⊆ P := filter_subset _ _
  have ot : o ∈ T := mem_filter.mpr ⟨ho,by rw [sub_self,(ultra_radius p).zero]; exact zero_le⟩
  have big : P.card < 2*T.card := by
    have h := (Nat.mul_le_mul_left _ (hm.1 0)).trans hT
    change (P.card - T.card)*3 ≤ P.card at h
    omega
  have small (x) (hx : x ∈ T) : radius p (x-o) ≤ R 0 := (mem_filter.mp hx).2
  have one (i) (hi : i < L) : ∃ s, R (2*i) < s ∧ s ≤ R (2*i+2) ∧ Layer P T p (d i) s := by
    obtain ⟨A,ha,hA,away,between⟩ := lead_shell (ultra_radius p) pos sub big ot
      (fun x hx => (small x hx).trans (inc (Nat.zero_le (2*i)))) (q (2*i))
      (q (2*i+1)) (q (2*i+2)) (strict (2*i) (by omega))
      (inc (by omega : 2*i+1 ≤ 2*i+2)) (hm.2 _) (hm.1 _)
    have nh : n i ≤ P.card := (le_sup (f := n) (mem_range.mpr hi)).trans (by omega)
    obtain ⟨x,hx,hx'⟩ := clump i K hK P nh hp hd p T sub o ot A ha hA away
      (fun y hy => lt_of_le_of_lt zero_le (between y hy).1)
    obtain ⟨h₁,h₂⟩ := between x hx
    refine ⟨_,h₁,h₂,lt_of_le_of_lt zero_le h₁,?_,hx'⟩
    intro y hy z hz
    exact lt_of_le_of_lt (((ultra_radius p).diameter hy hz).trans
      (inc (Nat.zero_le _))) h₁
  choose! s hs ht layer using one
  refine stop K hK P (by omega) hp hd p T sub (by omega) s layer ?_
  intro i j hij hj
  exact lt_of_le_of_lt ((ht i (by omega)).trans (inc (by omega))) (hs j hj)

#print axioms leading_stable

end Erdos657.Lower.LocalSites
