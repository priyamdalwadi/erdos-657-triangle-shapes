import NestedCutsAddress
import NestedCutsPrune

/-!
# Population retained by all cuts and by pruning

The independent losses cost at most 2L/D of the original mass.
Pruning costs at most another L/(100(L+1)).
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Geometry.Grid
open scoped Classical

variable {ι α : Type} {V W Z : Finset ι} {L D : ℕ}

theorem common_core (S : ℕ → Finset ι)
    (loss : ∀ i < L, D * (V \ S i).card ≤ 2*V.card) :
    ∃ Z ⊆ V, (∀ i < L, Z ⊆ S i) ∧ D * (V \ Z).card ≤ 2*L*V.card := by
  let E := (range L).biUnion (fun i => V \ S i)
  refine ⟨V \ E,sdiff_subset,?_,?_⟩
  · intro i hi x hx
    obtain ⟨hv,ne⟩ := mem_sdiff.mp hx
    exact of_not_not fun e => ne (mem_biUnion.mpr
      ⟨i,mem_range.mpr hi,mem_sdiff.mpr ⟨hv,e⟩⟩)
  have s : V \ (V \ E) ⊆ E := by
    intro x hx
    obtain ⟨hv,ne⟩ := mem_sdiff.mp hx
    exact of_not_not fun e => ne (mem_sdiff.mpr ⟨hv,e⟩)
  refine (Nat.mul_le_mul_left D ((card_le_card s).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  exact (sum_le_sum (fun i hi => loss i (mem_range.mp hi))).trans_eq
    (by rw [sum_const,smul_eq_mul,card_range]; ring)

theorem retained_mass (hz : Z ⊆ V) (hw : W ⊆ Z) (d : 4*L+4 ≤ D)
    (a : D * (V \ Z).card ≤ 2*L*V.card)
    (b : (100*(L+1)) * (Z \ W).card ≤ L*V.card) :
    49*V.card ≤ 100*W.card ∧ (5*L+5 ≤ D → V.card ≤ 2*W.card) := by
  have e : V.card = (V \ Z).card + (Z \ W).card + W.card := by
    rw [card_sdiff_of_subset hz,card_sdiff_of_subset hw]
    have v := card_le_card hz
    have w := card_le_card hw
    omega
  have id := congrArg (fun n => (L+1)*n) e
  constructor
  · have h := (Nat.mul_le_mul_right _ d).trans a
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos L)
    nlinarith only [h,b,id,Nat.zero_le V.card]
  intro d'
  have h := (Nat.mul_le_mul_right _ d').trans a
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos L)
  nlinarith only [h,b,id,Nat.zero_le V.card,Nat.zero_le (L*V.card)]

theorem prefix_core {r : ℕ → ι → α} {A : ℕ → Finset α} {N : ℕ → ℕ}
    (labels : ∀ i < L, ∀ x ∈ Z, r i x ∈ A i)
    (cnt : ∀ i < L, (A i).card ≤ N i) (n : ℕ) :
    ∃ W ⊆ Z, 100*(L+1)*(Z \ W).card ≤ L*n ∧
      ∀ i < L, ∀ x ∈ W, n ≤ 100*(L+1)*paths N i*(cell W (stamp r i) (stamp r i x)).card := by
  apply prune_levels (fun _ _ => stamp_refines Z r) _ (fun _ _ => paths_pos _ _)
  intro i hi
  convert stamp_count labels cnt hi.le using 3

theorem small_child {k p c h m n : ℕ} (hp : 0 < m)
    (floor : n ≤ 100*(L+1)*m*p) (scale : 100*k*(L+1)*m ≤ h) (small : h*c ≤ n) :
    k*c ≤ p := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 100*(L+1)*m from by positivity)
  rw [show 100*(L+1)*m*(k*c) = 100*k*(L+1)*m*c by ring]
  exact (Nat.mul_le_mul_right _ scale).trans (small.trans floor)

#print axioms retained_mass
#print axioms prefix_core
end Erdos657.Geometry.Shells
