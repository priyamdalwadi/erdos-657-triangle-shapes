import IslandForceBinRound

/-!
# Keep all but one part in 128 of the edges

Each level excludes at most one offset per edge. Offsets are chosen
globally, so the surviving memberships admit a single prediction rule.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I : ℕ} {ε : ℝ}

namespace Bin
variable {L : ℕ}

def offsets (L : ℕ) := 128*(L+1)

theorem offsets_pos (L : ℕ) : 0 < offsets L := by unfold offsets; positivity

theorem many_saved (L : ℕ) (r v : ℕ → ℝ) (d : ℝ)
    (hr : ∀ i ≤ L, 0 < r i) (h : ∀ i ≤ L, |v i-d| ≤ r i) :
    127*(L+1) ≤ ((range (offsets L)).filter fun j =>
      ∀ i ≤ L, bucket (offsets L) j (r i) (v i) = bucket (offsets L) j (r i) d).card := by
  let T := range (offsets L)
  let bad (i : ℕ) := T.filter fun j =>
    bucket (offsets L) j (r i) (v i) ≠ bucket (offsets L) j (r i) d
  let good (j : ℕ) := ∀ i ≤ L,
      bucket (offsets L) j (r i) (v i) = bucket (offsets L) j (r i) d
  have sub : T.filter (fun j => ¬ good j) ⊆ (range (L+1)).biUnion bad := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    apply mem_biUnion.mpr
    unfold good at hn
    push Not at hn
    obtain ⟨i,hi,ne⟩ := hn
    exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),mem_filter.mpr ⟨hj,ne⟩⟩
  have loss : (T.filter (fun j => ¬ good j)).card ≤ L+1 := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _i ∈ range (L+1), 1 := by
        refine sum_le_sum ?_
        intro i hi
        have le := Nat.le_of_lt_succ (mem_range.mp hi)
        exact one_bad (offsets_pos L) (hr i le) (h i le)
      _ = _ := by simp
  have eq := card_filter_add_card_filter_not (s := T) good
  have nt : T.card = 128*(L+1) := card_range _
  change 127*(L+1) ≤ (T.filter good).card
  omega

theorem save_offset (G : Finset γ) (S : γ → Finset ι)
    (good : ℕ → γ → ι → Prop)
    (many : ∀ g ∈ G, ∀ x ∈ S g, 127*(L+1) ≤
      ((range (offsets L)).filter fun j => good j g x).card) :
    ∃ j, 127*(∑ g ∈ G, (S g).card) ≤ 128 * ∑ g ∈ G, ((S g).filter (good j g)).card := by
  let T := range (offsets L)
  let value (j : ℕ) := ∑ g ∈ G, ((S g).filter (good j g)).card
  obtain ⟨j,_,max⟩ := exists_max_image T value (nonempty_range_iff.mpr (offsets_pos L).ne')
  refine ⟨j,Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos L)⟩
  calc
    _ = ∑ g ∈ G, ∑ _x ∈ S g, 127*(L+1) := by
      rw [← mul_assoc,mul_sum]
      refine sum_congr rfl fun g _ => ?_
      rw [sum_const,smul_eq_mul,Nat.succ_eq_add_one]
      ring
    _ ≤ ∑ g ∈ G, ∑ x ∈ S g, (T.filter fun k => good k g x).card :=
        sum_le_sum fun g hg => sum_le_sum fun x hx => many g hg x hx
    _ = ∑ k ∈ T, value k := by
      unfold value
      simp only [card_filter]
      rw [sum_comm (s := T)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _k ∈ T, value j := sum_le_sum max
    _ = (L+1)*(128*value j) := by
      simp only [sum_const,smul_eq_mul,T,card_range,offsets]
      ring

#print axioms many_saved
#print axioms save_offset
end Bin
end Erdos657.Geometry.IslandForce
