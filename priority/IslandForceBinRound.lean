import IslandForceRankFamily

/-!
# A common offset for all pinned measurements

Two real values separated by at most one fine step fall into different
coarse bins for at most one offset. Summing losses over the levels
gives one choice retaining at least half of the initial edges.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I : ℕ} {ε : ℝ}

namespace Bin
variable {M L j k : ℕ} {r x y : ℝ}

def bucket (M j : ℕ) (r x : ℝ) : ℤ := ⌊(x/r + j) / M⌋

theorem one_cross (hm : 0 < M) (hr : 0 < r) (xy : x ≤ y) (close : y ≤ x+r)
    (hjk : j < k) (hk : k < M)
    (bad : bucket M j r x ≠ bucket M j r y) :
    bucket M k r x = bucket M k r y := by
  have m : (0:ℝ) < M := by positivity
  have a : x/r ≤ y/r := div_le_div_of_nonneg_right xy hr.le
  have b : y/r ≤ x/r+1 := by
    rw [div_le_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne',one_mul]
    exact close
  have u : (j:ℝ)+1 ≤ k := by exact_mod_cast hjk
  have v : (k:ℝ)+1 ≤ M := by exact_mod_cast hk
  have mono (i : ℕ) : bucket M i r x ≤ bucket M i r y :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith only [a]) m.le)
  have left : bucket M j r y ≤ bucket M k r x :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith only [u,b]) m.le)
  have right : bucket M k r y ≤ bucket M j r x + 1 := by
    unfold bucket
    rw [← Int.floor_add_one]
    apply Int.floor_mono
    rw [div_le_iff₀ m,add_mul,div_mul_cancel₀ _ m.ne',one_mul]
    linarith only [v,b,Nat.cast_nonneg (α := ℝ) j]
  have e := mono j
  have f := mono k
  omega

theorem one_bad (hm : 0 < M) (hr : 0 < r) (close : |x-y| ≤ r) :
    ((range M).filter fun j => bucket M j r x ≠ bucket M j r y).card ≤ 1 := by
  have aux (j k : ℕ) (hj : bucket M j r x ≠ bucket M j r y) (lt : j < k) (hk : k < M) :
      bucket M k r x = bucket M k r y := by
    obtain ⟨a,b⟩ := abs_le.mp close
    rcases le_total x y with h|h
    · exact one_cross hm hr h (by linarith) lt hk hj
    exact (one_cross hm hr h (by linarith) lt hk (Ne.symm hj)).symm
  refine card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨hi,a⟩ := mem_filter.mp hi
  obtain ⟨hj,b⟩ := mem_filter.mp hj
  rcases lt_trichotomy i j with l|l|l
  · exact (b (aux i j a l (mem_range.mp hj))).elim
  · exact l
  · exact (a (aux j i b l (mem_range.mp hi))).elim

theorem bucket_width (hm : 0 < M) (hr : 0 < r)
    (h : bucket M j r x = bucket M j r y) :
    |x-y| ≤ M*r := by
  have m : (0:ℝ) < M := by positivity
  have lower (x y : ℝ) (eq : bucket M j r x = bucket M j r y) : x-y ≤ M*r := by
    have a := Int.lt_floor_add_one ((x/r+j)/M)
    unfold bucket at eq
    rw [eq] at a
    have b := Int.floor_le ((y/r+j)/M)
    have c : (x/r+j)/M - (y/r+j)/M ≤ 1 := by linarith only [a,b]
    rwa [← sub_div,add_sub_add_right_eq_sub,← sub_div,div_le_iff₀ m,one_mul,
      div_le_iff₀ hr] at c
  exact abs_sub_le_iff.mpr ⟨lower _ _ h,lower _ _ h.symm⟩

#print axioms one_bad
#print axioms bucket_width
end Bin
end Erdos657.Geometry.IslandForce
