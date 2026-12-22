import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
# Progression-free sets cannot have bounded difference ratio

Use a tripartite graph on the three parts `A`, `A - A`, `A + A`.
The explicit triangles `(x, x - a, x + a)` are edge-disjoint, and each
accidental triangle would give a three-term progression in `A`.
Ruzsa's inequality and triangle removal give a uniform size bound.
-/

namespace Erdos657.SmallDifference

open Finset SimpleGraph TripartiteFromTriangles
open scoped Pointwise
noncomputable section

variable {K : Type*} [Field K] [DecidableEq K] (A : Finset K)

def Free : Prop := ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = y

private def triple (p : A × A) : A × ↥(A - A) × ↥(A + A) :=
  (p.1, ⟨(p.1 : K) - p.2, sub_mem_sub p.1.2 p.2.2⟩,
    ⟨(p.1 : K) + p.2, add_mem_add p.1.2 p.2.2⟩)

private def triangles := univ.image (triple A)

private theorem card_tri : (triangles A).card = A.card ^ 2 := by
  unfold triangles
  rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_coe, sq]
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have he : x = y := congrArg Prod.fst h
  subst y
  have hh : x.val - a.val = x.val - b.val := congrArg (fun t => t.2.1.val) h
  exact Prod.ext rfl (Subtype.ext (sub_right_inj.mp hh))

private theorem witness {x : A} {u : ↥(A - A)} {v : ↥(A + A)}
    (h : (x, u, v) ∈ triangles A) :
    ∃ a ∈ A, u.val = x.val - a ∧ v.val = x.val + a := by
  obtain ⟨⟨y,a⟩, _, h⟩ := mem_image.mp h
  have he : y = x := congrArg Prod.fst h
  subst y
  exact ⟨a.val, a.2, congrArg (fun t => t.2.1.val) h.symm, congrArg (fun t => t.2.2.val) h.symm⟩

private theorem centered {x : A} {u : ↥(A - A)} {v : ↥(A + A)}
    (h : (x, u, v) ∈ triangles A) : u.val + v.val = 2 * x.val := by
  obtain ⟨a, _, ha, hb⟩ := witness A h
  rw [ha, hb]
  ring

private instance disjoint [CharZero K] : ExplicitDisjoint (triangles A) where
  inj₀ _ _ _ _ h h' := Subtype.ext (mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
    ((centered A h).symm.trans (centered A h')))
  inj₁ _ _ _ _ h h' := Subtype.ext (add_right_cancel ((centered A h).trans (centered A h').symm))
  inj₂ _ _ _ _ h h' := Subtype.ext (add_left_cancel ((centered A h).trans (centered A h').symm))

private theorem no_accidental (hA : Free A) : NoAccidental (triangles A) where
  eq_or_eq_or_eq x y u u' v v' h₁ h₂ h₃ := by
    obtain ⟨a, ha, hu, hv⟩ := witness A h₁
    obtain ⟨b, hb, _, hv'⟩ := witness A h₂
    obtain ⟨c, hc, hu', _⟩ := witness A h₃
    have hsum : b + c = a + a := by
      calc
        _ = (x.val + b) - (x.val - c) := by ring
        _ = (y.val + a) - (y.val - a) := by rw [← hv', ← hu', hv, hu]
        _ = _ := by ring
    have hba := hA b hb a ha c hc hsum
    rw [hba] at hv'
    exact .inl (Subtype.ext (add_right_cancel (hv'.symm.trans hv)))

private theorem sumset_bound {C : ℕ} (hne : 0 < A.card) (h : (A - A).card ≤ C * A.card) :
    (A + A).card ≤ C ^ 2 * A.card := by
  apply Nat.le_of_mul_le_mul_right _ hne
  calc
    _ ≤ (A - A).card * (A - A).card := ruzsa_triangle_inequality_add_sub_sub A A A
    _ ≤ C * A.card * (C * A.card) := Nat.mul_le_mul h h
    _ = _ := by ring

/-- Uniform qualitative growth for differences of progression-free sets.
The ambient field need not be finite or algebraic. -/
theorem large_difference [CharZero K] (C : ℕ) :
    ∃ N : ℕ, ∀ B : Finset K, N ≤ B.card → Free B → C * B.card < (B - B).card := by
  let M : ℕ := 1 + C + C ^ 2
  have hM : 0 < M := by unfold M; omega
  let ε : ℝ := 1 / (M : ℝ) ^ 2
  have hε : 0 < ε := by unfold ε; positivity
  have ht := triangleRemovalBound_pos hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / triangleRemovalBound ε)
  refine ⟨N + 1, ?_⟩
  intro B hn hfree
  by_contra! hsmall
  have hn' : 0 < B.card := by omega
  have hsum := sumset_bound B hn' hsmall
  let m := B.card + (B - B).card + (B + B).card
  have hm : m ≤ M * B.card := by
    unfold M m
    rw [add_mul, add_mul, one_mul]
    omega
  have far : (graph (triangles B)).FarFromTriangleFree ε := by
    apply farFromTriangleFree
    simp only [Fintype.card_coe, card_tri, Nat.cast_pow]
    change ε * (m : ℝ) ^ 2 ≤ (B.card : ℝ) ^ 2
    have hreal : (m : ℝ) ≤ (M : ℝ) * B.card := by exact_mod_cast hm
    calc
      _ ≤ ε * ((M : ℝ) * B.card) ^ 2 := by gcongr
      _ = _ := by unfold ε; field_simp
  have : NoAccidental (triangles B) := no_accidental B hfree
  have htri := far.le_card_cliqueFinset
  rw [card_triangles, card_tri] at htri
  let V := Fintype.card (↥B ⊕ ↥(B - B) ⊕ ↥(B + B))
  have hv : B.card ≤ V := by simp [V]
  have hbig : 1 < triangleRemovalBound ε * B.card := by
    rw [mul_comm, ← div_lt_iff₀ ht]
    exact hN.trans_le (Nat.cast_le.mpr (by omega))
  have hbad : (B.card : ℝ) ^ 2 < (B.card : ℝ) ^ 2 := by
    calc
      _ < (triangleRemovalBound ε * B.card) * (B.card : ℝ) ^ 2 := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hbig (by positivity :
          (0 : ℝ) < (B.card : ℝ) ^ 2)
      _ = triangleRemovalBound ε * (B.card : ℝ) ^ 3 := by ring
      _ ≤ triangleRemovalBound ε * (V : ℝ) ^ 3 := by gcongr
      _ ≤ _ := by simpa only [Nat.cast_pow] using htri
  exact hbad.false

/-- The fibers of the squaring map have size at most two. -/
theorem card_le_twice (S : Finset K) (h : ∀ x ∈ A, x ^ 2 ∈ S) :
    A.card ≤ 2 * S.card := by
  have hmap : Set.MapsTo (fun x : K => x ^ 2) (A : Set K) S := fun x hx => h x hx
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _r ∈ S, 2 := by
      refine sum_le_sum fun r _ => ?_
      let T := A.filter fun x => x ^ 2 = r
      change T.card ≤ 2
      obtain ht | ht := T.eq_empty_or_nonempty
      · simp [ht]
      obtain ⟨x, hx⟩ := ht
      have hsub : T ⊆ {x, -x} := by
        intro y hy
        have hyx : y ^ 2 = x ^ 2 := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
        simpa only [mem_insert, mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp hyx
      exact (card_le_card hsub).trans (card_le_two)
    _ = _ := by simp [Nat.mul_comm]

end
end Erdos657.SmallDifference
