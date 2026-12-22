import VFlowGeom
import VFlowFields

/-!
# Bounded costs for the mutual pin length and subsequent edges
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical


theorem eliminate_small {a b c d e f g h t : ℝ} {m : ℕ}
    (ha : SmallValue a m) (hb : SmallValue b m) (hc : SmallValue c m) (hd : SmallValue d m)
    (he : SmallValue e m) (hf : SmallValue f m) (hg : SmallValue g m) (hh : SmallValue h m)
    (nz : eliminate a b c d e f g h ≠ 0) (root : (eliminate a b c d e f g h).eval t = 0) :
    SmallValue t (m^4 * m^4 * 8) := by
  obtain ⟨K,k,ka,kb,kc,kd⟩ := join_four ha hb hc hd
  obtain ⟨L,l,le,lf,lg,lh⟩ := join_four he hf hg hh
  let F := K ⊔ L
  let p : F[X] := eliminate ⟨_,memJoinLeft L ka⟩ ⟨_,memJoinLeft L kb⟩
    ⟨_,memJoinLeft L kc⟩ ⟨_,memJoinLeft L kd⟩ ⟨_,memJoinRight K le⟩
    ⟨_,memJoinRight K lf⟩ ⟨_,memJoinRight K lg⟩ ⟨_,memJoinRight K lh⟩
  have eq : p.map (algebraMap F ℝ) = eliminate a b c d e f g h := map_elim _ _ _ _ _ _ _ _ _
  refine (k.join l).solve p ?_ (elim_degree _ _ _ _ _ _ _ _) ?_
  · intro h
    apply nz
    rw [← eq,h,Polynomial.map_zero]
  rw [← eval_map_algebraMap,eq,root]

section
variable {K : Type} [Field K]

def sideEq (u v t : K) : K[X] := (C (2*t) * X - C u)^2 - C v

theorem side_degree [CharZero K] (u v t : K) (ht : t ≠ 0) : (sideEq u v t).natDegree = 2 := by
  have n : (C (2*t)*X : K[X]).natDegree = 1 := by
    rw [natDegree_C_mul (mul_ne_zero (by norm_num) ht),natDegree_X]
  have e : (C (2*t)*X - C u : K[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,n]; decide),n]
  unfold sideEq
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,natDegree_pow,e]; decide),
    natDegree_pow,e,mul_one]

end

theorem side_small {a b c d t x : ℝ} {m n : ℕ}
    (ha : SmallValue a m) (hb : SmallValue b m) (hc : SmallValue c m) (hd : SmallValue d m)
    (ht : SmallValue t n) (nz : t ≠ 0)
    (root : (2*t*x - (chord a b c d).eval t)^2 = (quart a b c d).eval t) :
    SmallValue x (m^4 * n * 2) := by
  obtain ⟨K,k,ka,kb,kc,kd⟩ := join_four ha hb hc hd
  obtain ⟨L,l,lt⟩ := ht
  let F := K ⊔ L
  let A : F := ⟨_,memJoinLeft L ka⟩
  let B : F := ⟨_,memJoinLeft L kb⟩
  let D : F := ⟨_,memJoinLeft L kc⟩
  let E : F := ⟨_,memJoinLeft L kd⟩
  let T : F := ⟨_,memJoinRight K lt⟩
  let u := 2*(A+D)*T - (T+(A-B))*(T+(D-E))
  let v := Heron.F A B T * Heron.F D E T
  have nt : T ≠ 0 := fun h => nz (congrArg Subtype.val h)
  have deg := side_degree u v T nt
  refine (k.join l).solve (sideEq u v T) ?_ deg.le ?_
  · intro h
    rw [h,natDegree_zero] at deg
    contradiction
  simp only [chord,quart,Polynomial.eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_quad] at root
  rw [sideEq,map_sub,map_pow,map_sub,map_mul,aeval_X,aeval_C,aeval_C,aeval_C,sub_eq_zero]
  change ((algebraMap F ℝ) (2*T)*x - (algebraMap F ℝ) u)^2 = (algebraMap F ℝ) v
  simp only [u,v,Heron.F,map_sub,map_add,map_pow,map_mul,map_ofNat]
  exact root

#print axioms eliminate_small
#print axioms side_small
end Erdos657.Velocity.Flux
