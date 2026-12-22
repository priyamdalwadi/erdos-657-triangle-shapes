import VFlowList

/-!
# Controlling exceptional quotients in a framed configuration

The threshold for the denominator is uniform in the choice of the edge.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

open Core Rigidity Sampling

variable {G P : Finset Point}

def edgeLength (o e : G) (p : G × G) :=
  distSq (split (array o e) p.1) (split (array o e) p.2)

def relative (o e : G) (u : (G × G) × (G × G)) :=
  edgeLength o e u.1 / edgeLength o e u.2

def realLength (p : G × G) := d p.1 p.2

theorem realLength_pos {p : G × G} (hp : p ∈ G.attach.offDiag) : 0 < realLength p := by
  have ne : p.1.val ≠ p.2.val := fun eq => (mem_offDiag.mp hp).2.2 (Subtype.ext eq)
  exact lt_of_le_of_ne (by unfold realLength d Heron.sq; positivity) (d_ne ne).symm

theorem relative_eq {o e : G} (he : e ≠ o) (p q : G × G) :
    (SplitField (array o e)).val (relative o e (p,q)) =
      algebraMap ℝ ℂ ((realLength q)⁻¹ * realLength p) := by
  have ne : d e o ≠ 0 := d_ne (fun eq => he (Subtype.ext eq))
  simp only [relative,edgeLength,map_div₀,split_dist,realLength]
  change algebraMap ℝ ℂ _ / algebraMap ℝ ℂ _ = _
  rw [← map_div₀,← scale he p.1 p.2,← scale he q.1 q.2,mul_comm (_⁻¹),← div_eq_mul_inv,
    mul_div_mul_right _ _ ne]
  rfl

theorem relative_small {o e : G} (he : e ≠ o) {p q : G × G}
    (hp : p ∈ G.attach.offDiag) (hq : q ∈ G.attach.offDiag)
    {m : ℕ} (f : Image (array o e)) (bad : ¬ Moves (f (relative o e (p,q))) m) :
    cheap (realLength q)⁻¹ m p.1 p.2 := by
  obtain ⟨a,nz,deg,val⟩ := (moves_or_poly f (relative o e (p,q)) m).resolve_left bad
  refine ⟨mul_pos (inv_pos.mpr (realLength_pos hq)) (realLength_pos hp),small_of_poly a nz deg ?_⟩
  have eq := congrArg (SplitField (array o e)).val val
  rw [map_zero,← aeval_algHom_apply,relative_eq he,aeval_algebraMap_apply] at eq
  exact (algebraMap ℝ ℂ).injective (eq.trans (map_zero _).symm)

def exceptional (o e : G) (m : ℕ) :=
  (G.attach.offDiag ×ˢ G.attach.offDiag).filter
    (fun u => ¬ ∀ f : Image (array o e), Moves (f (relative o e u)) m)

theorem off_bound (sub : G ⊆ P) : G.attach.offDiag.card ≤ P.card^2 := by
  have a : G.attach.offDiag ⊆ G.attach ×ˢ G.attach := fun _ h =>
    mem_product.mpr ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩
  rw [pow_two]
  apply (card_le_card a).trans
  rw [card_product,card_attach]
  exact Nat.mul_le_mul (card_le_card sub) (card_le_card sub)

theorem exceptional_bound {o e : G} (he : e ≠ o) (sub : G ⊆ P)
    {k m : ℕ} (hn : 0 < P.card)
    (h : ∀ s : ℝ, 0 < s → k * budgetCount P s m < P.card^2) :
    k * (exceptional o e m).card < (P.card^2)^2 := by
  let U := G.attach.offDiag
  let E (q : G × G) := U.filter (fun p => ¬ ∀ f : Image (array o e),
    Moves (f (relative o e (p,q))) m)
  have count : (exceptional o e m).card = ∑ q ∈ U, (E q).card := by
    simp only [exceptional,E,U,card_filter,sum_product]
    exact sum_comm
  have each (q) (hq : q ∈ U) : k * (E q).card ≤ P.card^2-1 := by
    have b : (E q).card ≤ budgetCount P (realLength q)⁻¹ m := by
      have eq : budgetCount P (realLength q)⁻¹ m =
          ((P ×ˢ P).filter fun p => cheap (realLength q)⁻¹ m p.1 p.2).card := by
        simp only [budgetCount,card_filter,sum_product]
      rw [eq]
      refine card_le_card_of_injOn (fun p => (p.1.val,p.2.val)) ?_ ?_
      · intro p hp
        obtain ⟨hp,hg⟩ := mem_filter.mp hp
        obtain ⟨f,hf⟩ := not_forall.mp hg
        exact mem_filter.mpr ⟨mem_product.mpr ⟨sub p.1.property,sub p.2.property⟩,
          relative_small he hp hq f hf⟩
      · exact fun _ _ _ _ eq => Prod.ext (Subtype.ext (Prod.mk.inj eq).1)
          (Subtype.ext (Prod.mk.inj eq).2)
    have a := lt_of_le_of_lt (Nat.mul_le_mul_left k b) (h _ (inv_pos.mpr (realLength_pos hq)))
    omega
  have pos : 0 < P.card^2 := by positivity
  rw [count,mul_sum,pow_two (P.card^2)]
  apply lt_of_le_of_lt (sum_le_sum each)
  rw [sum_const,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (off_bound sub))
    (Nat.mul_lt_mul_of_pos_left (by omega) pos)

#print axioms exceptional_bound
end Erdos657.Velocity.Flux
