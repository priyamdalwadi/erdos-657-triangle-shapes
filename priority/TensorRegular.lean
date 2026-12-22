import RichFailure

/-!
# Exceptional matches and the energy of the intensity columns

The centered Gram matrix measures the failure of the match size
to factor. The diagonal allowance pays for a positive deviation.
For each prescribed pair of matched sites the choice of one more site
then determines the fourth site by properness.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {ι J : Type} {U : Finset ι} {I : Finset J} {u v : J → ι → ℂ}
  {d : ℝ} {K : Subfield ℝ} {P : Finset (Plane K)}

def irregular (U : Finset ι) (I : Finset J) (u v : J → ι → ℂ) (d : ℝ) :=
  (U ×ˢ U).filter fun p => ¬ RegularMatch I u v (adjusted I u v d) p.1 p.2

theorem intensity_identity (I : Finset J) (u v : J → ι → ℂ) (x z : ι) :
    I.card * matchSize I u v x z - weight I u v x * weight I u v z =
      I.card * (gram I (noise I (fun i y => (intensity u v i y : ℂ))) x z).re := by
  let A := fun i y => (intensity u v i y : ℂ)
  have e (i : J) :
      noise I A i x * conj (noise I A i z) =
      A i x * conj (A i z) - center I A x * conj (A i z) -
        noise I A i x * conj (center I A z) := by
    rw [show noise I A i z = A i z - center I A z from rfl,map_sub,mul_sub]
    rw [show noise I A i x = A i x - center I A x from rfl,sub_mul]
  have h : (I.card : ℂ) * gram I (noise I A) x z =
      ((I.card * matchSize I u v x z - weight I u v x * weight I u v z : ℝ) : ℂ) := by
    simp only [gram,e,sum_sub_distrib,← mul_sum,← sum_mul,noise_sum,zero_mul,sub_zero]
    rw [mul_sub,← mul_assoc,sum_center]
    simp only [A,Complex.conj_ofReal,matchSize,weight,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_sum]
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    Complex.ofReal_re,A] using (congrArg Complex.re h).symm

theorem irregular_entry (hd : 0 < d) {x z : ι}
    (bad : ¬ RegularMatch I u v (adjusted I u v d) x z) :
    d^2 * I.card ≤ ‖gram I (noise I (fun i y => (intensity u v i y : ℂ))) x z‖ := by
  have m : 0 < (I.card : ℝ) := by
    by_contra! h
    have h₀ := le_antisymm h (Nat.cast_nonneg _)
    apply bad
    unfold RegularMatch adjusted
    rw [h₀,zero_mul,mul_zero,add_zero,add_zero]
    unfold weight intensity
    positivity
  have hx : 0 ≤ weight I u v x := by unfold weight intensity; positivity
  have hz : 0 ≤ weight I u v z := by unfold weight intensity; positivity
  refine le_trans ?_ (Complex.re_le_norm _)
  apply le_of_mul_le_mul_left _ m
  rw [← intensity_identity]
  unfold RegularMatch adjusted at bad
  linarith only [bad,mul_nonneg hx (mul_nonneg hd.le m.le),mul_nonneg hz (mul_nonneg hd.le m.le)]

theorem irregular_count (U : Finset ι) (I : Finset J) (u v : J → ι → ℂ) (hd : 0 < d) :
    d^2 * I.card * (irregular U I u v d).card ≤
      mass U I (noise I (fun i x => (intensity u v i x : ℂ))) := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const,mass,← sum_product']
  refine (sum_le_sum fun p h => irregular_entry hd (mem_filter.mp h).2).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)

theorem cycles_right (hp : Proper P) (a : ι → Plane K) (Z : Finset (ι × ι)) :
    ((cycles P P).filter fun p => rightPair p ∈ Z.image (Prod.map a a)).card ≤
      Z.card * P.card := by
  refine le_trans ?_ (Nat.mul_le_mul_right P.card
    (show (Z.image (Prod.map a a)).card ≤ Z.card from card_image_le))
  rw [← card_product]
  apply card_le_card_of_injOn fun p => (rightPair p,p.1.1)
  · intro p hp'
    obtain ⟨h,hz⟩ := mem_filter.mp hp'
    exact mem_product.mpr ⟨hz,(mem_product.mp (mem_product.mp (mem_filter.mp h).1).1).1⟩
  intro p h q k e
  have h₁ : p.1 = q.1 := Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst (congrArg Prod.fst e))
  have h₂ : p.2.1 = q.2.1 := congrArg Prod.snd (congrArg Prod.fst e)
  obtain ⟨hp',hl⟩ := mem_filter.mp (mem_filter.mp h).1
  obtain ⟨hq',hl'⟩ := mem_filter.mp (mem_filter.mp k).1
  obtain ⟨hw,hz⟩ := mem_product.mp (mem_product.mp hp').2
  have hz' := (mem_product.mp (mem_product.mp hq').2).2
  refine Prod.ext h₁ (Prod.ext h₂ (proper_label hp _ hw hz hz' ?_))
  rw [h₁] at hl
  have hlen : lengthLabel p.2.1 p.2.2 = lengthLabel q.2.1 q.2.2 := hl.symm.trans hl'
  rwa [← h₂] at hlen

theorem cycles_left (hp : Proper P) (a : ι → Plane K) (Z : Finset (ι × ι)) :
    ((cycles P P).filter fun p => leftPair p ∈ Z.image (Prod.map a a)).card ≤
      Z.card * P.card := by
  have sym (e : PairSite K) : len e.swap = len e := by
    simp only [len,Prod.fst_swap,Prod.snd_swap,Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring
  have rev (e : PairSite K) (h : e ∈ P ×ˢ P) : e.swap ∈ P ×ˢ P :=
    mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩
  refine le_trans ?_ (cycles_right hp a Z)
  apply card_le_card_of_injOn fun p => (p.1.swap,p.2.swap)
  · intro p h
    obtain ⟨h,hz⟩ := mem_filter.mp h
    obtain ⟨h,hl⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨rev _ h₁,rev _ h₂⟩,
      (sym p.1).trans (hl.trans (sym p.2).symm)⟩,hz⟩
  intro p _ q _ e
  exact congrArg (fun r : Quad K => (r.1.swap,r.2.swap)) e

theorem cycles_either (hp : Proper P) (a : ι → Plane K) (Z : Finset (ι × ι)) :
    ((cycles P P).filter fun p => leftPair p ∈ Z.image (Prod.map a a) ∨
      rightPair p ∈ Z.image (Prod.map a a)).card ≤ 2 * Z.card * P.card := by
  rw [filter_or,two_mul,add_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (cycles_left hp a Z) (cycles_right hp a Z))

#print axioms intensity_identity
#print axioms irregular_count
#print axioms cycles_left
#print axioms cycles_right
#print axioms cycles_either

end Erdos657.Geometry
