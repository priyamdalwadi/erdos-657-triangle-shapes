import VFlowSecant

/-!
# Equality of sampled squared lengths determines an embedding within a cell
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {Y Z W : ι → Vec} {S : Finset Λ} {A C α : ℝ}

open Core

def TrueSamples (Q : ι → Core.Point) (T : Finset (Core.SplitField Q)) : Prop :=
  ∀ z ∈ T, ∃ i j, distSq (Core.split Q i) (Core.split Q j) = z

def Cell (U : Finset ι) (Q : ι → Core.Point) (X : ι → Vec) (R δ : ℝ)
    (T : Finset (Core.SplitField Q)) : Prop :=
  ∀ (f g : Core.Image Q) (s t a b : Vec), s.1 * s.2 ≠ 0 → a.1 * a.2 ≠ 0 →
    let Y := Core.row Q f s t
    let Z := Core.row Q g a b
    Core.Normalized U R Y → Core.Normalized U R Z →
    Core.gap U X Y < δ → Core.gap U X Z < δ → (∀ z ∈ T, f z = g z) → f = g

private theorem row_unique {Q : ι → Core.Point} {o e : ι}
    (ho : Q o = (0,0)) (he : Q e = (1,0)) (ha : Anchored (Core.split Q) U)
    {f g : Core.Image Q} {s t a b : Vec} (hs : s.1 * s.2 ≠ 0)
    (h : ∃ v : Vec, ∀ i ∈ U, rotate v (Core.row Q g a b) i = Core.row Q f s t i) : f = g := by
  obtain ⟨v,h⟩ := h
  symm
  apply embedding_eq_of_normalized ha (Core.split_zero ho) (Core.split_one he)
    (Core.split_generates _) hs (s := (v.1*a.1,v.2*a.2)) (t := (v.1*b.1,v.2*b.2))
  intro i hi
  simpa only [rotate,Core.row,Function.comp_apply,Rigidity.normalize,mul_add,← mul_assoc]
    using h i hi

theorem cell_samples (C : ℕ) (R α κ : ℝ) (ha : 0 < α) (hk : 0 < κ) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
    ∀ P : Finset Core.Point, Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card →
    let Q := Core.array o e
    Anchored (Core.split Q) U → ∀ (f : Core.Image Q) (s t : Vec),
    let X := Core.row Q f s t
    Core.Normalized U R X → Regular U Q X α κ →
    ∃ T : Finset (Core.SplitField Q), T.card ≤ k ∧ TrueSamples Q T ∧ Cell U Q X R δ T := by
  let c := 2*(C:ℝ)+1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨k,sk⟩ := exists_nat_gt (4*c^2*(32*R^2)^2 / (κ/2)^2)
  have pk : 0 < k := Nat.cast_pos.mp ((by positivity :
    0 ≤ 4*c^2*(32*R^2)^2 / (κ/2)^2).trans_lt sk)
  have sk' := ((div_lt_iff₀ (by positivity : 0 < (κ/2)^2)).mp sk).le
  let η := κ / (64 * c)
  have heta : 0 < η := by unfold η; positivity
  have small : 64*c*η ≤ κ := (mul_div_cancel₀ κ (by positivity : 64*c ≠ 0)).le
  let L := gapFactor R α κ
  have hL : 0 < L := by unfold L gapFactor; positivity
  let δ := min (κ/2) ((η/2)/L)
  refine ⟨k,δ,by unfold δ; positivity,?_⟩
  intro P hp hd G sub big o e he U size Q anch f₀ s₀ t₀ X hx reg
  have pos : 0 < U.card := by
    rw [card_compl,Fintype.card_coe] at size
    omega
  let D := insert 0 (Shapes.distances P)
  let d := fun x y : G => Core.d x y
  have count : (D.card : ℝ) ≤ (2 * (C : ℝ) + 1) * U.card := by
    have hs : P.card ≤ 2 * U.card := by
      rw [card_compl,Fintype.card_coe] at size
      omega
    have h : D.card ≤ (2 * C + 1) * U.card := by
      have h₁ : D.card ≤ (Shapes.distances P).card + 1 := card_insert_le _ _
      have h₂ := Nat.mul_le_mul_left C hs
      rw [show (2 * C + 1) * U.card = C * (2 * U.card) + U.card by ring]
      omega
    exact_mod_cast h
  have pin (x) (_ : x ∈ U) : Set.InjOn (d x) U := by
    intro y _ z _ h
    exact Subtype.ext (Core.pin_inj hp (sub x.2) (sub y.2) (sub z.2) h)
  have lab (x) (_ : x ∈ U) (y) (_ : y ∈ U) : d x y ∈ D := by
    by_cases h : d x y = 0
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h,mem_image.mpr
      ⟨(x.val,y.val),mem_product.mpr ⟨sub x.2,sub y.2⟩,rfl⟩⟩))
  have hu := card_pos.mp pos
  obtain ⟨S,_,bound,test⟩ := local_probe hu hx pin (fun x _ y _ => Core.d_symm x y)
    hc.le count hk lab (regular_coercive hu hk reg) pk sk' heta.le small
  let z := fun i j => distSq (Core.split Q i) (Core.split Q j)
  have factor (r : ℝ) : ∃ w : Core.SplitField Q, ∀ i ∈ U, ∀ j ∈ U, d i j = r → z i j = w := by
    by_cases h : ∃ i ∈ U, ∃ j ∈ U, d i j = r
    · obtain ⟨i,_,j,_,eq⟩ := h
      exact ⟨z i j,fun u _ v _ h => (Core.split_eq he u v i j).mpr (h.trans eq.symm)⟩
    exact ⟨0,fun i hi j hj e => False.elim (h ⟨i,hi,j,hj,e⟩)⟩
  choose w hw using factor
  let T := S.filter fun r => ∃ i ∈ U, ∃ j ∈ U, d i j = r
  refine ⟨T.image w,card_image_le.trans ((card_le_card (filter_subset _ _)).trans bound),?_,?_⟩
  · intro u h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,j,hj,e⟩ := (mem_filter.mp hr).2
    exact ⟨i,j,hw r i hi j hj e⟩
  have near (g : Core.Image Q) (a b : Vec) (hy : Core.Normalized U R (Core.row Q g a b))
      (h : Core.gap U X (Core.row Q g a b) < δ) :
      ∀ i ∈ U, energy (Core.row Q g a b i - X i) ≤ η/2 := by
    have p := (lt_min_iff.mp h).1
    have r := (lt_div_iff₀ hL).mp (lt_min_iff.mp h).2
    intro i hi
    exact (pointwise_gap hp sub he ha hk hx hy reg p.le i hi).trans ((mul_comm _ _).le.trans r.le)
  intro f g s t a b hs hab Y Z hy hz yclose zclose agree
  have ho : Q o = (0,0) := Core.frame_zero _ _
  have he' : Q e = (1,0) := Core.frame_one (fun eq => he (Subtype.ext eq))
  apply row_unique ho he' anch hs (g := g) (t := t) (a := a) (b := b)
  refine sec_unique hu test hy hz (near _ _ _ hy yclose) (near _ _ _ hz zclose) ?_
    (div_ne_zero hs hab) ?_
  · intro i hi j hj u hu v hv eq
    have e : distSq (Core.split Q i) (Core.split Q j) = distSq (Core.split Q u) (Core.split Q v) :=
      (Core.split_eq he i j u v).mpr eq
    simp only [Core.row,Function.comp_apply,distSq_normalize,e,and_self]
  intro i hi j hj h
  have hit : f (z i j) = g (z i j) := agree _ (mem_image.mpr
    ⟨d i j,mem_filter.mpr ⟨h,i,hi,j,hj,rfl⟩,(hw _ i hi j hj rfl).symm⟩)
  simp only [Core.row,Function.comp_apply,distSq_normalize]
  unfold z at hit
  rw [hit,← mul_assoc,div_mul_cancel₀ _ hab]

#print axioms cell_samples
end Erdos657.Velocity.Flux
