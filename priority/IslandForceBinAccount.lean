import IslandForceBinQuant
import IslandForceBinProfit

/-!
# Summation over all independent source and target pairs
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V U : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I L : ℕ}

variable {T : Finset ι} {A : ι → ι} {i : ℕ} {q : ℕ → ι → α}
  {F : ℕ → α → ℝ} {bad : ℕ → α → Prop} {v : ℕ → α → ι → ℝ}
  {B : ℕ → α → ι → ℤ} {D : ℕ → α → γ → ℤ} {g : γ}
  {x y w z : ι}

def budget (V : Finset ι) (q : ℕ → ι → α) (bad : ℕ → α → Prop) (L : ℕ) :=
  ∑ i ∈ range L, ∑ y ∈ V, harm V q bad i y

theorem Cuts.lower (p : Cuts V q F L) :
    (L:ℝ)*U.card*V.card*(1/2048-1/32768) - U.card*budget V q bad L ≤
      ∑ y ∈ V, ∑ x ∈ U, profit U V q F B v bad L x y := by
  unfold profit
  rw [show ∀ h : ℕ → ι → ι → ℝ, (∑ y ∈ V, ∑ x ∈ U, ∑ i ∈ range L, h i x y) =
      ∑ i ∈ range L, ∑ y ∈ V, ∑ x ∈ U, h i x y by
    intro h
    rw [sum_comm (s := range L)]
    exact sum_congr rfl fun _ _ => sum_comm]
  have eq : (L:ℝ)*U.card*V.card*(1/2048-1/32768) - U.card*budget V q bad L =
      ∑ i ∈ range L, ((U.card:ℝ)*V.card*(1/2048-1/32768)-U.card*∑ y ∈ V, harm V q bad i y) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum,budget]
    ring
  rw [eq]
  refine sum_le_sum fun i hi => ?_
  have gain' := p.gain_sum (U := U) (B := B) (v := v) (mem_range.mp hi)
  simp only [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,← mul_sum]
  linarith only [gain']

theorem Family.sum_pairs {k : ι → ι → ℝ}
    (m : Family P G S a)
    (edge : ∀ g ∈ G, ∀ x ∈ S g, x ∈ U ∧ a g x ∈ V)
    (nn : ∀ x ∈ U, ∀ y ∈ V, 0 ≤ k x y) :
    ∑ g ∈ G, ∑ x ∈ S g, k x (a g x) ≤ ∑ y ∈ V, ∑ x ∈ U, k x y := by
  have sub : (G.sigma S).image (arc a) ⊆ U ×ˢ V := by
    intro p hp
    obtain ⟨⟨g,x⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨hg,hx⟩ := mem_sigma.mp h
    exact mem_product.mpr (edge _ hg _ hx)
  have inj : Set.InjOn (arc a) (G.sigma S) := by
    rintro ⟨g,x⟩ hg ⟨h,y⟩ hh eq
    obtain ⟨hg,hx⟩ := mem_sigma.mp hg
    obtain ⟨hh,hy⟩ := mem_sigma.mp hh
    have e : x = y := congrArg Prod.fst eq
    subst y
    have id := m.unique g hg h hh x hx hy (congrArg Prod.snd eq)
    subst h
    rfl
  have t := sum_le_sum_of_subset_of_nonneg (f := fun e : ι × ι => k e.1 e.2)
    sub (fun p hp _ => nn _ (mem_product.mp hp).1 _ (mem_product.mp hp).2)
  rw [sum_image inj,sum_sigma,sum_product,sum_comm (s := U)] at t
  exact t

set_option maxHeartbeats 750000 in
theorem account (p : Cuts V q F L) (hu : U ⊆ P) (hv : V ⊆ P)
    (m : Family P G S a) (hc : G.card ≤ C * P.card)
    (large : 127*(U.card*V.card) ≤ 128*∑ g ∈ G, (S g).card)
    (r : ∀ g ∈ G, Run U V (S g) (a g) q F B D v bad L g) :
    (L:ℝ)*U.card*V.card ≤ 8192*C*P.card^2 + 4096*U.card*budget V q bad L := by
  let k (x y : ι) := (L:ℝ)/64-profit U V q F B v bad L x y
  have e := Family.sum_pairs (k := k) m
    (fun g hg x hx => ⟨((r g hg).hit x hx).2.1,((r g hg).hit x hx).1⟩)
    (fun _ _ _ hy => sub_nonneg.mpr (p.profit_le hy))
  have t := sum_le_sum (s := G) fun g hg => (r g hg).total p hu hv (m.inj _ hg)
  have low := p.lower (U := U) (bad := bad) (B := B) (v := v)
  have sz : 127*((U.card:ℝ)*V.card) ≤ 128*∑ g ∈ G, ((S g).card:ℝ) := by exact_mod_cast large
  have cap : (G.card:ℝ) ≤ (C:ℝ)*P.card := by exact_mod_cast hc
  simp only [k,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul] at e t
  linarith only [e,t,low,mul_le_mul_of_nonneg_left sz (Nat.cast_nonneg (α := ℝ) L),
    mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α := ℝ) P.card),
    show 0 ≤ (L:ℝ)*U.card*V.card by positivity]

#print axioms account
end Erdos657.Geometry.IslandForce.Bin
