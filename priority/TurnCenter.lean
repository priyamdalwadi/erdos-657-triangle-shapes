import Erdos657.Packing

/-!
# First moment of the centered motion error

On a motion domain the uncentered equation for differences leaves a
single translation term. The centered equation is therefore a linear
combination of a constant and the two means. Applying the six motion
tests bounds the squared error. Two Cauchy inequalities with the domain
sizes as weights give the total absolute error over all comparisons.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing
open scoped Classical

variable {ι γ J Λ : Type} {U : Finset ι} {G : Finset γ} {I : Finset J}
  {S : γ → Finset ι} {a : γ → ι → ι} {d : ι → ι → Λ}
  {Y : J → ι → ℂ} {p q : J → γ → ℂ} {R K ε ρ : ℝ}

def defect (I : Finset J) (Y : J → ι → ℂ) (p q : J → γ → ℂ)
    (a : γ → ι → ι) (i : J) (g : γ) (x : ι) :=
  ‖q i g * noise I Y i (a g x) - p i g * noise I Y i x‖

theorem defect_sq (s : Motions U d G S a) (pin : ∀ x ∈ U, Set.InjOn (d x) U)
    (hK : 1 ≤ K) (hs : ∀ g ∈ G, K + 1 ≤ ((S g).card : ℝ)) (hR : 1 ≤ R)
    (hy : ∀ i ∈ I, ∀ x ∈ U, ‖Y i x‖ ≤ R)
    (hmass : mass U I (noise I Y) ≤ ε * I.card * (U.card : ℝ)^2)
    (hp : ∀ i ∈ I, ∀ g ∈ G, ‖p i g‖ ≤ 1) (hq : ∀ i ∈ I, ∀ g ∈ G, ‖q i g‖ ≤ 1)
    (h : ∀ i ∈ I, ∀ g ∈ G, ∀ x ∈ S g, ∀ y ∈ S g,
      q i g * (Y i (a g x) - Y i (a g y)) = p i g * (Y i x - Y i y))
    (hr : 0 ≤ ρ) (hr' : 2*R^2*((2*R)^2/K+ε) ≤ ρ^2) :
    (∑ g ∈ G, ∑ i ∈ I, ((S g).card : ℝ) * ∑ x ∈ S g, defect I Y p q a i g x ^ 2) ≤
      6 * (2*R)^2 * ρ * I.card * (U.card : ℝ)^3 := by
  have hR' : 0 ≤ R := zero_le_one.trans hR
  have hr₂ : 1 ≤ 2*R := by linarith only [hR]
  have translation : ∀ i ∈ I, ∀ g ∈ G, ∃ c : ℂ, ‖c‖ ≤ 2*R ∧
      ∀ x ∈ S g, q i g * Y i (a g x) - p i g * Y i x = c := by
    intro i hi g hg
    have hn : (0 : ℝ) < (S g).card := by linarith only [hs g hg,hK]
    obtain ⟨y,hy'⟩ := card_pos.mp (Nat.cast_pos.mp hn)
    refine ⟨q i g * Y i (a g y) - p i g * Y i y,?_,?_⟩
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul,two_mul]
      exact add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) (hq i hi g hg)).trans
          (hy i hi _ (s.target g hg y hy')))
        ((mul_le_of_le_one_left (norm_nonneg _) (hp i hi g hg)).trans
          (hy i hi _ (s.source g hg hy')))
    intro x hx
    linear_combination h i hi g hg x hx y hy'
  choose! c hc eq using translation
  obtain ⟨T,b,t,pair⟩ := s.exists_paired pin
  have hu : ∀ i ∈ I, ∀ x ∈ U, ‖noise I Y i x‖ ≤ 2*R :=
    fun i hi x hx => noise_norm hR' (fun j hj => hy j hj x hx) i hi
  have hm : ∀ x ∈ U, ‖center I Y x‖ ≤ R :=
    fun x hx => center_norm hR' (fun j hj => hy j hj x hx)
  refine s.centering t pair pin hK hs hu hmass hR hm hr hr'
    (e := fun i g x => q i g * noise I Y i (a g x) - p i g * noise I Y i x)
    (c := c) (r := p) (f := fun i g => -q i g) (p := fun i g => -p i g) (q := q)
    (H := 2*R) ?_ ?_ ?_
  · intro i hi g hg
    have h₁ := (hp i hi g hg).trans hr₂
    have h₂ := (hq i hi g hg).trans hr₂
    exact ⟨hc i hi g hg,h₁,(norm_neg _).trans_le h₂,(norm_neg _).trans_le h₁,h₂⟩
  · intro i hi g hg x hx
    unfold noise
    rw [← eq i hi g hg x hx]
    ring
  intro i hi g hg x hx
  ring

theorem defect_total (s : Motions U d G S a) (pin : ∀ x ∈ U, Set.InjOn (d x) U)
    (hK : 1 ≤ K) (hs : ∀ g ∈ G, K + 1 ≤ ((S g).card : ℝ)) (hR : 1 ≤ R)
    (hy : ∀ i ∈ I, ∀ x ∈ U, ‖Y i x‖ ≤ R)
    (hmass : mass U I (noise I Y) ≤ ε * I.card * (U.card : ℝ)^2)
    (hp : ∀ i ∈ I, ∀ g ∈ G, ‖p i g‖ ≤ 1) (hq : ∀ i ∈ I, ∀ g ∈ G, ‖q i g‖ ≤ 1)
    (h : ∀ i ∈ I, ∀ g ∈ G, ∀ x ∈ S g, ∀ y ∈ S g,
      q i g * (Y i (a g x) - Y i (a g y)) = p i g * (Y i x - Y i y))
    (hr : 0 ≤ ρ) (hr' : 2*R^2*((2*R)^2/K+ε) ≤ ρ^2) :
    (∑ g ∈ G, ((S g).card : ℝ) * ∑ x ∈ S g, ∑ i ∈ I, defect I Y p q a i g x) ≤
      Real.sqrt (48*R^2*ρ) * I.card * (U.card : ℝ)^3 := by
  have ht := defect_sq s pin hK hs hR hy hmass hp hq h hr hr'
  let f := fun g i => ∑ x ∈ S g, defect I Y p q a i g x
  have hf : (∑ g ∈ G, ∑ i ∈ I, f g i ^ 2) ≤ 6 * (2*R)^2 * ρ * I.card * (U.card : ℝ)^3 := by
    refine le_trans (sum_le_sum fun g _ => sum_le_sum fun i _ => ?_) ht
    have cs := sum_mul_sq_le_sq_mul_sq (S g) (fun _ => (1:ℝ)) (defect I Y p q a i g)
    simpa only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one,f] using cs
  have hc : ∑ g ∈ G, ((S g).card : ℝ)^2 ≤ 2 * (U.card : ℝ)^3 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.count pin) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum fun g hg => ?_
    have hl : 2 ≤ ((S g).card : ℝ) := by linarith only [hs g hg,hK]
    nlinarith
  have hi : ∑ g ∈ G, ∑ _i ∈ I, ((S g).card : ℝ)^2 ≤
      I.card * (2 * (U.card : ℝ)^3) := by
    simp only [sum_const,nsmul_eq_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  have heq : (∑ g ∈ G, ((S g).card : ℝ) * ∑ x ∈ S g, ∑ i ∈ I, defect I Y p q a i g x) =
      ∑ g ∈ G, ∑ i ∈ I, ((S g).card : ℝ) * f g i := by
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm,mul_sum]
  have cs := sum_mul_sq_le_sq_mul_sq (G ×ˢ I) (fun p => ((S p.1).card : ℝ))
    (fun p => f p.1 p.2)
  simp only [sum_product] at cs
  rw [heq]
  apply le_of_sq_le_sq _ (by positivity)
  refine (cs.trans (mul_le_mul hi hf (by positivity) (by positivity))).trans_eq ?_
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 48*R^2*ρ)]
  ring

#print axioms defect_sq
#print axioms defect_total

end Erdos657.Geometry
