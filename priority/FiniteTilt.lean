import Erdos657.Packing
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A finite exponential test for pair correlations

The sample space is a finset. The two scores include the small parameter
of the test. The parameter L is the sample length times its square.
An exponential tilt on both scores gives a lower bound for the joint
upper tail at correlation at least 0.45. At correlation at most 0.01
a direct first moment bound gives a strictly faster decay.
-/
noncomputable section
namespace Erdos657.Packing.Tilt
open Finset Real
open scoped Classical

variable {Ω : Type*} {S : Finset Ω} {X Y : Ω → ℝ} {c L a : ℝ}

def rate (c r s : ℝ) := (r^2+s^2)/2+c*r*s

def MGF (S : Finset Ω) (X Y : Ω → ℝ) (c L : ℝ) : Prop :=
  ∀ r s : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 →
    S.card * exp ((rate c r s - 0.000001)*L) ≤
      ∑ i ∈ S, exp (r*X i+s*Y i) ∧
    (∑ i ∈ S, exp (r*X i+s*Y i)) ≤
      S.card * exp ((rate c r s + 0.000001)*L)

def joint (S : Finset Ω) (X Y : Ω → ℝ) (L : ℝ) :=
  S.filter fun i => 0.99*L ≤ X i ∧ 0.99*L ≤ Y i

private theorem flip (h : MGF S X Y c L) : MGF S Y X c L := by
  intro r s hr hr' hs hs'
  have he : rate c s r = rate c r s := by unfold rate; ring
  simpa only [he,add_comm (s*_)] using h s r hs hs' hr hr'

theorem joint_upper (h : MGF S X Y c L) (hc : c ≤ 0.01) (hl : 0 ≤ L) :
    ((joint S X Y L).card : ℝ) ≤ S.card * exp (-0.969*L) := by
  have hu := (h 1 1 zero_le_one le_rfl zero_le_one le_rfl).2
  have h' : ((joint S X Y L).card : ℝ) * exp (1.98*L) ≤
      ∑ i ∈ S, exp (1*X i+1*Y i) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => (exp_pos _).le)
    obtain ⟨hx,hy⟩ := (mem_filter.mp hi).2
    apply exp_le_exp.mpr
    linarith only [hx,hy]
  apply le_of_mul_le_mul_right _ (exp_pos (1.98*L))
  rw [mul_assoc,← exp_add]
  refine (h'.trans hu).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  unfold rate
  linarith only [mul_le_mul_of_nonneg_right hc hl,hl]

private def edge (a L x y : ℝ) :=
  exp (0.0099*L) * exp ((a-0.01)*x+a*y) +
    exp (-0.0101*L) * exp ((a+0.01)*x+a*y)

private theorem edge_pos (a L x y : ℝ) : 0 ≤ edge a L x y := by
  unfold edge
  positivity

private theorem edge_le {x y : ℝ} (h : x < 0.99*L ∨ 1.01*L < x) :
    exp (a*x+a*y) ≤ edge a L x y := by
  unfold edge
  rw [← exp_add,← exp_add]
  rcases h with hx|hx
  · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith only [hx])) (exp_pos _).le
  · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by linarith only [hx]))

private theorem split_weight (ha : 0 ≤ a) :
    (∑ i ∈ S, exp (a*X i+a*Y i)) ≤
      (joint S X Y L).card * exp (2.02*a*L) +
      (∑ i ∈ S, edge a L (X i) (Y i)) + ∑ i ∈ S, edge a L (Y i) (X i) := by
  rw [← nsmul_eq_mul,← sum_const,joint,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi : 0 ≤ (if 0.99*L ≤ X i ∧ 0.99*L ≤ Y i then exp (2.02*a*L) else 0) := by
    split <;> positivity
  by_cases hx : X i < 0.99*L ∨ 1.01*L < X i
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hi (edge_le hx)) (edge_pos _ _ _ _)
  by_cases hy : Y i < 0.99*L ∨ 1.01*L < Y i
  · rw [add_comm (a*X i)]
    exact le_add_of_nonneg_of_le (add_nonneg hi (edge_pos _ _ _ _)) (edge_le hy)
  push Not at hx hy
  simp only [hx.1,hy.1,and_self,↓reduceIte]
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (exp_le_exp.mpr ?_)
    (edge_pos _ _ _ _)) (edge_pos _ _ _ _)
  linarith only [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 ha]

private theorem edge_bound (h : MGF S X Y c L) (ha : 0.5 ≤ a) (ha' : a ≤ 0.69)
    (e : a*(1+c) = 1) :
    (∑ i ∈ S, edge a L (X i) (Y i)) ≤ 2 * (S.card * exp ((a-0.000049)*L)) := by
  have ea : rate c (a-0.01) a + 0.000001 + 0.0099 = a - 0.000049 := by
    unfold rate
    linear_combination (a-0.01)*e
  have eb : rate c (a+0.01) a + 0.000001 - 0.0101 = a - 0.000049 := by
    unfold rate
    linear_combination (a+0.01)*e
  have u := (h (a-0.01) a (by linarith) (by linarith) (by linarith) (by linarith)).2
  have v := (h (a+0.01) a (by linarith) (by linarith) (by linarith) (by linarith)).2
  simp only [edge,sum_add_distrib,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left u (exp_pos _).le)
    (mul_le_mul_of_nonneg_left v (exp_pos _).le)).trans_eq ?_
  rw [mul_left_comm (exp _),mul_left_comm (exp (-0.0101*L)),← exp_add,← exp_add,
    ← add_mul,← add_mul,add_comm 0.0099,ea,add_comm (-0.0101),← sub_eq_add_neg,eb,two_mul]

theorem joint_lower (h : MGF S X Y c L) (hc : 0.45 ≤ c) (hc' : c ≤ 1)
    (hl : 200000 ≤ L) :
    1/2 * S.card * exp (-0.704*L) ≤ ((joint S X Y L).card : ℝ) := by
  let a := 1/(1+c)
  have hp : 0 < 1+c := by linarith
  have hl' : 0 ≤ L := by linarith
  have ha : 0.5 ≤ a := (le_div_iff₀ hp).mpr (by linarith)
  have ha' : a ≤ 0.69 := (div_le_iff₀ hp).mpr (by linarith)
  have e : a*(1+c) = 1 := div_mul_cancel₀ _ hp.ne'
  have h₀ : 0 ≤ a := by linarith
  have h₁ : a ≤ 1 := by linarith
  have eq : rate c a a = a := by unfold rate; linear_combination a*e
  have low := (h a a h₀ h₁ h₀ h₁).1
  rw [eq] at low
  have sub := (low.trans (split_weight h₀)).trans (add_le_add
    (add_le_add le_rfl (edge_bound h ha ha' e)) (edge_bound (flip h) ha ha' e))
  have decay : 8 * (S.card * exp ((a-0.000049)*L)) ≤ S.card * exp ((a-0.000001)*L) := by
    rw [mul_left_comm, show (a-0.000001)*L = 0.000048*L + (a-0.000049)*L by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_trans (by linarith only [hl]) (add_one_le_exp _)) (exp_pos _).le) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ (exp_pos (2.02*a*L))
  rw [mul_assoc,← exp_add]
  have he : -0.704*L + 2.02*a*L ≤ (a-0.000001)*L := by
    linarith only [mul_le_mul_of_nonneg_right ha' hl',hl']
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)).trans ?_
  linarith only [sub,decay]

/-- All samples of a fixed length, with replacement. -/
def draws (S : Finset Ω) (t : ℕ) := Fintype.piFinset fun _ : Fin t => S

def total (X : Ω → ℝ) {t : ℕ} (w : Fin t → Ω) := ∑ i, X (w i)

@[simp] theorem card_draws (S : Finset Ω) (t : ℕ) : (draws S t).card = S.card^t := by
  simp [draws,Fintype.card_piFinset]

theorem independent (h : MGF S X Y c L) (t : ℕ) :
    MGF (draws S t) (total X) (total Y) c (t * L) := by
  intro r s hr hr' hs hs'
  have he : ∀ q : ℝ,
      ((draws S t).card : ℝ) * exp (q*(t*L)) = ((S.card : ℝ) * exp (q*L))^t := by
    intro q
    rw [card_draws,Nat.cast_pow,mul_left_comm q,exp_nat_mul,mul_pow]
  have hid : (∑ w ∈ draws S t, exp (r*total X w+s*total Y w)) =
      (∑ i ∈ S, exp (r*X i+s*Y i))^t := by
    rw [sum_pow']
    refine sum_congr rfl fun w _ => ?_
    rw [total,total,mul_sum,mul_sum,← sum_add_distrib,exp_sum]
  rw [he,he,hid]
  obtain ⟨u,v⟩ := h r s hr hr' hs hs'
  exact ⟨pow_le_pow_left₀ (by positivity) u _,pow_le_pow_left₀ (by positivity) v _⟩

private theorem taylor {x : ℝ} (hx : |x| ≤ 0.0000001) :
    |exp x - (1 + x + x^2/2)| ≤ 0.0000001*x^2 := by
  have ht := Real.exp_bound (n := 3) (x := x) (by linarith only [hx]) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at ht
  refine ht.trans ?_
  rw [pow_succ, sq_abs]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg x),sq_nonneg x]

private theorem majorant {A : ℝ} (ha : |A| ≤ 2) (hl : 0 ≤ L) (hl' : L ≤ 0.00000001) :
    exp ((A-0.000001)*L) ≤ 1 + A*L - 0.0000004*L := by
  have h₁ : |A-0.000001| ≤ 3 := by
    rw [abs_le] at ha ⊢
    constructor <;> linarith
  have h₂ : |(A-0.000001)*L| ≤ 3*L := by
    rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right h₁ hl
  have hs := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hs
  have h₃ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (le_trans h₂ (by linarith only [hl'])))).2
  linarith only [h₃,hs,mul_le_mul_of_nonneg_left hl' hl,hl]

private theorem single {A : ℝ} (ha : |A| ≤ 2) (hl : 0 ≤ L) (hl' : L ≤ 0.00000001)
    (b : ∀ i ∈ S, |X i| ≤ 0.0000001) (m : ∑ i ∈ S, X i = 0)
    (v : ∑ i ∈ S, (X i)^2 = 2 * A * L * S.card) :
    S.card * exp ((A-0.000001)*L) ≤ ∑ i ∈ S, exp (X i) ∧
    (∑ i ∈ S, exp (X i)) ≤ S.card * exp ((A+0.000001)*L) := by
  have up := sum_le_sum (s := S) fun i hi => (abs_le.mp (taylor (b i hi))).2
  have lo := sum_le_sum (s := S) fun i hi => (abs_le.mp (taylor (b i hi))).1
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,← mul_sum,
    m,v,sum_neg_distrib] at up lo
  have ne := Nat.cast_nonneg (α := ℝ) S.card
  have he := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (mul_nonneg hl ne)
  constructor
  · refine (mul_le_mul_of_nonneg_left (majorant ha hl hl') ne).trans ?_
    linarith only [lo,he]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) ne)
    linarith only [up,he,mul_nonneg hl ne]

private theorem rate_bound (hc : |c| ≤ 1) {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : |rate c r s| ≤ 2 := by
  have h₁ := pow_le_pow_left₀ hr hr' 2
  have h₂ := pow_le_pow_left₀ hs hs' 2
  have h₃ := mul_le_mul (mul_le_mul hc hr' hr zero_le_one) hs' hs (by norm_num)
  unfold rate
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs,abs_of_nonneg (by positivity)]
  linarith only [h₁,h₂,h₃]

/-- Centering, unit second moments and the cross moment of the two features. -/
structure Pair (S : Finset Ω) (X Y : Ω → ℝ) (c : ℝ) : Prop where
  mx : ∑ i ∈ S, X i = 0
  my : ∑ i ∈ S, Y i = 0
  xx : ∑ i ∈ S, X i ^ 2 = (S.card : ℝ)
  yy : ∑ i ∈ S, Y i ^ 2 = (S.card : ℝ)
  xy : ∑ i ∈ S, X i * Y i = c * S.card

variable {B d : ℝ}

theorem Pair.mgf (h : Pair S X Y c) (hc : |c| ≤ 1)
    (b : ∀ i ∈ S, |X i| ≤ B ∧ |Y i| ≤ B)
    (hd : 0 ≤ d) (hL : d^2 ≤ 0.00000001) (hb : d*B ≤ 0.00000005) :
    MGF S (fun i => d*X i) (fun i => d*Y i) c (d^2) := by
  intro r s hr hr' hs hs'
  apply single (rate_bound hc hr hr' hs hs') (sq_nonneg _) hL
  · intro i hi
    obtain ⟨bx,by'⟩ := b i hi
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs,abs_of_nonneg hd]
    have hx := (mul_le_mul_of_nonneg_left bx hd).trans hb
    have hy := (mul_le_mul_of_nonneg_left by' hd).trans hb
    linarith only [mul_le_mul hr' hx (mul_nonneg hd (abs_nonneg _)) zero_le_one,
      mul_le_mul hs' hy (mul_nonneg hd (abs_nonneg _)) zero_le_one]
  · simp only [sum_add_distrib,← mul_sum,h.mx,h.my,mul_zero,add_zero]
  · have he (i : Ω) : (r*(d*X i)+s*(d*Y i))^2 =
        (r*d)^2 * X i^2 + (s*d)^2 * Y i^2 + 2*r*s*d^2*(X i*Y i) := by ring
    simp only [he,sum_add_distrib,← mul_sum,h.xx,h.yy,h.xy,rate]
    ring

theorem Pair.correlation (h : Pair S X Y c) (hn : S.Nonempty) : |c| ≤ 1 := by
  have hp : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  have u : 0 ≤ ∑ i ∈ S, (X i-Y i)^2 := by positivity
  have v : 0 ≤ ∑ i ∈ S, (X i+Y i)^2 := by positivity
  simp only [sub_sq,add_sq,mul_assoc (2 : ℝ),sum_add_distrib,sum_sub_distrib,← mul_sum,h.xx,h.yy,h.xy]
    at u v
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [v]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [u]

def score (d : ℝ) (X : Ω → ℝ) {t : ℕ} (w : Fin t → Ω) :=
  total (fun i => d*X i) w

def successes (S : Finset Ω) (X Y : Ω → ℝ) (d : ℝ) (t : ℕ) :=
  joint (draws S t) (score d X) (score d Y) (t*d^2)

/-- The same selection rule gives both estimates for any number of samples. -/
theorem finite_test (h : Pair S X Y c) (hn : S.Nonempty)
    (b : ∀ i ∈ S, |X i| ≤ B ∧ |Y i| ≤ B)
    (hd : 0 ≤ d) (hL : d^2 ≤ 0.00000001) (hb : d*B ≤ 0.00000005)
    (t : ℕ) (ht : 200000 ≤ (t : ℝ)*d^2) :
    (0.45 ≤ c → 1/2 * (S.card : ℝ)^t * exp (-0.704*(t*d^2)) ≤
      (successes S X Y d t).card) ∧
    (c ≤ 0.01 → ((successes S X Y d t).card : ℝ) ≤
      (S.card : ℝ)^t * exp (-0.969*(t*d^2))) := by
  have hc := h.correlation hn
  have hmgf := independent (h.mgf hc b hd hL hb) t
  constructor
  · intro h'
    have hf := joint_lower hmgf h' (abs_le.mp hc).2 ht
    rw [card_draws,Nat.cast_pow] at hf
    exact hf
  · intro h'
    have hf := joint_upper hmgf h' (by positivity)
    rw [card_draws,Nat.cast_pow] at hf
    exact hf

#print axioms finite_test

section Graph

variable {V Γ : Type*} {P : Finset V} {Z : V → Ω → ℝ} {ρ : V → V → ℝ}
  {t : ℕ}

/-- Mark the vertices using the same sample for every feature. -/
def selected (P : Finset V) (Z : V → Ω → ℝ) (d : ℝ) (w : Fin t → Ω) :=
  P.filter fun p => 0.99*((t : ℝ)*d^2) ≤ score d (Z p) w

def induced (Q : Finset Γ) (l r : Γ → V) (A : Finset V) :=
  Q.filter fun q => l q ∈ A ∧ r q ∈ A

private theorem count {ι : Type*} (T : Finset ι) (p : ι → Prop) [DecidablePred p] :
      ((T.filter p).card : ℝ) = ∑ i ∈ T, if p i then (1 : ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem double_count (Q : Finset Γ) (l r : Γ → V)
    (he : ∀ q ∈ Q, l q ∈ P ∧ r q ∈ P) :
    (∑ w ∈ draws S t, ((induced Q l r (selected P Z d w)).card : ℝ)) =
      ∑ q ∈ Q, ((successes S (Z (l q)) (Z (r q)) d t).card : ℝ) := by
  simp only [induced,successes,joint,count]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => sum_congr rfl fun w _ => ?_
  simp only [selected,mem_filter,(he q hq).1,(he q hq).2,true_and]

theorem many_edges (hn : S.Nonempty)
    (hp : ∀ x ∈ P, ∀ y ∈ P, Pair S (Z x) (Z y) (ρ x y))
    (b : ∀ x ∈ P, ∀ i ∈ S, |Z x i| ≤ B)
    (hd : 0 ≤ d) (hL : d^2 ≤ 0.00000001) (hb : d*B ≤ 0.00000005)
    (ht : 200000 ≤ (t : ℝ)*d^2) (Q : Finset Γ) (l r : Γ → V)
    (he : ∀ q ∈ Q, l q ∈ P ∧ r q ∈ P) (hc : ∀ q ∈ Q, 0.45 ≤ ρ (l q) (r q)) :
    Q.card * (1/2 * (S.card : ℝ)^t * exp (-0.704*(t*d^2))) ≤
      ∑ w ∈ draws S t, ((induced Q l r (selected P Z d w)).card : ℝ) := by
  rw [double_count Q l r he,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hx,hy⟩ := he q hq
  exact (finite_test (hp _ hx _ hy) hn (fun i hi => ⟨b _ hx i hi,b _ hy i hi⟩)
    hd hL hb t ht).1 (hc q hq)


def closePairs (P : Finset V) (ρ : V → V → ℝ) :=
  (P ×ˢ P).filter fun p => 0.01 < ρ p.1 p.2

theorem second_moment (hn : S.Nonempty)
    (hp : ∀ x ∈ P, ∀ y ∈ P, Pair S (Z x) (Z y) (ρ x y))
    (b : ∀ x ∈ P, ∀ i ∈ S, |Z x i| ≤ B)
    (hd : 0 ≤ d) (hL : d^2 ≤ 0.00000001) (hb : d*B ≤ 0.00000005)
    (ht : 200000 ≤ (t : ℝ)*d^2) :
    (∑ w ∈ draws S t, ((selected P Z d w).card : ℝ)^2) ≤
      (S.card : ℝ)^t * ((P.card : ℝ)^2 * exp (-0.969*(t*d^2)) + (closePairs P ρ).card) := by
  have eq (w : Fin t → Ω) : induced (P ×ˢ P) Prod.fst Prod.snd (selected P Z d w) =
      selected P Z d w ×ˢ selected P Z d w := by
    ext p
    simp only [induced,mem_filter,mem_product,selected]
    tauto
  have he : ∀ q ∈ P ×ˢ P, q.1 ∈ P ∧ q.2 ∈ P := fun _ hq => mem_product.mp hq
  have dc := double_count (S := S) (t := t) (Z := Z) (d := d) _ Prod.fst Prod.snd he
  simp only [eq,card_product,Nat.cast_pow,← sq] at dc
  rw [dc]
  have count' :
      (S.card : ℝ)^t * ((P.card : ℝ)^2 * exp (-0.969*(t*d^2)) + (closePairs P ρ).card) =
      ∑ p ∈ P ×ˢ P, ((S.card : ℝ)^t * exp (-0.969*(t*d^2)) +
        if 0.01 < ρ p.1 p.2 then (S.card : ℝ)^t else 0) := by
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      card_product,Nat.cast_mul,closePairs]
    ring
  rw [count']
  refine sum_le_sum fun p hp' => ?_
  obtain ⟨hx,hy⟩ := he p hp'
  split_ifs with h
  · have card : (successes S (Z p.1) (Z p.2) d t).card ≤ (draws S t).card :=
      card_le_card (filter_subset _ _)
    rw [card_draws] at card
    exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast card)
  · rw [add_zero]
    exact (finite_test (hp _ hx _ hy) hn (fun i hi => ⟨b _ hx i hi,b _ hy i hi⟩)
      hd hL hb t ht).2 (le_of_not_gt h)

#print axioms many_edges
#print axioms second_moment

theorem draws_nonempty (hn : S.Nonempty) (t : ℕ) : (draws S t).Nonempty := by
  rw [← card_pos,card_draws]
  exact pow_pos (card_pos.mpr hn) _

theorem selected_pair (hn : S.Nonempty)
    (hp : ∀ x ∈ P, ∀ y ∈ P, Pair S (Z x) (Z y) (ρ x y))
    (b : ∀ x ∈ P, ∀ i ∈ S, |Z x i| ≤ B)
    (hd : 0 ≤ d) (hL : d^2 ≤ 0.00000001) (hb : d*B ≤ 0.00000005)
    (ht : 200000 ≤ (t : ℝ)*d^2) {x y : V} (hx : x ∈ P) (hy : y ∈ P)
    (hc : 0.45 ≤ ρ x y) :
    (draws S t).card * (1/2 * exp (-0.704*(t*d^2))) ≤
      (((draws S t).filter fun w => x ∈ selected P Z d w ∧ y ∈ selected P Z d w).card : ℝ) := by
  have he : ((draws S t).filter fun w => x ∈ selected P Z d w ∧ y ∈ selected P Z d w) =
      successes S (Z x) (Z y) d t := by
    ext w
    simp only [mem_filter,selected,hx,hy,true_and,successes,joint]
  rw [he,card_draws,Nat.cast_pow,← mul_assoc,mul_comm _ (1/2 : ℝ)]
  exact (finite_test (hp _ hx _ hy) hn (fun i hi => ⟨b _ hx i hi,b _ hy i hi⟩)
    hd hL hb t ht).1 hc

#print axioms selected_pair

end Graph

end Erdos657.Packing.Tilt
