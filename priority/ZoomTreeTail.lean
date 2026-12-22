import ZoomTreeSpread

/-!
# Suppression of rich motions on an ordered hierarchy

At one level the total squared change of conditional ranks is small.
Remaining matches have few possible destinations by rank dispersion.
The only extra cost in counting these matches is the diagonal.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι α β γ Λ : Type} {P : Finset ι} {G : Finset γ} {S : γ → Finset ι}
  {a : γ → ι → ι} {d : ι → ι → Λ} {ε k : ℝ} {h : ι → ι → ℝ}

def low (S : γ → Finset ι) (a : γ → ι → ι) (h : ι → ι → ℝ) (ε : ℝ) (g : γ) :=
  (S g).filter fun x => |h x (a g x)| ≤ ε

theorem low_hits (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (x y : ι) (ne : x ≠ y) :
    (hits G (low S a h ε) x y).card ≤ (P.filter fun z => |h x z| ≤ ε).card := by
  apply card_le_card_of_injOn (fun g => a g x)
  · intro g hg
    obtain ⟨hg,hgx,_⟩ := mem_filter.mp hg
    obtain ⟨hx,t⟩ := mem_filter.mp hgx
    exact mem_filter.mpr ⟨m.target g hg x hx,t⟩
  intro g hg l hl e
  obtain ⟨hg,hgx,hgy⟩ := mem_filter.mp hg
  obtain ⟨hl,hlx,hly⟩ := mem_filter.mp hl
  have gx := (mem_filter.mp hgx).1
  have gy := (mem_filter.mp hgy).1
  have lx := (mem_filter.mp hlx).1
  have ly := (mem_filter.mp hly).1
  apply m.unique g hg l hl x gx y gy ne lx ly e
  apply pin _ (m.target g hg x gx) (m.target g hg y gy) (m.target l hl y ly)
  change a g x = a l x at e
  rw [m.preserve g hg x gx y gy,e,m.preserve l hl x lx y ly]

theorem low_pairs (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (he : 0 < ε) (sparse : ∀ x ∈ P, ((P.filter fun z => |h x z| ≤ ε).card:ℝ)
      ≤ 3 * ε * P.card) :
    ∑ g ∈ G, ((low S a h ε g).card:ℝ) * (((low S a h ε g).card:ℝ) - 1) ≤
      3 * ε * (P.card:ℝ)^3 := by
  let u (_ _ : ι) := (1:ℝ)
  have aux (D : Finset ι) : (D.card:ℝ) * ((D.card:ℝ)-1) =
      ∑ x ∈ D, ∑ y ∈ D, off u x y := by
    have t := diagonal_split D u
    simp only [u,sum_const,nsmul_eq_mul,mul_one] at t
    unfold u
    linarith only [t]
  have sub (g : γ) (hg : g ∈ G) : low S a h ε g ⊆ P :=
    Subset.trans (filter_subset _ _) (m.source g hg)
  simp_rw [aux]
  rw [pair_count sub]
  have rhs : 3 * ε * (P.card:ℝ)^3 = ∑ _x ∈ P, ∑ _y ∈ P, 3 * ε * P.card := by
    simp only [sum_const,nsmul_eq_mul]
    ring
  rw [rhs]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  by_cases e : x = y
  · rw [off,ite_eq_left e,mul_zero]
    positivity
  rw [off,ite_eq_right e,show u x y = 1 from rfl,mul_one]
  exact (Nat.cast_le.mpr (low_hits m pin x y e)).trans (sparse x hx)

theorem low_sq (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((S g).card : ℝ))
    (he : 0 < ε) (sparse : ∀ x ∈ P, ((P.filter fun z => |h x z| ≤ ε).card:ℝ)
      ≤ 3 * ε * P.card) :
    ∑ g ∈ G, ((low S a h ε g).card:ℝ)^2 ≤
      3 * ε * (P.card:ℝ)^3 + (P.card:ℝ)^3 / k := by
  refine le_trans ?_ (add_le_add (low_pairs m pin he sparse) (m.large pin hk big))
  rw [← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  have l : ((low S a h ε g).card:ℝ) ≤ (S g).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  linarith only [l]

theorem drift_charge (S : γ → Finset ι) (a : γ → ι → ι) (h : ι → ι → ℝ)
    (v w : ι → ℝ) (g : γ) {δ : ℝ} (hd : 0 < δ)
    (pred : ∀ x ∈ S g, ε < |h x (a g x)| → δ ≤ |w x - v (a g x)|) :
    ((S g).card:ℝ)^2 ≤ 2 * ((low S a h ε g).card:ℝ)^2 +
      2 * drift (S g) (a g) v w ^ 2 / δ ^ 2 := by
  have e : ((S g).card:ℝ) * δ ≤ ((low S a h ε g).card:ℝ) * δ +
      drift (S g) (a g) v w := by
    rw [← nsmul_eq_mul,← sum_const,← nsmul_eq_mul,← sum_const,low,sum_filter,drift,
      ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    split
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [zero_add]; exact pred x hx (lt_of_not_ge (by assumption))
  have l : ((S g).card:ℝ) ≤ ((low S a h ε g).card:ℝ) + drift (S g) (a g) v w / δ := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hd,sub_mul]
    linarith only [e]
  have t := pow_le_pow_left₀ (Nat.cast_nonneg _) l 2
  rw [mul_div_assoc,← div_pow]
  nlinarith only [t,sq_nonneg (((low S a h ε g).card:ℝ)-drift (S g) (a g) v w / δ)]


/- Source partitions may depend on the motion. To predict a source rank
we may use the source point and its partner's parent, but not the partner's
specific child. All source partitions end coarser than the terminal cut.
The synchronization and order conditions concern only occupied cells. -/
set_option maxHeartbeats 600000 in
theorem adaptive_tail (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((S g).card : ℝ))
    {q : ℕ → ι → α} {f : ℕ → ι → ℝ} {L : ℕ} (hl : 0 < L)
    {p : ℕ → γ → ι → β} {u : ℕ → γ → ι → ℝ}
    (endpts : ((P.image (q L)).card:ℝ) ≤ k)
    (last : ∀ g ∈ G, Refines P (p L g) (q L))
    (src : ∀ i < L, ∀ g ∈ G, Ordered P (p i g) (p (i+1) g) (u i g))
    (ord : ∀ i < L, Ordered P (q i) (q (i+1)) (f i))
    (syn : ∀ i < L, ∀ g ∈ G, Sync (S g) (a g) (q i) (f i) (p i g) (u i g))
    (he : 0 < ε) (thin : ∀ i < L, Thin P (q i) (f i) ε)
    {δ : ℝ} (hd : 0 < δ) (t : ℕ → ι → α → ℝ)
    (pred : ∀ i < L, ∀ g ∈ G, ∀ x ∈ S g,
      |t i x (q i (a g x)) - frac P (p i g) (u i g) x| ≤ ε - δ) :
    ∑ g ∈ G, ((S g).card:ℝ)^2 ≤ (6 * ε + 2 / k + 16 / (L * δ^2)) * (P.card:ℝ)^3 := by
  obtain ⟨i,hi,sm⟩ := exists_min_image (range L)
    (fun j => score G S a (frac P (q j) (f j)) (fun g => frac P (p j g) (u j g)))
    (nonempty_range_iff.mpr hl.ne')
  let v := frac P (q i) (f i)
  let w (g : γ) := frac P (p i g) (u i g)
  let h (x y : ι) := t i x (q i y) - v y
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
  have e : score G S a v w ≤ 8 * (P.card:ℝ)^3 / L := by
    rw [le_div_iff₀ hp,mul_comm]
    have c := (sum_le_sum sm).trans (total_score m pin hk big endpts last src ord syn)
    rw [sum_const,nsmul_eq_mul,card_range] at c
    exact c
  have l := low_sq m pin hk big he (h := h)
    (fun x _ => (thin i (mem_range.mp hi)).interval he.le (t i x))
  have high (g : γ) (hg : g ∈ G) (x : ι) (hx : x ∈ S g) (le : ε < |h x (a g x)|) :
      δ ≤ |w g x - v (a g x)| := by
    have d0 : |t i x (q i (a g x)) - w g x| ≤ ε - δ :=
      pred i (mem_range.mp hi) g hg x hx
    have tri := abs_sub_le (t i x (q i (a g x))) (w g x) (v (a g x))
    unfold h at le
    linarith only [d0,tri,le]
  refine (sum_le_sum (s := G) (fun g hg => drift_charge S a h v (w g) g hd
    (high g hg))).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_div,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg δ))).trans_eq ?_
  ring

theorem tree_tail (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((S g).card : ℝ))
    {q : ℕ → ι → α} {f : ℕ → ι → ℝ} {L : ℕ} (hl : 0 < L)
    (endpts : ((P.image (q L)).card:ℝ) ≤ k)
    (ord : ∀ i < L, Ordered P (q i) (q (i+1)) (f i))
    (syn : ∀ i < L, ∀ g ∈ G, Sync (S g) (a g) (q i) (f i) (q i) (f i))
    (he : 0 < ε) (thin : ∀ i < L, Thin P (q i) (f i) ε) :
    ∑ g ∈ G, ((S g).card:ℝ)^2 ≤ (6 * ε + 2 / k + 16 / (L * ε^2)) * (P.card:ℝ)^3 :=
  adaptive_tail m pin hk big hl (p := fun i _ => q i) (u := fun i _ => f i)
    endpts (fun _ _ _ _ _ _ e => e) (fun i hi _ _ => ord i hi) ord syn he thin he
    (fun i x _ => frac P (q i) (f i) x) (fun _ _ _ _ _ _ => by simp)

#print axioms adaptive_tail
#print axioms tree_tail
end Erdos657.Geometry.Tree
