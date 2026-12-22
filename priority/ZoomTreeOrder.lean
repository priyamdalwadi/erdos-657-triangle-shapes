import ZoomTreeRank

/-!
# Rank transport by partial order isomorphisms
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι α β γ Λ : Type} {P D : Finset ι} {q : ι → α} {r : ι → α}
  {f : ι → ℝ} {b : ι → ι}

def Sync (D : Finset ι) (b : ι → ι) (q : ι → α) (f : ι → ℝ) (p : ι → β) (u : ι → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, (q (b y) = q (b x) ↔ p y = p x) ∧
    (p y = p x → (f (b y) ≤ f (b x) ↔ u y ≤ u x))

variable {p : ι → β} {u : ι → ℝ} {s : ι → β} {v : ι → ℝ}

theorem Sync.same_frac (syn : Sync D b q f p u) (inj : Set.InjOn b D)
    {x : ι} (hx : x ∈ D) : frac (D.image b) q f (b x) = frac D p u x := by
  have e : cell (D.image b) q (q (b x)) = (cell D p (p x)).image b := by
    ext z
    simp only [mem_cell,mem_image]
    exact ⟨fun ⟨⟨y,hy,h⟩,e⟩ => ⟨y,⟨hy,(syn x hx y hy).1.mp (h.symm ▸ e)⟩,h⟩,
      fun ⟨y,⟨hy,e⟩,h⟩ => ⟨⟨y,hy,h⟩,h ▸ (syn x hx y hy).1.mpr e⟩⟩
  have ui : initial (D.image b) q f (b x) = (initial D p u x).image b := by
    ext z
    simp only [initial,e,mem_filter,mem_image,mem_cell]
    exact ⟨fun ⟨⟨y,⟨hy,t⟩,h⟩,v⟩ => ⟨y,⟨⟨hy,t⟩,(syn x hx y hy).2 t |>.mp (h.symm ▸ v)⟩,h⟩,
      fun ⟨y,⟨⟨hy,t⟩,v⟩,h⟩ => ⟨⟨y,⟨hy,t⟩,h⟩,h ▸ ((syn x hx y hy).2 t).mpr v⟩⟩
  have ic : Set.InjOn b (cell D p (p x)) := inj.mono (fun _ h => (mem_cell.mp h).1)
  have ii : Set.InjOn b (initial D p u x) := ic.mono (fun _ h => (mem_filter.mp h).1)
  rw [frac,frac,e,ui,card_image_of_injOn ii,card_image_of_injOn ic]

def drift (D : Finset ι) (b : ι → ι) (h : ι → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ x ∈ D, |v x - h (b x)|

theorem drift_sq (sub : D ⊆ P) (tgt : D.image b ⊆ P) (inj : Set.InjOn b D)
    (ord : Ordered P q r f) (src : Ordered P p s u) (syn : Sync D b q f p u) :
    drift D b (frac P q f) (frac P p u) ^ 2 ≤
      2 * (cost P s D - cost P p D + (cost P r (D.image b) - cost P q (D.image b))) := by
  have le : drift D b (frac P q f) (frac P p u) ≤ shift P D p u + shift P (D.image b) q f := by
    rw [shift,shift,sum_image inj,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [syn.same_frac inj hx,abs_sub_comm (frac D p u x)]
    exact abs_sub_le _ _ _
  have nn : 0 ≤ drift D b (frac P q f) (frac P p u) := sum_nonneg fun _ _ => abs_nonneg _
  refine (pow_le_pow_left₀ nn le 2).trans ?_
  nlinarith only [sq_nonneg (shift P D p u-shift P (D.image b) q f),
    shift_sq sub src,shift_sq tgt ord]

variable {G : Finset γ} {S : γ → Finset ι} {a : γ → ι → ι} {d : ι → ι → Λ}

def targets (S : γ → Finset ι) (a : γ → ι → ι) (g : γ) := (S g).image (a g)

theorem injects (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (g : γ) (hg : g ∈ G) : Set.InjOn (a g) (S g) := by
  intro x hx y hy e
  apply pin x (m.source g hg hx) (m.source g hg hx) (m.source g hg hy)
  rw [← m.preserve g hg x hx x hx,← m.preserve g hg x hx y hy,e]

theorem reverse_motions (m : Motions P d G S a) :
    ∃ b, Motions P d G (targets S a) b := by
  let b (g : γ) (x : ι) := if h : ∃ z ∈ S g, a g z = x then h.choose else x
  have hb (g : γ) (x : ι) (hx : x ∈ targets S a g) : b g x ∈ S g ∧ a g (b g x) = x := by
    have h := mem_image.mp hx
    simp only [b,dite_eq_left h]
    exact h.choose_spec
  refine ⟨b,?_,?_,?_,?_⟩
  · intro g hg x hx
    rw [← (hb g x hx).2]
    exact m.target g hg _ (hb g x hx).1
  · exact fun g hg x hx => m.source g hg (hb g x hx).1
  · intro g hg x hx y hy
    have e := m.preserve g hg _ (hb g x hx).1 _ (hb g y hy).1
    rw [(hb g x hx).2,(hb g y hy).2] at e
    exact e.symm
  · intro g hg l hl x hx y hy ne hx' hy' ex ey
    apply m.unique g hg l hl _ (hb g x hx).1 _ (hb g y hy).1
    · intro h
      exact ne ((hb g x hx).2.symm.trans ((congrArg (a g) h).trans (hb g y hy).2))
    · rw [ex]; exact (hb l x hx').1
    · rw [ey]; exact (hb l y hy').1
    · rw [(hb g x hx).2,ex,(hb l x hx').2]
    · rw [(hb g y hy).2,ey,(hb l y hy').2]

def score (G : Finset γ) (S : γ → Finset ι) (a : γ → ι → ι) (h : ι → ℝ)
    (w : γ → ι → ℝ) :=
  ∑ g ∈ G, drift (S g) (a g) h (w g) ^ 2

set_option maxHeartbeats 600000 in
theorem total_score (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    {k : ℝ} (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((S g).card : ℝ))
    {q : ℕ → ι → α} {f : ℕ → ι → ℝ} {L : ℕ}
    {p : ℕ → γ → ι → β} {u : ℕ → γ → ι → ℝ}
    (endpts : ((P.image (q L)).card:ℝ) ≤ k)
    (last : ∀ g ∈ G, Refines P (p L g) (q L))
    (src : ∀ i < L, ∀ g ∈ G, Ordered P (p i g) (p (i+1) g) (u i g))
    (ord : ∀ i < L, Ordered P (q i) (q (i+1)) (f i))
    (syn : ∀ i < L, ∀ g ∈ G, Sync (S g) (a g) (q i) (f i) (p i g) (u i g)) :
    ∑ i ∈ range L, score G S a (frac P (q i) (f i)) (fun g => frac P (p i g) (u i g)) ≤ 8 * (P.card : ℝ)^3 := by
  obtain ⟨b,mb⟩ := reverse_motions m
  have big' (g : γ) (hg : g ∈ G) : k + 1 ≤ ((targets S a g).card:ℝ) := by
    rw [targets,card_image_of_injOn (injects m pin g hg)]
    exact big g hg
  let E (i : ℕ) := 2 * ((∑ g ∈ G, cost P (p i g) (S g)) +
    (∑ g ∈ G, cost P (q i) (targets S a g)))
  have step (i : ℕ) (hi : i ∈ range L) :
      score G S a (frac P (q i) (f i)) (fun g => frac P (p i g) (u i g)) ≤ E (i+1) - E i := by
    have il := mem_range.mp hi
    simp only [E,← mul_sub,← sum_add_distrib,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun g hg => ?_
    exact (drift_sq (m.source g hg) (mb.source g hg) (injects m pin g hg)
      (ord i il) (src i il g hg) (syn i il g hg)).trans_eq (by unfold targets; ring)
  refine (sum_le_sum step).trans ?_
  rw [sum_range_sub]
  have nn : 0 ≤ E 0 := mul_nonneg (by norm_num) (add_nonneg
    (sum_nonneg fun _ _ => cost_nonneg _ _ _) (sum_nonneg fun _ _ => cost_nonneg _ _ _))
  have l := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ endpts hk.le)
    (pow_nonneg (Nat.cast_nonneg P.card : (0:ℝ) ≤ _) 3)
  have mono := sum_le_sum (s := G) fun g hg => cost_mono (m.source g hg) (last g hg)
  unfold E at *
  linarith only [mono,nn,l,budget m pin hk big (q L),budget mb pin hk big' (q L)]

#print axioms total_score
end Erdos657.Geometry.Tree
