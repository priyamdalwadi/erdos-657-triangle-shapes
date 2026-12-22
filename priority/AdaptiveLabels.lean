import AdaptiveNet

/-!
# Counting fine cells with exact length labels

Take disjoint large disks as anchors. Each fine center assigned to
one anchor supplies m distinct labels. For one fixed label all its
centers are within a bounded multiple of the smallest radius there,
which permits ordinary packing in the complex plane.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}

variable {q : Plane K → Plane K} {B : ℕ}

private theorem square_gap {a b : ℂ} (hr : 0 < r) (h : ‖a^2-b^2‖ ≤ r^2) :
    ‖a‖ ≤ ‖b‖ + r := by
  have e := (norm_add_le (a^2-b^2) (b^2))
  rw [sub_add_cancel,norm_pow,norm_pow] at e
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [e,h,mul_nonneg (norm_nonneg b) hr.le]

def assigned (D : Finset (Plane K)) (X : Plane K → ℂ) (R : Plane K → ℝ) (x : Plane K) :=
  D.filter fun y => R x ≤ R y ∧ ‖X y-X x‖ ≤ 2*R y

private theorem one_label_bound (h : Radii P X m r R) (net : Net P X R η q)
    (ap : ApproxSquare P X r) (pack : PackingLimit η B)
    (hx : x ∈ P) {t : K} (sub : A ⊆ assigned (P.image q) X R x)
    (hit : ∀ y ∈ A, ∃ z ∈ popBall P X x (R x), lengthLabel y z = t) :
    A.card ≤ B := by
  rcases A.eq_empty_or_nonempty with e|ha
  · simp [e]
  have incl : A ⊆ P.image q := sub.trans (filter_subset _ _)
  have incl' := incl.trans net.inside
  obtain ⟨u,hu,least⟩ := exists_min_image A R ha
  obtain ⟨v,hv,eq⟩ := hit _ hu
  obtain ⟨hv,rv⟩ := mem_filter.mp hv
  obtain ⟨_,rx,ru⟩ := mem_filter.mp (sub hu)
  have near (y) (hy : y ∈ A) : ‖X y-X x‖ ≤ 5*R u := by
    obtain ⟨w,hw,ew⟩ := hit _ hy
    obtain ⟨hw,rw⟩ := mem_filter.mp hw
    have e := ap _ (incl' hy) _ hw _ (incl' hu) _ hv (ew.trans eq.symm)
    have a := square_gap h.positive e
    have p := norm_sub_le_norm_sub_add_norm_sub (X y) (X w) (X x)
    have l := norm_sub_le_norm_sub_add_norm_sub (X u) (X x) (X v)
    rw [norm_sub_rev (X x) (X v)] at l
    linarith only [a,p,l,rv,rw,rx,ru,h.floor x hx,h.positive]
  apply pack K A X (R u) (h.pos (incl' hu))
  · intro y hy z hz
    have p := norm_sub_le_norm_sub_add_norm_sub (X z) (X x) (X y)
    rw [norm_sub_rev (X x) (X y)] at p
    linarith only [near y hy,near z hz,p,h.pos (incl' hu)]
  intro y hy z hz ne
  by_cases e : 0 ≤ η
  · exact (mul_le_mul_of_nonneg_left (least y hy) e).trans (net.sep _ (incl hy) _ (incl hz) ne)
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge e) (h.pos (incl' hu)).le).trans
    (norm_nonneg _)

theorem assigned_bound (h : Radii P X m r R) (net : Net P X R η q)
    (ap : ApproxSquare P X r) (pack : PackingLimit η B)
    (hp : Proper P) (hd : (distances P).card ≤ C*P.card) (hx : x ∈ P)
    (size : P.card ≤ k*m) :
    (assigned (P.image q) X R x).card ≤ k*((C+1)*B) := by
  let U := popBall P X x (R x)
  let V := assigned (P.image q) X R x
  let E := V ×ˢ U
  let f (p : PairSite K) := lengthLabel p.1 p.2
  let F (t : K) := E.filter fun p => f p = t
  have hn : 0 < P.card := card_pos.mpr ⟨x,hx⟩
  have small : (allLabels P).card ≤ (C+1)*P.card := by
    rw [add_mul,one_mul]
    exact (card_insert_le _ _).trans (Nat.add_le_add hd hn)
  have su : U ⊆ P := filter_subset _ _
  have sv : V ⊆ P := (filter_subset _ _).trans net.inside
  have maps : Set.MapsTo f E (allLabels P) := by
    intro p he
    obtain ⟨a,b⟩ := mem_product.mp he
    exact label_mem (sv a) (su b)
  have bound (t : K) (_ : t ∈ allLabels P) : (F t).card ≤ B := by
    have inj : Set.InjOn Prod.fst (F t : Set (PairSite K)) := by
      rintro ⟨a,b⟩ ha ⟨c,d⟩ hc (e : a = c)
      subst c
      obtain ⟨ha,hf⟩ := mem_filter.mp ha
      obtain ⟨hc,hg⟩ := mem_filter.mp hc
      obtain ⟨ha,hb⟩ := mem_product.mp ha
      exact Prod.ext rfl (proper_label hp a (sv ha) (su hb) (su (mem_product.mp hc).2)
        (hf.trans hg.symm))
    rw [← card_image_of_injOn inj]
    apply one_label_bound (t := t) h net ap pack hx
    · exact image_subset_iff.mpr fun _ h => (mem_product.mp (mem_filter.mp h).1).1
    intro y hy
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hy
    exact ⟨p.2,(mem_product.mp (mem_filter.mp hp').1).2,(mem_filter.mp hp').2⟩
  have hit : E.card ≤ (C+1)*P.card*B := by
    rw [card_eq_sum_card_fiberwise maps]
    exact (sum_le_sum bound).trans (by simpa using Nat.mul_le_mul_right B small)
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    V.card * P.card ≤ V.card * (k*U.card) := Nat.mul_le_mul_left _
      (size.trans (Nat.mul_le_mul_left _ (h.large _ hx)))
    _ = k * E.card := by rw [show E = V ×ˢ U from rfl,card_product]; ring
    _ ≤ k * ((C+1)*P.card*B) := Nat.mul_le_mul_left _ hit
    _ = _ := by ring

theorem net_bound (h : Radii P X m r R) (net : Net P X R η q)
    (ap : ApproxSquare P X r) (pack : PackingLimit η B)
    (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (size : P.card ≤ k*m) (hm : 0 < m) :
    (P.image q).card ≤ k*(k*((C+1)*B)) := by
  let D (x) := popBall P X x (R x)
  have ne (x) (hx : x ∈ P) : (D x).Nonempty := card_pos.mp (hm.trans_le (h.large x hx))
  obtain ⟨A,sub,pw,cov⟩ := greedy_disks P R D ne
  have card : A.card ≤ k := by
    have incl : A.biUnion D ⊆ P := by
      intro y hy
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp hx).1
    apply Nat.le_of_mul_le_mul_right _ hm
    refine le_trans ?_ ((card_le_card incl).trans size)
    rw [card_biUnion pw,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => h.large _ (sub hx)
  let F := assigned (P.image q) X R
  have union : P.image q ⊆ A.biUnion F := by
    intro y hy
    obtain ⟨x,hx,rx,z,zx,zy⟩ := cov _ (net.inside hy)
    refine mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,rx,?_⟩⟩
    have a := (mem_filter.mp zx).2
    have b := (mem_filter.mp zy).2
    rw [norm_sub_rev] at b
    exact (norm_sub_le_norm_sub_add_norm_sub _ (X z) _).trans
      ((add_le_add b (a.trans rx)).trans_eq (by ring))
  refine ((card_le_card union).trans card_biUnion_le).trans ?_
  have s (x) (hx : x ∈ A) : (F x).card ≤ k*((C+1)*B) :=
    assigned_bound h net ap pack hp hd (sub hx) size
  exact (sum_le_sum s).trans (by simpa using Nat.mul_le_mul_right (k*((C+1)*B)) card)

#print axioms net_bound

end Erdos657.Geometry.Grid
