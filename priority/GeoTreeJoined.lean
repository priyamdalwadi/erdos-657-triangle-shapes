import GeoTreeCuts
import GeoTreeEstimate

/-!
# A finite tail bound for separated scalar clusters

The source subdivisions come from the target radii of the matches.
They may differ from one motion to another and need no lower bound on
their child masses. Only the terminal scalar alphabet is charged.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι γ Λ : Type} {P D : Finset ι} {W : ι → ℝ} {R : ℕ → ι → ℝ} {L i : ℕ}
  {x y : ι} {ε k : ℝ} {b : ι → ι}

def label (P : Finset ι) (W : ι → ℝ) (R : ℕ → ι → ℝ) (L i : ℕ) (x : ι) :=
  (R i x,address P W R i x,if i = L then W x else 0)

theorem Cuts.label_eq (c : Cuts P W R L ε) (hi : i < L) (hx : x ∈ P) (hy : y ∈ P) :
    label P W R L i y = label P W R L i x ↔ |W y-W x| ≤ R i x := by
  simp only [label,Prod.mk.injEq,hi.ne,ite_false,and_true,c.frame.tag hi.le hx hy]
  exact and_iff_right_of_imp (c.same i hi.le x hx y hy)

theorem Cuts.label_cell (c : Cuts P W R L ε) (hi : i < L) (hx : x ∈ P) :
    cell P (label P W R L i) (label P W R L i x) = band P W (R i x) x := by
  ext y
  simp only [mem_cell,band,mem_filter]
  exact and_congr_right fun hy => c.label_eq hi hx hy

theorem Cuts.label_order (c : Cuts P W R L ε) (hi : i < L) :
    Ordered P (label P W R L i) (label P W R L (i+1)) (indexAt P W R (i+1)) := by
  constructor
  · intro x hx y hy e
    apply (c.label_eq hi hy hx).mpr
    have l := (c.frame.tag hi hy hx).mp (congrArg (fun a => a.2.1) e)
    exact l.trans (c.anti (i+1) hi i (Nat.le_succ _) y hy)
  intro x hx y hy e
  exact (address_step P P W R i).2 _ hx _ hy (congrArg (fun a => a.2.1) e)

theorem Cuts.label_tie (c : Cuts P W R L ε) (hi : i < L) (hx : x ∈ P) :
    ((tie P (label P W R L i) (indexAt P W R (i+1)) x).card:ℝ) ≤
      ε/2 * (cell P (label P W R L i) (label P W R L i x)).card := by
  rw [c.label_cell hi hx]
  refine le_trans ?_ (c.drop i hi x hx)
  apply Nat.cast_le.mpr
  refine card_le_card fun y hy => ?_
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  have yp := (mem_cell.mp hy).1
  refine mem_filter.mpr ⟨yp,le_of_not_gt fun far => ?_⟩
  rcases lt_trichotomy (W y) (W x) with l|l|l
  · exact ((c.frame.index_lt hi hx yp).mpr ⟨far,l⟩).ne e
  · rw [l,sub_self,abs_zero] at far
    exact (c.pos _ hi x hx).not_gt far
  have ne : R (i+1) y < |W x-W y| := by
    by_contra! le
    rw [c.same _ hi _ yp _ hx le,abs_sub_comm] at far
    exact far.not_ge le
  exact ((c.frame.index_lt hi yp hx).mpr ⟨ne,l⟩).ne e.symm

theorem label_terminal {D : Finset ι} {Q : ℕ → ι → ℝ} :
    Refines P (address D W Q L) (label P W R L L) := by
  intro x _ y _ e
  have t : W x = W y := by simpa only [label,ite_true] using congrArg (fun a => a.2.2) e
  funext j z
  simp only [address,t]

theorem Cuts.label_count (c : Cuts P W R L ε) :
    (@Finset.image _ _ (fun a b => Classical.propDecidable (a=b)) (label P W R L L) P).card ≤ (P.image W).card := by
  letI : DecidableEq (ℝ × (ℕ → ι → ℝ) × ℝ) := fun a b => Classical.propDecidable (a=b)
  apply card_le_card_of_injOn (fun u => u.2.2)
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    simpa [label] using (mem_image_of_mem W hx)
  intro a ha b hb e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have t : W x = W y := by simpa only [label,ite_true] using e
  have le : |W x-W y| ≤ R L y := by simpa [t] using (c.pos L le_rfl _ hy).le
  simp only [label,c.same _ le_rfl _ hy _ hx le,(c.frame.tag le_rfl hy hx).mpr le,t]

def Respect (D : Finset ι) (b : ι → ι) (W : ι → ℝ) (R : ℕ → ι → ℝ) (L : ℕ) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i ≤ L,
    (|W (b y)-W (b x)| ≤ R i (b x) ↔ |W y-W x| ≤ R i (b x)) ∧
    (R i (b x) < |W (b y)-W (b x)| → (W (b y) < W (b x) ↔ W y < W x))

theorem Cuts.pull (c : Cuts P W R L ε) (sub : D ⊆ P) (tgt : ∀ x ∈ D, b x ∈ P)
    (h : Respect D b W R L) : Frame P D W (fun i x => R i (b x)) L := by
  refine ⟨sub,fun i hi x hx => c.pos i hi _ (tgt x hx),
    fun i hi j hj x hx => c.anti i hi j hj _ (tgt x hx),?_,?_⟩
  · intro i hi x hx y hy near
    exact c.same i hi _ (tgt x hx) _ (tgt y hy) ((h x hx y hy i hi).1.mpr near)
  exact fun i hi x hx y hy => c.gap i hi _ (tgt x hx) x (sub hx) y hy

theorem Cuts.sync (c : Cuts P W R L ε) (sub : D ⊆ P) (tgt : ∀ x ∈ D, b x ∈ P)
    (h : Respect D b W R L) (hi : i < L) :
    Sync D b (label P W R L i) (indexAt P W R (i+1))
      (address D W (fun j z => R j (b z)) i) (indexAt D W (fun j z => R j (b z)) (i+1)) := by
  have src := c.pull sub tgt h
  intro x hx y hy
  refine ⟨(c.label_eq hi (tgt x hx) (tgt y hy)).trans
    ((h x hx y hy i hi.le).1.trans (src.tag hi.le hx (sub hy)).symm),fun _ => ?_⟩
  rw [← not_lt,← not_lt (a := indexAt D W _ _ _),c.frame.index_lt hi (tgt y hy) (tgt x hx),
    src.index_lt hi hy hx]
  apply not_congr
  have e := h y hy x hx (i+1) hi
  have far := not_congr e.1
  simp only [not_le] at far
  exact ⟨fun ⟨l,t⟩ => ⟨far.mp l,(e.2 l).mp t⟩,
    fun ⟨l,t⟩ => ⟨far.mpr l,(e.2 (far.mpr l)).mpr t⟩⟩

def prediction (P : Finset ι) (W : ι → ℝ) (x : ι) (r : ℝ) :=
  ((band P W r x).filter (fun y => W y ≤ W x)).card / ((band P W r x).card:ℝ)

theorem Frame.predict (c : Frame P D W R L) (hi : i < L) (hx : x ∈ D) :
    prediction P W x (R i x) ≤ frac P (address D W R i) (indexAt D W R (i+1)) x ∧
    1 - prediction P W x (R i x) ≤ frac P (address D W R i) (-(indexAt D W R (i+1))) x := by
  have e : prediction P W x (R i x) = frac P (address D W R i) W x := by
    rw [frac,initial,c.cell_eq hi.le hx]
    rfl
  rw [e]
  exact rank_bracket (c.sub hx) _ (fun _ _ _ _ => index_mono D R (i+1))

variable {G : Finset γ} {S : γ → Finset ι} {a : γ → ι → ι} {d : ι → ι → Λ}

theorem geometric_tail (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((S g).card : ℝ)) (hl : 0 < L)
    (he : 0 < ε) (W : ι → ℝ) (R : ℕ → ι → ℝ) (endpts : ((P.image W).card:ℝ) ≤ k)
    (cuts : Cuts P W R L ε)
    (move : ∀ g ∈ G, ∀ x ∈ S g, ∀ y ∈ S g, ∀ i ≤ L,
      R i (a g x) < |W (a g y)-W (a g x)| →
      R i (a g x) < |W y-W x| ∧ (W (a g y) < W (a g x) ↔ W y < W x))
    (stay : ∀ g ∈ G, ∀ x ∈ S g, ∀ y ∈ S g, ∀ i ≤ L,
      |W (a g y)-W (a g x)| ≤ R i (a g x) → |W y-W x| ≤ R i (a g x)) :
    ∑ g ∈ G, ((S g).card:ℝ)^2 ≤ (6*ε + 2/k + 256/(L*ε^2)) * (P.card:ℝ)^3 := by
  have ok (g : γ) (hg : g ∈ G) : Respect (S g) (a g) W R L := by
    intro x hx y hy i hi
    have h := move g hg x hx y hy i hi
    exact ⟨⟨stay g hg x hx y hy i hi,fun e => le_of_not_gt fun l => (h l).1.not_ge e⟩,
      fun l => (h l).2⟩
  let Q (g : γ) (j : ℕ) (z : ι) := R j (a g z)
  apply bracket_tail m pin hk big hl (q := label P W R L) (f := fun i => indexAt P W R (i+1))
    (p := fun i g => address (S g) W (Q g) i) (u := fun i g => indexAt (S g) W (Q g) (i+1))
    ((Nat.cast_le.mpr cuts.label_count).trans endpts) (fun _ _ => label_terminal)
    (fun i _ g _ => address_step _ _ _ _ _) (fun _ hi => cuts.label_order hi)
    (fun _ hi g hg => cuts.sync (m.source g hg) (m.target g hg) (ok g hg) hi)
    he (fun _ hi _ hx => cuts.label_tie hi hx) (fun _ x v => prediction P W x v.1)
  exact fun _ hi g hg _ hx => (cuts.pull (m.source g hg) (m.target g hg) (ok g hg)).predict hi hx

#print axioms geometric_tail
end Erdos657.Geometry.Tree
