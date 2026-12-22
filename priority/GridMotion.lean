import GridBudget
import AlphaDomain

/-!
# Motion comparisons with partition weights

Both orientations use the same source kernel. The support of each
motion consists of all sources in the population whose image is
also in the population.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues
open scoped Classical

variable {K : Subfield ℝ} {α β J : Type} {P : Finset (Plane K)}
  {op : Quad K → Turn K} {f : Plane K → Plane K} {G : Finset (Turn K)}
  {S : Finset (Quad K)} {p : Quad K} {g : Turn K} {x z : Plane K}

def sites (P : Finset (Plane K)) (f : Plane K → Plane K) (g : Turn K) :=
  P.filter fun x => ∃ z ∈ P, Hit g (f x) z

def target (P : Finset (Plane K)) (f : Plane K → Plane K) (g : Turn K) (x : Plane K) :=
  if h : ∃ z ∈ P, Hit g (f x) z then h.choose else x

theorem target_spec (hx : x ∈ sites P f g) :
    target P f g x ∈ P ∧ Hit g (f x) (target P f g x) := by
  have h := (mem_filter.mp hx).2
  rw [target,dite_eq_left h]
  exact h.choose_spec

theorem sites_sub (P : Finset (Plane K)) (f : Plane K → Plane K) (g : Turn K) :
    sites P f g ⊆ P := filter_subset _ _

theorem target_eq (hx : x ∈ sites P f g) (hz : Hit g (f x) z) : target P f g x = z :=
  complexCode_injective ((target_spec hx).2.trans hz.symm)

theorem actions (act : Action op f) (unit : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1) :
    Motions P (fun x y => len (x,y)) G (sites P f) (target P f) := by
  refine ⟨fun g _ => sites_sub _ _ _,fun _ _ _ hx => (target_spec hx).1,?_,?_⟩
  · intro g hg x hx y hy
    exact (Hit.preserve (unit g hg) (target_spec hx).2 (target_spec hy).2).trans (act.iso x y)
  intro g _ h _ x hx y hy ne hx' hy' ex ey
  have a := (target_spec hx).2
  have b := (target_spec hy).2
  rw [ex] at a
  rw [ey] at b
  exact Hit.unique a b (target_spec hx').2 (target_spec hy').2 (act.inj.ne ne)

def comparisons (P : Finset (Plane K)) (op : Quad K → Turn K) (G : Finset (Turn K)) :=
  (cycles P P).filter fun p => p.1.1 ≠ p.1.2 ∧ op p ∈ G

def frame (P : Finset (Plane K)) (f : Plane K → Plane K) (g : Turn K)
    (e : Plane K × Plane K) : Quad K := (e,(target P f g e.2,target P f g e.1))

theorem comparison_sites (act : Action op f) (hp : p ∈ cycles P P) (ne : p.1.1 ≠ p.1.2) :
    p.1.1 ∈ sites P f (op p) ∧ p.1.2 ∈ sites P f (op p) ∧
    frame P f (op p) p.1 = p := by
  obtain ⟨a,b⟩ := act.hits p ne
  obtain ⟨s,t⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hx,hy⟩ := mem_product.mp s
  obtain ⟨hw,hz⟩ := mem_product.mp t
  have l : p.1.1 ∈ sites P f (op p) := mem_filter.mpr ⟨hx,p.2.2,hz,a⟩
  have r : p.1.2 ∈ sites P f (op p) := mem_filter.mpr ⟨hy,p.2.1,hw,b⟩
  exact ⟨l,r,Prod.ext rfl (Prod.ext (target_eq r b) (target_eq l a))⟩

theorem frame_comp (act : Action op f) (unit : ‖(g.1 : ℂ)‖ = 1)
    {e : Plane K × Plane K} (he : e ∈ (sites P f g).offDiag) :
    frame P f g e ∈ cycles P P ∧ op (frame P f g e) = g := by
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp he
  obtain ⟨hz,a⟩ := target_spec hx
  obtain ⟨hw,b⟩ := target_spec hy
  have len_eq : len e = len (target P f g e.2,target P f g e.1) := by
    have h : len (target P f g e.1,target P f g e.2) = len e :=
      (Hit.preserve unit a b).trans (act.iso _ _)
    refine h.symm.trans ?_
    simp only [len,Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring
  have h := act.hits (frame P f g e) ne
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨sites_sub _ _ _ hx,sites_sub _ _ _ hy⟩,mem_product.mpr ⟨hw,hz⟩⟩,len_eq⟩,
    Hit.unique h.1 h.2 a b (act.inj.ne ne)⟩

theorem frame_fiber (act : Action op f) (unit : ‖(g.1 : ℂ)‖ = 1) (hg : g ∈ G) :
    ((comparisons P op G).filter fun p => op p = g) =
      (sites P f g).offDiag.image (frame P f g) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    obtain ⟨hc,ne,_⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,h⟩ := comparison_sites act hc ne
    rw [← e]
    exact mem_image.mpr ⟨p.1,mem_offDiag.mpr ⟨hx,hy,ne⟩,h⟩
  · intro hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨hc,h⟩ := frame_comp act unit he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,(mem_offDiag.mp he).2.2,h.symm ▸ hg⟩,h⟩

theorem pairs_eq_offDiag {ι : Type} (P : Finset ι) (q : ι → α) (D : Finset ι) :
    pairs P q D = ∑ p ∈ D.offDiag, weight P q p.1 p.2 := by
  have e : D.offDiag = (D ×ˢ D).filter fun p => p.1 ≠ p.2 := by
    ext p
    simp only [mem_offDiag,mem_filter,mem_product,and_assoc]
  rw [e,sum_filter,sum_product]
  simp only [pairs,off,ite_not]

theorem sum_comparisons (act : Action op f) (unit : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1)
    (P : Finset (Plane K)) (q : Plane K → α) :
    (∑ p ∈ comparisons P op G, weight P q p.1.1 p.1.2) =
      ∑ g ∈ G, pairs P q (sites P f g) := by
  have maps : Set.MapsTo op (comparisons P op G : Set (Quad K)) G :=
    fun _ h => (mem_filter.mp h).2.2
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun g hg => ?_
  have inj : Function.Injective (frame P f g) := fun _ _ e => congrArg Prod.fst e
  rw [frame_fiber act (unit g hg) hg,sum_image inj.injOn,pairs_eq_offDiag]
  rfl

theorem sum_sub (act : Action op f) (unit : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1)
    (sub : S ⊆ cycles P P) (ne : ∀ p ∈ S, p.1.1 ≠ p.1.2)
    (inc : ∀ p ∈ S, op p ∈ G) (q : Plane K → α) :
    (∑ p ∈ S, weight P q p.1.1 p.1.2) ≤ ∑ g ∈ G, cost P q (sites P f g) := by
  have hs : S ⊆ comparisons P op G := fun p hp =>
    mem_filter.mpr ⟨sub hp,ne p hp,inc p hp⟩
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => weight_nonneg P q p.1.1 p.1.2)).trans ?_
  rw [sum_comparisons act unit]
  exact sum_le_sum fun _ _ => pairs_le _ _ _

theorem comparison_lower (act : Action op f) (hp : Proper P)
    (unit : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1) {k : ℝ} (hk : 0 < k)
    (big : ∀ g ∈ G, k+1 ≤ ((sites P f g).card : ℝ)) (q : Plane K → α) :
    ∑ g ∈ G, ((sites P f g).card : ℝ)^2 ≤
      (∑ p ∈ comparisons P op G, weight P q p.1.1 p.1.2) +
      (P.image q).card / k * (P.card : ℝ)^3 := by
  rw [sum_comparisons act unit]
  exact pairs_lower (actions act unit) (fun x hx => proper_label hp x hx) hk big q

theorem comparison_band (act : Action op f) (hp : Proper P)
    (unit : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1) {k : ℝ} (hk : 0 < k)
    (big : ∀ g ∈ G, k+1 ≤ ((sites P f g).card : ℝ))
    {I : Finset J} (hi : I.Nonempty) {B : J → Finset (Turn K)}
    (sub : ∀ i ∈ I, B i ⊆ G) (sep : Set.PairwiseDisjoint (I : Set J) B)
    {q : J → Plane K → α} {r : Plane K → β}
    (refine_all : ∀ i ∈ I, Refines P (q i) r) :
    ∃ i ∈ I, I.card * (∑ p ∈ comparisons P op (B i), weight P (q i) p.1.1 p.1.2) ≤
      (1 + (P.image r).card / k) * (P.card : ℝ)^3 := by
  obtain ⟨j,hj,s⟩ := band_small (actions act unit)
    (fun x hx => proper_label hp x hx) hk big hi sub sep refine_all
  refine ⟨j,hj,?_⟩
  rw [sum_comparisons act (fun g hg => unit g (sub j hj hg))]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => pairs_le _ _ _)
    (Nat.cast_nonneg _)).trans s

#print axioms comparison_lower
#print axioms comparison_band

end Erdos657.Geometry.Grid
