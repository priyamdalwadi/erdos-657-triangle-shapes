import AlphaSum

/-!
# Motion domains restricted to a single residue value
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

variable {op : Quad K → Turn K} {f : Plane K → Plane K} {S : Finset (Quad K)}
  {L : Finset (Plane K × Plane K)} {J : ℕ}

structure Action (op : Quad K → Turn K) (f : Plane K → Plane K) : Prop where
  inj : Function.Injective f
  iso : ∀ x y, len (f x,f y) = len (x,y)
  hits : ∀ p : Quad K, p.1.1 ≠ p.1.2 →
    Hit (op p) (f p.1.1) p.2.2 ∧ Hit (op p) (f p.1.2) p.2.1
  unit : ∀ {P : Finset (Plane K)} {p}, p ∈ cycles P P → p.1.1 ≠ p.1.2 →
    ‖((op p).1 : ℂ)‖ = 1

theorem direct_action : Action (K := K) spin id :=
  ⟨Function.injective_id,fun _ _ => rfl,spin_hits,fun hp ne => spin_unit hp ne⟩

theorem reverse_action : Action (K := K) revSpin mirror := by
  refine ⟨mirror_inj,?_,revSpin_hits,fun hp ne => revSpin_unit hp ne⟩
  intro x y
  simp only [len,mirror,Heron.sq,Prod.fst_sub,Prod.snd_sub]
  ring

def part (P : Finset (Plane K)) (f : Plane K → Plane K) (X Y : Plane K → F)
    (A : Turn K → F × F) (g : Turn K) :=
  P.filter fun x => (X x,Y x) = A g ∧ ∃ z ∈ P, Hit g (f x) z

theorem part_cost (hp : Proper P) (light : ¬ Heavy P X Y J)
    (act : Action op f) (sub : S ⊆ cycles P P) (h : Matches S L)
    (A : Turn K → F × F) :
    J * ∑ g ∈ S.image op, (part P f X Y A g).offDiag.card ≤ P.card^3 := by
  let D := part P f X Y A
  have wit (g : Turn K) (x) (hx : x ∈ D g) : ∃ z ∈ P, Hit g (f x) z :=
    (mem_filter.mp hx).2.2
  choose! a ha using wit
  have m : Motions P (fun x y => len (x,y)) (S.image op) D a := by
    refine ⟨fun _ _ => filter_subset _ _,fun g _ x hx => (ha g x hx).1,?_,?_⟩
    · intro g hg x hx y hy
      have u : ‖(g.1 : ℂ)‖ = 1 := by
        obtain ⟨p,hp',rfl⟩ := mem_image.mp hg
        exact act.unit (sub hp') (h p hp').1
      exact (Hit.preserve u (ha g x hx).2 (ha g y hy).2).trans (act.iso x y)
    intro g _ k _ x hx y hy ne ix iy ex ey
    have b := (ha g x hx).2
    have c := (ha g y hy).2
    rw [ex] at b
    rw [ey] at c
    exact Hit.unique b c (ha k x ix).2 (ha k y iy).2 (act.inj.ne ne)
  refine off_cost hp light m ?_
  intro g _ x hx y hy
  exact Prod.ext_iff.mp ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)

theorem two_squares (a b : ℕ) :
    (a+b)^2 ≤ 4 * (a*a-a) + 4 * (b*b-b) + 4 := by
  have one (n : ℕ) : 2*n ≤ n*n+1 := by
    exact_mod_cast (show (2:ℤ)*n ≤ (n:ℤ)*n+1 by nlinarith [sq_nonneg (n-1 : ℤ)])
  have ha := one a
  have hb := one b
  have hc : 2*a*b ≤ a*a + b*b := by
    exact_mod_cast (show (2:ℤ)*a*b ≤ (a:ℤ)*a + (b:ℤ)*b by nlinarith [sq_nonneg ((a:ℤ)-b)])
  rw [show (a+b)^2 = a*a + 2*a*b + b*b by ring]
  omega

#print axioms part_cost
end Erdos657.Geometry.Residues
