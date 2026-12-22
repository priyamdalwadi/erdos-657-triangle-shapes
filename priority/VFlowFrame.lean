import VFlowRefine
import VFlowDegree

/-!
# Two possible orientations after fixing all squared lengths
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

variable {Q : ι → Point} {o e : ι}

private theorem position_roots (ho : Q o = (0,0)) (he : Q e = (1,0))
    {f : Image Q} (h : LengthFixed Q f) (i : ι) :
    let x := (split Q i).1
    let y := (split Q i).2
    f x + f y = x.val + y.val ∧ (f x = x.val ∨ f x = y.val) := by
  intro x y
  let b := (SplitField Q).val
  have eq (j) : f (distSq (split Q i) (split Q j)) = b (distSq (split Q i) (split Q j)) := h i j
  have p : f x * f y = x.val * y.val := by
    simpa only [split_zero ho,distSq,sub_zero,map_mul] using! eq o
  have q : (f x - 1) * (f y - 1) = (x.val - 1) * (y.val - 1) := by
    simpa only [split_one he,distSq,map_mul,map_sub,map_one] using! eq e
  have s : f x + f y = x.val + y.val := by linear_combination p - q
  refine ⟨s,?_⟩
  have u : (f x - x.val) * (f x - y.val) = 0 := by linear_combination f x * s - p
  simpa only [mul_eq_zero,sub_eq_zero] using u

private theorem eq_from_site [Finite ι] (ho : Q o = (0,0)) (he : Q e = (1,0))
    {f g : Image Q} (hf : LengthFixed Q f) (hg : LengthFixed Q g)
    (site : ∀ i, f (split Q i).1 = g (split Q i).1) : f = g := by
  have h (i) : f (split Q i).2 = g (split Q i).2 := by
    have e := (position_roots ho he hf i).1.trans (position_roots ho he hg i).1.symm
    rw [site] at e
    exact add_left_cancel e
  let := Fintype.ofFinite ι
  have ha : Anchored (split Q) univ := by intro i hi; exact (hi (mem_univ i)).elim
  refine embedding_eq_of_normalized ha (split_zero ho) (split_one he) (split_generates _)
    (s := (1,1)) (r := (1,1)) (t := (0,0)) (w := (0,0)) (by simp) ?_
  intro i _
  simp only [Rigidity.normalize,site i,h i]

theorem two_choices [Finite ι] (ho : Q o = (0,0)) (he : Q e = (1,0)) :
    ∃ flag : Image Q → Bool, ∀ f g, flag f = flag g → LengthFixed Q f → LengthFixed Q g → f = g := by
  by_cases p : ∃ i, (split Q i).1 ≠ (split Q i).2
  · obtain ⟨i,hi⟩ := p
    let x := (split Q i).1
    let y := (split Q i).2
    refine ⟨fun f => decide (f x = x.val),?_⟩
    intro f g same hf hg
    have test : f x = x.val ↔ g x = x.val := by simpa using same
    have a : f x = g x := by
      by_cases h : f x = x.val
      · exact h.trans (test.mp h).symm
      exact ((position_roots ho he hf i).2.resolve_left h).trans
        ((position_roots ho he hg i).2.resolve_left (mt test.mpr h)).symm
    have b : f y = g y := by
      have e : f x + f y = g x + g y := (position_roots ho he hf i).1.trans (position_roots ho he hg i).1.symm
      rw [a] at e
      exact add_left_cancel e
    apply eq_from_site ho he hf hg
    intro j
    let u := (split Q j).1
    let v := (split Q j).2
    have s : f u + f v = g u + g v :=
      (position_roots ho he hf j).1.trans (position_roots ho he hg j).1.symm
    have eq (k) : f (distSq (split Q j) (split Q k)) = g (distSq (split Q j) (split Q k)) :=
      (hf j k).trans (hg j k).symm
    have prod : f u * f v = g u * g v := by
      simpa only [distSq,split_zero ho,sub_zero,map_mul] using eq o
    have cross : (f u - g x)*(f v - g y) = (g u - g x)*(g v - g y) := by
      have e : (f u - f x)*(f v - f y) = (g u - g x)*(g v - g y) := by
        simpa only [distSq,map_mul,map_sub] using eq i
      rwa [a,b] at e
    have h : (f u - g u)*(g x - g y) = 0 := by linear_combination cross - prod + g x * s
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (fun h => hi (g.injective h))))
  refine ⟨fun _ => true,fun f g _ hf hg => eq_from_site ho he hf hg ?_⟩
  intro i
  have e : (split Q i).1 = (split Q i).2 := Classical.byContradiction fun h => p ⟨i,h⟩
  have a := (position_roots ho he hf i).2
  have b := (position_roots ho he hg i).2
  rw [← e,or_self] at a b
  exact a.trans b.symm

#print axioms two_choices
end Erdos657.Velocity.Flux
