import SpecChart

/-!
# Dual coefficients for class sums and comparison differences

All functionals are complex bilinear. The coefficient of one class
is the sum of the two endpoint loads of its ordered edges.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}


def eval (U : Finset ι) (H V : ι → Vec) : ℂ :=
  ∑ x ∈ U, ((H x).1 * (V x).1 + (H x).2 * (V x).2)

def edge (X : ι → Vec) (p : ι × ι) (x : ι) : Vec :=
  let z := ((X p.1).2 - (X p.2).2,(X p.1).1 - (X p.2).1)
  (if x = p.1 then z else 0) - (if x = p.2 then z else 0)

def load (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec) (r : Λ) :=
  ∑ p ∈ fiber U d r, edge X p

def gauge (X : ι → Vec) (a b : Vec) (x : ι) : Vec :=
  (a.1 + b.1 * conj (X x).1,a.2 + b.2 * conj (X x).2)

theorem eval_sub (U : Finset ι) (H G V : ι → Vec) :
    eval U (H - G) V = eval U H V - eval U G V := by
  simp only [eval,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem eval_smul (U : Finset ι) (c : ℂ) (H V : ι → Vec) :
    eval U (c • H) V = c * eval U H V := by
  simp only [eval,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem eval_sum {J : Type*} (U : Finset ι) (I : Finset J) (H : J → ι → Vec) (V : ι → Vec) :
    eval U (∑ i ∈ I, H i) V = ∑ i ∈ I, eval U (H i) V := by
  simp only [eval,Finset.sum_apply,Prod.fst_sum,Prod.snd_sum,sum_mul,← sum_add_distrib]
  rw [sum_comm]

theorem eval_edge {p : ι × ι} (hp : p ∈ U ×ˢ U) (X V : ι → Vec) :
    eval U (edge X p) V = variation X V p.1 p.2 := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  let z : Vec := ((X p.1).2 - (X p.2).2,(X p.1).1 - (X p.2).1)
  have e (y : ι) (h : y ∈ U) :
      eval U (fun x => if x = y then z else 0) V = z.1 * (V y).1 + z.2 * (V y).2 := by
    unfold eval
    rw [sum_eq_single_of_mem y h]
    · simp
    intro x _ ne
    simp [ne]
  change eval U ((fun x => if x = p.1 then z else 0) - (fun x => if x = p.2 then z else 0)) V = _
  rw [eval_sub,e _ hx,e _ hy]
  dsimp only [variation,z]
  ring

theorem eval_load (U : Finset ι) (d : ι → ι → Λ) (X V : ι → Vec) (r : Λ) :
    eval U (load U d X r) V = classSum U d r X V := by
  rw [load,eval_sum]
  exact sum_congr rfl fun p hp => eval_edge (mem_filter.mp hp).1 X V

theorem eval_gauge (hv : Centered U V) (ho : Orthogonal U X V) (a b : Vec) :
    eval U (gauge X a b) V = 0 := by
  unfold Orthogonal corr at ho
  simp only [eval,gauge,add_mul,mul_assoc,sum_add_distrib,← mul_sum,hv.1,hv.2,
    ho.1,ho.2,mul_zero,add_zero]

theorem eval_sq (U : Finset ι) (H V : ι → Vec) :
    ‖eval U H V‖^2 ≤ (∑ x ∈ U, energy (H x)) * ∑ x ∈ U, energy (V x) := by
  let f := fun x => Real.sqrt (energy (H x))
  let g := fun x => Real.sqrt (energy (V x))
  have b : ‖eval U H V‖ ≤ ∑ x ∈ U, f x * g x := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow,show (f x)^2 = _ from Real.sq_sqrt (energy_nonneg (H x)),
      show (g x)^2 = _ from Real.sq_sqrt (energy_nonneg (V x))]
    unfold energy
    linarith only [sq_nonneg (‖(H x).1‖ * ‖(V x).2‖ - ‖(H x).2‖ * ‖(V x).1‖)]
  have cs := sum_mul_sq_le_sq_mul_sq U f g
  simp only [f,g,Real.sq_sqrt (energy_nonneg _)] at cs
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans cs

#print axioms eval_load
#print axioms eval_sq

end Erdos657.Velocity.Flux
