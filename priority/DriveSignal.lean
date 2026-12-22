import DriveProbe

/-!
# A bounded list of rich classes detects every normalized near-flex

The choice of classes is simultaneous over all velocities. On a detected
class every single representative has a variation bounded away from zero.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {C θ : ℝ}

theorem signal_lower (pin : ∀ x ∈ U, Set.InjOn (d x) U) (he : 0 < η)
    (ht : τ ≤ Real.sqrt η / 2) (sv : Defect U d X V τ) {r : Λ}
    (signal : η * U.card < ‖classSum U d r X V‖^2 / (fiber U d r).card)
    (p : ι × ι) (hp : p ∈ fiber U d r) :
    Real.sqrt η / 2 < ‖variation X V p.1 p.2‖ := by
  let T := fiber U d r
  have count : (T.card : ℝ) ≤ U.card := by
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun p : ι × ι => p.1) ?_ ?_
    · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
    intro a ha b hb eq
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
    obtain ⟨_,hb₂⟩ := mem_product.mp hb
    change a.1 = b.1 at eq
    exact Prod.ext eq (pin a.1 ha₁ ha₂ hb₂ (by rw [ea,eq,eb]))
  have pos : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨p,hp⟩)
  by_contra! bad
  have b : ‖classSum U d r X V‖ ≤ T.card * Real.sqrt η := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hk,hl⟩ := mem_product.mp (mem_filter.mp hq).1
    have a := sv _ hk _ hl _ hi _ hj ((mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm)
    linarith only [norm_le_norm_sub_add (variation X V q.1 q.2) (variation X V p.1 p.2),
      a,ht,bad]
  have b' := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [mul_pow,Real.sq_sqrt he.le] at b'
  change η * U.card < ‖classSum U d r X V‖^2 / T.card at signal
  linarith only [(lt_div_iff₀ pos).mp signal,b',
    mul_le_mul_of_nonneg_left count (show 0 ≤ η * T.card by positivity)]

def Detectors (U : Finset ι) (S : Finset Λ) (d : ι → ι → Λ)
    (X : ι → Vec) (θ μ ε : ℝ) : Prop :=
  (∀ r ∈ S, θ * U.card < (fiber U d r).card) ∧
  ∀ V : ι → Vec, Centered U V → Orthogonal U X V → meanEnergy U V = 1 →
    Defect U d X V ε → ∃ r ∈ S, ∀ p ∈ fiber U d r, μ < ‖variation X V p.1 p.2‖

theorem rich_detectors (C M R κ : ℝ) (hc : 0 < C) (hm : 1 ≤ M) (hk : 0 < κ) :
    ∃ (k : ℕ) (θ μ ε : ℝ), 0 < θ ∧ 0 < μ ∧ 0 < ε ∧
    ∀ {ι Λ : Type} {U : Finset ι} {D : Finset Λ} {d : ι → ι → Λ} {X : ι → Vec},
    RowControl U d X M → Core.Normalized U R X → Coercive U U X κ →
    (∀ x ∈ U, Set.InjOn (d x) U) → (∀ x ∈ U, ∀ y ∈ U, d x y = d y x) →
    (D.card : ℝ) ≤ C * U.card → (∀ x ∈ U, ∀ y ∈ U, d x y ∈ D) →
    ∃ S ⊆ D, S.card ≤ k ∧ Detectors U S d X θ μ ε := by
  let η := κ / 2 / C
  have he : 0 < η := by unfold η; positivity
  obtain ⟨θ,hθ,rare⟩ := rare_cutoff M R hm (show 0 < η/4 by positivity)
  obtain ⟨k,sk⟩ := exists_nat_gt (4*C^2*(32*R^2)^2 / (κ/2)^2)
  have pos : 0 < k := Nat.cast_pos.mp ((by positivity :
    0 ≤ 4*C^2*(32*R^2)^2 / (κ/2)^2).trans_lt sk)
  let ε := min (Real.sqrt κ) (min (Real.sqrt η/2) (Real.sqrt (η/(128*R^2+1))))
  have pe : 0 < ε := by unfold ε; positivity
  have sk' := ((div_lt_iff₀ (by positivity : 0 < (κ/2)^2)).mp sk).le
  have budget : C*η ≤ κ/2 := (mul_div_cancel₀ _ hc.ne').le
  have sκ : ε^2 ≤ κ := (pow_le_pow_left₀ pe.le (min_le_left _ _) 2).trans_eq (Real.sq_sqrt hk.le)
  have sη : ε ≤ Real.sqrt η/2 := (min_le_right _ _).trans (min_le_left _ _)
  have sR : 128 * R^2 * ε^2 ≤ η := by
    have a : ε ≤ Real.sqrt (η/(128*R^2+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have b := pow_le_pow_left₀ pe.le a 2
    rw [Real.sq_sqrt (by positivity)] at b
    linarith only [(le_div_iff₀ (by positivity)).mp b,sq_nonneg ε]
  refine ⟨k,θ,Real.sqrt η/2,ε,hθ,by positivity,pe,?_⟩
  intro ι Λ U D d X row hx cov pin symm size labels
  obtain ⟨S,sub,c,a⟩ := probe_detect row.nonempty hx pin symm hc.le size hk labels cov pos sk' he budget
  let W := largeLabels U S d θ
  have sub' : W ⊆ S := filter_subset _ _
  refine ⟨W,sub'.trans sub,(card_le_card sub').trans c,fun _ h => (mem_filter.mp h).2,?_⟩
  intro V cent ortho one sv
  obtain ⟨r,hr,sig⟩ := a V ε cent ortho one sκ sv
  have rich := signal_rich row.nonempty hx pin symm (rare row hx pin symm)
    cent ortho one sR sv he sig
  exact ⟨r,mem_filter.mpr ⟨hr,rich⟩,signal_lower pin he sη sv sig⟩

#print axioms rich_detectors

end Erdos657.Velocity.Flux
