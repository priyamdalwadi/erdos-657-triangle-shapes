import DriveSupport

/-!
# A quantitative drop for every sufficiently localized residual
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


structure RowControl (U : Finset ι) (d : ι → ι → Λ) (X : ι → Vec) (M : ℝ) : Prop where
  nonempty : U.Nonempty
  large : 1 ≤ M
  row : ∀ p ∈ comparisons U d, power U (edge X p.1 - edge X p.2) + 1 ≤ M
  point : ∀ W τ, Defect U d X W τ → ∀ x ∈ U, energy (W x) ≤ M * (meanEnergy U W + τ^2)

theorem comparisons_nonempty (hn : U.Nonempty) (d : ι → ι → Λ) :
    (comparisons U d).Nonempty := by
  obtain ⟨x,hx⟩ := hn
  have h : (x,x) ∈ U ×ˢ U := mem_product.mpr ⟨hx,hx⟩
  exact ⟨((x,x),(x,x)),mem_filter.mpr ⟨mem_product.mpr ⟨h,h⟩,rfl⟩⟩

theorem improve_nonneg (U : Finset ι) (X H : ι → Vec) (p : Test ι) :
    0 ≤ improvement U X H p := div_nonneg (sq_nonneg _)
      (add_nonneg (power_nonneg _ _) zero_le_one)

theorem RowControl.test (h : RowControl U d X M) {p : Test ι}
    (best : ∀ q ∈ comparisons U d, improvement U X H q ≤ improvement U X H p) :
    Defect U d X (adj H) (Real.sqrt (M*improvement U X H p)) := by
  intro x hx y hy z hz w hw e
  let q : Test ι := ((x,y),(z,w))
  have h₁ : (x,y) ∈ U ×ˢ U := mem_product.mpr ⟨hx,hy⟩
  have h₂ : (z,w) ∈ U ×ˢ U := mem_product.mpr ⟨hz,hw⟩
  have hq : q ∈ comparisons U d := mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,e⟩
  have b := best q hq
  unfold improvement at b
  have c := (div_le_iff₀ (add_pos_of_nonneg_of_pos (power_nonneg _ _) zero_lt_one)).mp b
  apply Real.le_sqrt_of_sq_le
  rw [← eval_edge h₁,← eval_edge h₂,← eval_sub]
  exact c.trans ((mul_le_mul_of_nonneg_left (h.row q hq) (improve_nonneg U X H p)).trans_eq
    (mul_comm _ _))

theorem RowControl.best_bound (h : RowControl U d X M) (loc : Localized H m)
    (small : 2*M*m ≤ U.card) {p : Test ι}
    (best : ∀ q ∈ comparisons U d, improvement U X H q ≤ improvement U X H p) :
    power U H ≤ 2*M^2*m*improvement U X H p := by
  have hm := zero_le_one.trans h.large
  have n : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.nonempty)
  have b (x) (hx : x ∈ U) : energy (H x) ≤
      M * (power U H / U.card + M * improvement U X H p) := by
    have t := h.point _ _ (h.test best) x hx
    rw [Real.sq_sqrt (mul_nonneg hm (improve_nonneg U X H p))] at t
    simpa only [adj,energy,meanEnergy,power,RCLike.norm_conj] using t
  have s := loc.power_bound (mul_nonneg hm (add_nonneg
    (div_nonneg (power_nonneg U H) n.le) (mul_nonneg hm (improve_nonneg U X H p)))) b
  have t := mul_le_mul_of_nonneg_right small (div_nonneg (power_nonneg U H) n.le)
  rw [mul_div_cancel₀ _ n.ne'] at t
  linarith only [s,t]

theorem RowControl.sparse_step (h : RowControl U d X M) (loc : Localized H m)
    (small : 2*M*m ≤ U.card) :
    ∃ G, Step U d X H G ∧ Localized G (m+4) ∧
      power U G ≤ power U H ∧ power U H ≤ 2*M^2*m*(power U H - power U G) := by
  obtain ⟨p,hp,best⟩ := exists_max_image (comparisons U d)
    (improvement U X H) (comparisons_nonempty h.nonempty d)
  have bound := h.best_bound loc small best
  obtain ⟨c,e⟩ := correct U H (edge X p.1 - edge X p.2)
  change _ + improvement U X H p = _ at e
  have zero : gauge X 0 0 = 0 := by funext x; simp [gauge]
  have pos := improve_nonneg U X H p
  refine ⟨H-c • (edge X p.1 - edge X p.2),⟨p,hp,0,0,c,by rw [zero,sub_zero],?_⟩,
    loc.remove (row_localized X p) c,?_,?_⟩
  · linarith only [e,pos]
  · linarith only [e,pos,sq_nonneg ‖c‖]
  · exact bound.trans (mul_le_mul_of_nonneg_left (by linarith only [e,sq_nonneg ‖c‖]) (by positivity))

#print axioms RowControl.sparse_step

end Erdos657.Velocity.Flux
