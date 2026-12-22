import IslandForceRankScore

/-!
# The rank change at one split

Upper and lower ranks give a charge even if source ranks have ties.
The total charge controls the mass missed by the predicted interval.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I : ℕ} {ε : ℝ}

theorem linear_charge {h : ι → ι → ℝ} (v w v' w' : ι → ℝ) (g : γ)
    (pred : ∀ x ∈ S g, ε < |h x (a g x)| →
      ε/2 ≤ |w x - v (a g x)| + |w' x - v' (a g x)|) :
    ((S g).card:ℝ)*(ε/2) ≤ ((Tree.low S a h ε g).card:ℝ)*(ε/2) +
      (drift (S g) (a g) v w + drift (S g) (a g) v' w') := by
  rw [← nsmul_eq_mul,← sum_const,← nsmul_eq_mul,← sum_const,Tree.low,sum_filter,drift,
    drift,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  split
  · exact le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [zero_add]
  exact pred x hx (lt_of_not_ge (by assumption))

theorem joint_square (G : Finset γ) (v w : γ → ℝ) :
    (∑ g ∈ G, (v g + w g))^2 ≤
    2*G.card*((∑ g ∈ G, (v g)^2) + ∑ g ∈ G, (w g)^2) := by
  have cs := sum_mul_sq_le_sq_mul_sq G (fun _ => (1 : ℝ)) (fun g => v g + w g)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  rw [mul_comm (2:ℝ),mul_assoc,← sum_add_distrib,mul_sum]
  refine cs.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (Nat.cast_nonneg _))
  intro g _
  nlinarith only [sq_nonneg (v g - w g)]

set_option maxHeartbeats 750000 in
theorem layer_lower (m : Family P G S a) (many : P.card^2 ≤ I * ∑ g ∈ G, (S g).card)
    (hv : V ⊆ P) (tv : ∀ g ∈ G, ∀ x ∈ S g, a g x ∈ V)
    {q : ι → α} {f : ι → ℝ} {p : γ → ι → β} {u : γ → ι → ℝ}
    (he : 0 < ε) (small : 6*(I:ℝ)*ε ≤ 1)
    (ties : ∀ x ∈ V, ((tie P q f x).card:ℝ) ≤ ε/2 * (cell P q (q x)).card)
    (t : ι → α → ℝ)
    (pred : ∀ g ∈ G, ∀ x ∈ S g,
      t x (q (a g x)) ≤ frac P (p g) (u g) x ∧
      1 - t x (q (a g x)) ≤ frac P (p g) (-(u g)) x) :
    ε^2 * (P.card:ℝ)^4 ≤ 32*(I:ℝ)^2 * G.card *
      (score G S a (frac P q f) (fun g => frac P (p g) (u g)) +
       score G S a (frac P q (-f)) (fun g => frac P (p g) (-(u g)))) := by
  let v := frac P q f
  let w (g) := frac P (p g) (u g)
  let v' := frac P q (-f)
  let w' (g) := frac P (p g) (-(u g))
  let h (x y) := t x (q y) - v y
  let A (g) := drift (S g) (a g) v (w g)
  let B (g) := drift (S g) (a g) v' (w' g)
  have high (g : γ) (hg : g ∈ G) (x : ι) (hx : x ∈ S g) (bad : ε < |h x (a g x)|) :
      ε/2 ≤ |w g x - v (a g x)| + |w' g x - v' (a g x)| := by
    obtain ⟨lo,up⟩ := pred g hg x hx
    have hy := m.target g hg x hx
    apply two_errors lo up _ bad
    rw [rank_sum hy]
    have pos : 0 < ((cell P q (q (a g x))).card:ℝ) := Nat.cast_pos.mpr (cell_pos hy)
    exact add_le_add le_rfl ((div_le_iff₀ pos).mpr (ties _ (tv g hg x hx)))
  have bill := sum_le_sum (s := G) fun g hg =>
    linear_charge (S := S) (a := a) (h := h) v (w g) v' (w' g) g (high g hg)
  rw [sum_add_distrib,← sum_mul,← sum_mul] at bill
  have lower : (P.card:ℝ)^2 ≤ I * ∑ g ∈ G, ((S g).card:ℝ) := by exact_mod_cast many
  have low := low_mass m hv tv he.le ties t
  change (∑ g ∈ G, ((Tree.low S a h ε g).card:ℝ)) ≤ _ at low
  have charge : ε*(P.card:ℝ)^2 ≤ 4*I*∑ g ∈ G, (A g + B g) := by
    unfold A B
    linarith only [mul_le_mul_of_nonneg_left bill (by positivity : (0:ℝ) ≤ 4*I),
      mul_le_mul_of_nonneg_left lower he.le,
      mul_le_mul_of_nonneg_left low (by positivity : (0:ℝ) ≤ 2*I*ε),
      mul_le_mul_of_nonneg_right small (by positivity : (0:ℝ) ≤ ε*P.card^2)]
  have j := mul_le_mul_of_nonneg_left (joint_square G A B) (sq_nonneg (4*(I:ℝ)))
  have c := pow_le_pow_left₀ (by positivity) charge 2
  change ε^2 * (P.card:ℝ)^4 ≤ 32*(I:ℝ)^2 * G.card *
    ((∑ g ∈ G, (A g)^2) + ∑ g ∈ G, (B g)^2)
  linarith only [j,c]

#print axioms layer_lower
end Erdos657.Geometry.IslandForce
