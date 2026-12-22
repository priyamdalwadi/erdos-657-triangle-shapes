import DriveStep

/-!
# Repeated comparison updates while the support remains sparse

In a block of length L the support increases from at most L to at most
5L. The decrease in squared norm in that block controls the terminal
squared norm by a constant independent of L.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


theorem Steps.append {J : ι → Vec} (s : Steps U d X H k G) (t : Steps U d X G m J) :
    Steps U d X H (k+m) J := by
  induction t with
  | zero => exact s
  | next _ h ih => exact Steps.next ih h

theorem Steps.pad (hn : U.Nonempty) (s : Steps U d X H k G) (e : k ≤ m) :
    Steps U d X H m G := by
  have step : Step U d X G G := by
    obtain ⟨p,hp⟩ := comparisons_nonempty hn d
    have z : gauge X 0 0 = 0 := by funext x; simp [gauge]
    exact ⟨p,hp,0,0,0,by simp [z],by simp⟩
  induction m, e using Nat.le_induction with
  | base => exact s
  | succ _ _ ih => exact Steps.next ih step

theorem RowControl.block (h : RowControl U d X M) (loc : Localized H L)
    (small : 2*M*(5*L) ≤ U.card) (pos : 0 < L) :
    ∃ G, Steps U d X H L G ∧ Localized G (5*L) ∧ power U G ≤ power U H ∧
      power U G ≤ 10*M^2*(power U H - power U G) := by
  have aux (k : ℕ) (hk : k ≤ L) :
      ∃ G, Steps U d X H k G ∧ Localized G (L+4*k) ∧ power U G ≤ power U H ∧
        k * power U G ≤ 10*M^2*L*(power U H - power U G) := by
    induction k with
    | zero =>
      refine ⟨H,Steps.zero,?_,le_rfl,?_⟩
      · simpa using loc
      simp
    | succ k ih =>
      obtain ⟨G,s,l,b,a⟩ := ih (by omega)
      have sz : (((L+4*k : ℕ) : ℝ)) ≤ 5*L := by exact_mod_cast (by omega : L+4*k ≤ 5*L)
      have hm := zero_le_one.trans h.large
      obtain ⟨J,step,j,e,t⟩ := h.sparse_step l
        ((mul_le_mul_of_nonneg_left sz (by positivity)).trans small)
      refine ⟨J,Steps.next s step,?_,e.trans b,?_⟩
      · rwa [show L+4*(k+1) = L+4*k+4 by omega]
      have g := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left sz (by positivity : 0 ≤ 2*M^2)) (sub_nonneg.mpr e)
      rw [Nat.cast_succ]
      linarith only [g,a,t,e,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)]
  obtain ⟨G,s,l,e,t⟩ := aux L le_rfl
  refine ⟨G,s,?_,e,?_⟩
  · rwa [show 5*L = L+4*L by omega]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pos : 0 < (L : ℝ))
  linarith only [t]

theorem RowControl.blocks (h : RowControl U d X M) (loc : Localized H L)
    (pos : 0 < L) (b : ℕ) (small : 2*M*((5^b*L : ℕ) : ℝ) ≤ U.card) :
    ∃ G, Steps U d X H (5^b*L) G ∧ Localized G (5^b*L) ∧ power U G ≤ power U H ∧
      b * power U G ≤ 10*M^2*(power U H - power U G) := by
  induction b with
  | zero =>
    simp only [pow_zero,one_mul]
    exact ⟨H,Steps.pad h.nonempty Steps.zero (Nat.zero_le _),loc,le_rfl,by simp⟩
  | succ b ih =>
    let A := 5^b*L
    have eq : 5^(b+1)*L = 5*A := by unfold A; ring
    rw [eq] at small ⊢
    have hm := zero_le_one.trans h.large
    obtain ⟨G,s,l,e,t⟩ := ih ((mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (show A ≤ 5*A by omega)) (by positivity)).trans small)
    rw [Nat.cast_mul,Nat.cast_ofNat] at small
    obtain ⟨J,k,j,p,d⟩ := h.block l small (by positivity)
    refine ⟨J,Steps.pad h.nonempty (s.append k) (show A + A ≤ 5*A by omega),j,p.trans e,?_⟩
    rw [Nat.cast_succ]
    linarith only [t,d,mul_le_mul_of_nonneg_left p (Nat.cast_nonneg b)]

#print axioms RowControl.blocks

end Erdos657.Velocity.Flux
