import RichJoined

/-!
# Characteristic-zero specialization of finite tables

First pass from a commutative ring of characteristic zero to a field of
the same characteristic by avoiding all positive integers in a prime
ideal. In the field, adjoin inverse variables for the nonzero differences.
A complex point of the resulting rational polynomial system preserves
all required inequalities and products of differences.
-/
noncomputable section
namespace Erdos657.Geometry.Arrays.Table
open MvPolynomial
open scoped Classical

theorem field_image (A : Type) [CommRing A] [CharZero A] :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E), Nonempty (A →+* E) := by
  let S : Submonoid A :=
    { carrier := {x | ∃ n : ℕ, 0 < n ∧ (n : A) = x}
      one_mem' := ⟨1, by decide, Nat.cast_one⟩
      mul_mem' := by
        rintro x y ⟨m,hm,rfl⟩ ⟨n,hn,rfl⟩
        exact ⟨m*n,Nat.mul_pos hm hn,Nat.cast_mul m n⟩ }
  have h : Disjoint ((⊥ : Ideal A) : Set A) (S : Set A) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx ⟨n,hn,rfl⟩
    exact Nat.cast_ne_zero.mpr hn.ne' (Ideal.mem_bot.mp hx)
  obtain ⟨p, hp, _, hdis⟩ := Ideal.exists_le_prime_disjoint ⊥ S h
  let Q := A ⧸ p
  have charQ : CharZero Q := by
    apply charZero_of_inj_zero
    intro n hn
    by_contra hn'
    have hn₀ : Ideal.Quotient.mk p (n : A) = 0 := by rw [map_natCast]; exact hn
    exact Set.disjoint_left.mp hdis (Ideal.Quotient.eq_zero_iff_mem.mp hn₀)
      ⟨n,Nat.pos_of_ne_zero hn',rfl⟩
  let E := FractionRing Q
  exact ⟨E, inferInstance, inferInstance, ⟨(algebraMap Q E).comp (Ideal.Quotient.mk p)⟩⟩

private theorem rational_point {ι E : Type} [Finite ι] [Field E] [CharZero E] (x : ι → E) :
    ∃ y : ι → ℂ, ∀ p : MvPolynomial ι ℚ, aeval x p = 0 → aeval y p = 0 := by
  let ev : MvPolynomial ι ℚ →ₐ[ℚ] E := aeval x
  obtain ⟨m, hm, h⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top ev)
  obtain ⟨y, he⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hm
  refine ⟨y, fun p hp => (mem_vanishingIdeal_singleton_iff y p).mp ?_⟩
  rw [← he]
  exact h (RingHom.mem_ker.mpr hp)

def Relations {ι A : Type} [Ring A] (x : ι → A) (a b c d e f g h : ι) : Prop :=
  (x a - x b) * (x c - x d) = (x e - x f) * (x g - x h)

theorem specialize {ι E : Type} [Finite ι] [Field E] [CharZero E] (x : ι → E) :
    ∃ y : ι → ℂ, (∀ a b, x a ≠ x b → y a ≠ y b) ∧
      ∀ a b c d e f g h, Relations x a b c d e f g h → Relations y a b c d e f g h := by
  let v : ι ⊕ (ι × ι) → E := Sum.elim x fun p => (x p.1 - x p.2)⁻¹
  obtain ⟨y, hy⟩ := rational_point v
  let q (a : ι) : MvPolynomial (ι ⊕ (ι × ι)) ℚ := X (.inl a)
  refine ⟨fun i => y (.inl i), ?_, ?_⟩
  · intro a b hn he
    have w := hy ((q a - q b) * X (.inr (a,b)) - 1) (by
      simp only [q, map_sub, map_mul, aeval_X, map_one, v, Sum.elim_inl, Sum.elim_inr]
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr hn), sub_self])
    simp only [q, map_sub, map_mul, aeval_X, map_one, he, sub_self, zero_mul] at w
    exact zero_ne_one (sub_eq_zero.mp w)
  intro a b c d e f g h rel
  have w := hy ((q a - q b) * (q c - q d) - (q e - q f) * (q g - q h)) (by
    simpa only [q, map_sub, map_mul, aeval_X, v, Sum.elim_inl, sub_eq_zero] using
      (show (x a - x b) * (x c - x d) = (x e - x f) * (x g - x h) from rel))
  simpa only [Relations, q, map_sub, map_mul, aeval_X, sub_eq_zero] using w

end Erdos657.Geometry.Arrays.Table
