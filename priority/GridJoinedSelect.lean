import GridJoinedDisk

/-! # Removing the partition labels on a positive fraction -/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {R : ℕ} {q : Plane K → Plane K} {Y : Plane K → ℂ}

def Modulus (S : Finset (Plane K)) (X Y : Plane K → ℂ) (r ε : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ‖X y-X x‖ ≤ r → NearHeight X Y ε x y

theorem graph_select (pack : PackingLimit 1 R) (st : Stable P X q r R) (hr : 0 < r)
    (S : Finset (Plane K)) (sub : S ⊆ P)
    (close : ∀ x ∈ S, ∀ y ∈ S, q x = q y → NearHeight X Y ε x y) :
    ∃ U ⊆ S, S.card ≤ R^2 * U.card ∧ Modulus U X Y r ε := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨∅,Subset.refl _,by simp,by simp [Modulus]⟩
    obtain ⟨x,hx,best⟩ := exists_max_image S (fun y => (popBall S X y r).card) h
    obtain ⟨U,su,cu,eq⟩ := choose_label sub st hx hr
    let D := popBall S X x (3*r)
    have dx : x ∈ D := mem_filter.mpr ⟨hx,by rw [sub_self,norm_zero]; positivity⟩
    have su' : U ⊆ S := su.trans (filter_subset _ _)
    have cd : D.card ≤ R^2*U.card := by
      rw [sq,mul_assoc]
      exact (triple_disk pack hr best).trans (Nat.mul_le_mul_left _ cu)
    have down : S \ D ⊂ S :=
      ⟨sdiff_subset,fun b => (mem_sdiff.mp (b hx)).2 dx⟩
    obtain ⟨V,sv,cv,ok⟩ := ih _ down (sdiff_subset.trans sub)
      (fun y hy z hz => close y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1)
    have far (y) (hy : y ∈ U) (z) (hz : z ∈ V) : r < ‖X z-X y‖ := by
      obtain ⟨mem,out⟩ := mem_sdiff.mp (sv hz)
      by_contra! near
      apply out
      refine mem_filter.mpr ⟨mem,?_⟩
      linarith only [norm_sub_le_norm_sub_add_norm_sub (X z) (X y) (X x),
        (mem_filter.mp (su hy)).2,near,hr]
    have dis : Disjoint U V := by
      apply disjoint_left.mpr
      intro y hy hz
      simpa using (hr.trans (far _ hy _ hz))
    refine ⟨U ∪ V,union_subset su' (sv.trans sdiff_subset),?_,?_⟩
    · rw [card_union_of_disjoint dis,mul_add]
      have diff := card_sdiff_add_card_eq_card (show D ⊆ S from filter_subset _ _)
      omega
    intro y hy z hz near
    rcases mem_union.mp hy with hy|hy <;> rcases mem_union.mp hz with hz|hz
    · exact close _ (su' hy) _ (su' hz) (eq _ hy _ hz)
    · exact ((far _ hy _ hz).not_ge near).elim
    · rw [norm_sub_rev] at near
      exact ((far _ hz _ hy).not_ge near).elim
    exact ok _ hy _ hz near

theorem patch_graph (pack : PackingLimit 1 R) (st : Stable P X q r R) (hr : 0 < r)
    (o : Plane K → Plane K) :
    ∃ U ⊆ P, (patch P q (NearHeight X Y ε) o).card ≤ R^2 * U.card ∧
      Modulus U X Y r (2*ε) := by
  let S := patch P q (NearHeight X Y ε) o
  have sub : S ⊆ P := filter_subset _ _
  have close (x) (hx : x ∈ S) (y) (hy : y ∈ S) (eq : q x = q y) :
      NearHeight X Y (2*ε) x y := by
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    rw [eq] at a
    unfold NearHeight at a b ⊢
    rw [norm_sub_rev] at a
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add b a).trans_eq (two_mul _).symm)
  obtain ⟨U,su,sz,h⟩ := graph_select pack st hr S sub close
  exact ⟨U,su.trans sub,sz,h⟩

#print axioms patch_graph
end Erdos657.Geometry.Grid
