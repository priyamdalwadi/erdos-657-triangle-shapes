import ShellBoth

/-! # A diagonal bound for bounded real profiles -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Filter Topology
open scoped Classical

theorem simultaneous_drop (E : ℕ → ℕ → ℝ)
    (bounds : ∀ n i, 0 ≤ E n i ∧ E n i ≤ 1)
    (δ : ℕ → ℝ) (pos : ∀ k, 0 < δ k) :
    ∃ F : ℕ → ℕ, ∀ L : ℕ, ∃ i ≥ 2*L, ∃ n ≥ i,
      ∀ k ≤ L, F k ≤ i ∧ E n (F k) - E n i < δ k := by
  have mem (n) : E n ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => 1) :=
    ⟨fun i => (bounds n i).1,fun i => (bounds n i).2⟩
  obtain ⟨e,he,φ,inc,lim⟩ := isCompact_Icc.tendsto_subseq mem
  have low : BddBelow (Set.range e) := ⟨0,by rintro _ ⟨i,rfl⟩; exact he.1 i⟩
  have pick (k : ℕ) : ∃ j, ∀ i, e j - e i < δ k := by
    obtain ⟨j,hj⟩ := exists_lt_of_ciInf_lt (show (⨅ n, e n) < (⨅ n, e n) + δ k by
      linarith [pos k])
    exact ⟨j,fun i => by linarith only [hj,ciInf_le low i]⟩
  choose F close using pick
  refine ⟨F,?_⟩
  intro L
  obtain ⟨N,le⟩ := max_prefix F L
  let i := N + 2*L
  have cv (j) : Tendsto (fun n => E (φ n) j) atTop (𝓝 (e j)) := tendsto_pi_nhds.mp lim j
  have all : ∀ᶠ n in atTop, ∀ k ∈ range (L+1), E (φ n) (F k) - E (φ n) i < δ k :=
    (eventually_all_finset _).mpr fun k _ =>
      ((cv (F k)).sub (cv i)).eventually (gt_mem_nhds (close k i))
  obtain ⟨n,hn,rule⟩ := ((inc.tendsto_atTop.eventually (eventually_ge_atTop i)).and all).exists
  exact ⟨i,Nat.le_add_left _ _,φ n,hn,fun k hk =>
    ⟨(le k hk).trans (Nat.le_add_right _ _),rule k (mem_range.mpr (by omega))⟩⟩

#print axioms simultaneous_drop
end Erdos657.Geometry.Shells
