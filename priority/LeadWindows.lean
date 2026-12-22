import LeadStable

/-!
# Nested choices of the two scales
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

variable {m : ℕ → ℕ}

theorem Growth.comp (hm : Growth m) {t : ℕ → ℕ} (ht : StrictMono t) : Growth (m ∘ t) :=
  ⟨fun i => hm.1 (t i), fun i => (hm.2 (t i)).trans (hm.mono (ht (Nat.lt_succ_self _)))⟩

theorem window_pair (C b : ℕ) (m : ℕ → ℕ) (hm : Growth m) :
    ∃ L n₀ : ℕ, ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ p : Prime K, ∃ i < L, ∃ r s : ℤᵐ⁰,
      Quantile P (radius p) (m i) r ∧ Quantile P (radius p) (m (i+1)) r ∧
      Quantile (P.image mirror) (radius p) (m i) s ∧
      Quantile (P.image mirror) (radius p) (m (i+1)) s := by
  choose l n inside using fun j : ℕ => leading_stable C b (m ∘ (j + ·))
    (hm.comp (by intro u v h; exact Nat.add_lt_add_left h j))
  let t : ℕ → ℕ := Nat.rec 0 (fun _ k => k + l k + 1)
  have next (i : ℕ) : t (i+1) = t i + l (t i) + 1 := rfl
  have ht : StrictMono t := strictMono_nat_of_lt_succ (fun i => by rw [next i]; omega)
  obtain ⟨L,N,outside⟩ := leading_stable C b (m ∘ t) (hm.comp ht)
  refine ⟨t L,N + (range L).sup (n ∘ t),?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ p
  obtain ⟨i,hi,r,a,z⟩ := outside K hK P (by omega) hp hd p
  obtain ⟨hp',cnt,hd'⟩ := mirror_data hp
  have hsize : n (t i) ≤ (P.image mirror).card := by
    rw [cnt]
    have h : (n ∘ t) i ≤ (range L).sup (n ∘ t) := le_sup (mem_range.mpr hi)
    exact h.trans (by omega)
  obtain ⟨j,hj,s,q,q'⟩ := inside (t i) K hK (P.image mirror) hsize hp'
    (hd'.trans (by rw [cnt]; exact hd)) p
  have between (k : ℕ) (h : t i ≤ k) (h' : k ≤ t (i+1)) :
      Quantile P (radius p) (m k) r := by
    obtain ⟨u,hu⟩ := quantile_exists (radius p) (m k) (show P.Nonempty from by obtain ⟨x,hx,_⟩ := a.1; exact ⟨x,hx⟩)
    rwa [le_antisymm (hu.mono z (hm.mono h')) (a.mono hu (hm.mono h))] at hu
  have e := next i
  have inc := ht.monotone (show i+1 ≤ L from hi)
  exact ⟨t i+j,by omega,r,s,between _ (by omega) (by omega),between _ (by omega)
    (by omega),q,by simpa only [Function.comp_apply,add_assoc] using q'⟩

#print axioms window_pair
end Erdos657.Lower.LocalSites
