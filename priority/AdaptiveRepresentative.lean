import GridSupport

/-!
# Representatives for occupied source cells and target labels

Choose a small collection of motions by maximizing the number selected
subject to a lower bound on newly covered population. The construction
uses one class for each pair of a source cell and an eligible target
label. A source cell is counted with its full population.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing
open scoped Classical

variable {α β γ ι : Type} {P : Finset ι} {G : Finset γ} {k B n R : ℕ}

theorem select_new [DecidableEq α] (T : γ → Finset α) (hn : 0 < n)
    (small : (G.biUnion T).card ≤ B*n) (k : ℕ) :
    ∃ H ⊆ G, H.card ≤ k*B ∧ ∀ g ∈ G, k*(T g \ H.biUnion T).card ≤ n := by
  let F := G.powerset.filter fun H => H.card*n ≤ k*(H.biUnion T).card
  have empty : ∅ ∈ F := by simp [F]
  obtain ⟨H,hH,maximal⟩ := exists_max_image F card ⟨_,empty⟩
  obtain ⟨hH,low⟩ := mem_filter.mp hH
  have sub := mem_powerset.mp hH
  have bound : (H.biUnion T).card ≤ B*n := (card_le_card (biUnion_subset_biUnion_of_subset_left T sub)).trans small
  refine ⟨H,sub,Nat.le_of_mul_le_mul_right (low.trans
    ((Nat.mul_le_mul_left _ bound).trans_eq (mul_assoc _ _ _).symm)) hn,?_⟩
  intro g hg
  by_cases old : g ∈ H
  · have e : T g ⊆ H.biUnion T := fun _ h => mem_biUnion.mpr ⟨_,old,h⟩
    simp [sdiff_eq_empty_iff_subset.mpr e]
  by_contra! hi
  have inc : insert g H ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hg sub),?_⟩
    rw [card_insert_of_notMem old,biUnion_insert,Nat.succ_mul]
    rw [← card_sdiff_add_card,add_comm (T g \ H.biUnion T).card,mul_add]
    exact Nat.add_le_add low hi.le
  have bad := maximal _ inc
  rw [card_insert_of_notMem old] at bad
  omega

def Witnessed (D : γ → Finset ι) (q : ι → α) (l : γ → ι → β) (ok : γ → ι → Prop)
    (g : γ) (a : α) (b : β) : Prop :=
  ∃ y ∈ D g, ok g y ∧ q y = a ∧ l g y = b

def Missing (D : γ → Finset ι) (q : ι → α) (l : γ → ι → β) (ok : γ → ι → Prop)
    (H : Finset γ) (g : γ) (a : α) : Prop :=
  ∃ b, Witnessed D q l ok g a b ∧ ∀ h ∈ H, ¬ Witnessed D q l ok h a b

variable {D : γ → Finset ι} {q : ι → α} {l : γ → ι → β} {ok : γ → ι → Prop}

theorem representatives (ne : P.Nonempty) (options : α → Finset β)
    (bound : ∀ x ∈ P, (options (q x)).card ≤ B)
    (incl : ∀ g ∈ G, ∀ y ∈ D g, ok g y → l g y ∈ options (q y)) (k : ℕ) :
    ∃ H ⊆ G, H.card ≤ k*B ∧
      ∀ g ∈ G, k*(P.filter fun x => Missing D q l ok H g (q x)).card ≤ P.card := by
  let U := P.biUnion fun x => (options (q x)).image fun b => (x,b)
  let T (g : γ) := U.filter fun p => Witnessed D q l ok g (q p.1) p.2
  have small : (G.biUnion T).card ≤ B*P.card := by
    have sub : G.biUnion T ⊆ U := by
      intro p hp
      obtain ⟨g,_,h⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp h).1
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => card_image_le.trans (bound x hx)
  obtain ⟨H,sub,cap,good⟩ := select_new T (card_pos.mpr ne) small k
  refine ⟨H,sub,cap,?_⟩
  intro g hg
  refine le_trans (Nat.mul_le_mul_left k ?_) (good g hg)
  refine le_trans (card_le_card ?_) (card_image_le (f := Prod.fst))
  intro x hx
  obtain ⟨hx,b,hb,no⟩ := mem_filter.mp hx
  obtain ⟨y,hy,oky,e,lb⟩ := hb
  have bu : b ∈ options (q x) := by rw [← e,← lb]; exact incl g hg y hy oky
  have hu : (x,b) ∈ U := mem_biUnion.mpr ⟨x,hx,mem_image_of_mem (fun b => (x,b)) bu⟩
  refine mem_image.mpr ⟨(x,b),mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu,y,hy,oky,e,lb⟩,?_⟩,rfl⟩
  intro h
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
  exact no i hi (mem_filter.mp h).2

theorem representatives_good (ne : P.Nonempty) (options : α → Finset β)
    (bound : ∀ x ∈ P, (options (q x)).card ≤ B)
    (incl : ∀ g ∈ G, ∀ y ∈ D g, ok g y → l g y ∈ options (q y))
    (sub : ∀ g ∈ G, D g ⊆ P)
    (regular : ∀ g ∈ G, cost P q (D g) ≤ R * ((D g).card : ℝ)^2)
    (k : ℕ) :
    ∃ H ⊆ G, H.card ≤ (R*k^2)*B ∧
      ∀ g ∈ G, k*((D g).filter fun x => Missing D q l ok H g (q x)).card ≤ (D g).card := by
  obtain ⟨H,sh,b,new⟩ := representatives ne options bound incl (R*k^2)
  refine ⟨H,sh,b,?_⟩
  intro g hg
  let A := Missing D q l ok H g
  let u := (P.filter fun x => A (q x)).card
  let v := ((D g).filter fun x => A (q x)).card
  have a : P.card*v^2 ≤ u*(R*(D g).card^2) := by
    have s := support_mass (sub g hg) q A
    exact_mod_cast s.trans (mul_le_mul_of_nonneg_left (regular g hg) (Nat.cast_nonneg _))
  have c : (k*v)^2 ≤ (D g).card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
    calc
      _ = k^2 * (P.card*v^2) := by ring
      _ ≤ k^2 * (u*(R*(D g).card^2)) := Nat.mul_le_mul_left _ a
      _ = R*k^2*u*(D g).card^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (new g hg)
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) c

#print axioms representatives_good
end Erdos657.Geometry.Grid
