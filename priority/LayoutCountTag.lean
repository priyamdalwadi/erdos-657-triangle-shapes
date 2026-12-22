import NestedCutsDecay

/-!
# Tagged labels for two disjoint survivor populations

The two sides may use the same disk labels. A Boolean tag keeps their
cells distinct in the joined population.
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Lower Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {K : Subfield ℝ} {P U V W W₁ W₂ : Finset (Plane K)} {X Y : Plane K → ℂ}
  {D L M k i J : ℕ} {N H : ℕ → ℕ} {B : ℕ → ℝ}
  {r s : ℕ → Plane K → Plane K × ℝ} {x y : Plane K}
  {Z : Plane K → ℂ} {E : Plane K → ℝ} {R : ℕ → Plane K → ℝ} {ε η : ℝ}

def sideDisk (W₁ : Finset (Plane K)) (r s : ℕ → Plane K → Plane K × ℝ)
    (i : ℕ) (x : Plane K) : Plane K × ℝ :=
  if x ∈ W₁ then r i x else s i x

def diskTag (W₁ : Finset (Plane K)) (r s : ℕ → Plane K → Plane K × ℝ)
    (i : ℕ) (x : Plane K) : Bool × (Plane K × ℝ) :=
  (decide (x ∈ W₁),sideDisk W₁ r s i x)

theorem sideDisk_left (hx : x ∈ W₁) : sideDisk W₁ r s i x = r i x := by
  simp only [sideDisk,hx,ite_true]

theorem sideDisk_right (dis : Disjoint W₁ W₂) (hx : x ∈ W₂) :
    sideDisk W₁ r s i x = s i x := by
  simp only [sideDisk,disjoint_left.mp dis.symm hx,ite_false]

theorem diskTag_left (hx : x ∈ W₁) : diskTag W₁ r s i x = (true,r i x) := by
  simp [diskTag,sideDisk_left hx,hx]

theorem diskTag_right (dis : Disjoint W₁ W₂) (hx : x ∈ W₂) :
    diskTag W₁ r s i x = (false,s i x) := by
  simp [diskTag,sideDisk_right dis hx,disjoint_left.mp dis.symm hx]

theorem diskTag_cell_left (hx : x ∈ W₁) :
    cell (W₁ ∪ W₂) (diskTag W₁ r s i) (diskTag W₁ r s i x) =
      cell W₁ (r i) (r i x) := by
  ext y
  rw [mem_cell,mem_cell,diskTag_left hx]
  by_cases hy : y ∈ W₁
  · simp [diskTag_left hy,hy]
  simp [diskTag,hy]

theorem diskTag_cell_right (dis : Disjoint W₁ W₂) (hx : x ∈ W₂) :
    cell (W₁ ∪ W₂) (diskTag W₁ r s i) (diskTag W₁ r s i x) =
      cell W₂ (s i) (s i x) := by
  ext y
  rw [mem_cell,mem_cell,diskTag_right dis hx]
  by_cases hy : y ∈ W₁
  · simp [diskTag_left hy,disjoint_left.mp dis hy]
  simp [diskTag,sideDisk,hy]

theorem diskTag_count (dis : Disjoint W₁ W₂)
    (a : (W₁.image (r i)).card ≤ J) (b : (W₂.image (s i)).card ≤ J) :
    ((W₁ ∪ W₂).image (diskTag W₁ r s i)).card ≤ 2*J := by
  let A := (W₁.image (r i)).image (fun z => (true,z))
  let T := (W₂.image (s i)).image (fun z => (false,z))
  have sub : (W₁ ∪ W₂).image (diskTag W₁ r s i) ⊆ A ∪ T := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hx with u|v
    · rw [diskTag_left u]
      exact mem_union_left _ (mem_image.mpr ⟨_,mem_image_of_mem _ u,rfl⟩)
    rw [diskTag_right dis v]
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_image_of_mem _ v,rfl⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans a) (card_image_le.trans b)))

theorem label_count_le {ι α β : Type} [DecidableEq α] [DecidableEq β]
    (T : Finset ι) (f : ι → α) (g : ι → β)
    (h : ∀ x ∈ T, ∀ y ∈ T, f y = f x → g y = g x) :
    (T.image g).card ≤ (T.image f).card := by
  rcases T.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  let recover (l : α) := if t : ∃ y ∈ T, f y = l then g t.choose else g x
  refine le_trans (card_le_card ?_) (card_image_le (f := recover))
  intro b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have t : ∃ z ∈ T, f z = f y := ⟨y,hy,rfl⟩
  refine mem_image.mpr ⟨_,mem_image_of_mem _ hy,?_⟩
  simp only [recover,dite_eq_left t]
  exact h _ hy _ t.choose_spec.1 t.choose_spec.2

#print axioms diskTag_count
#print axioms label_count_le
end Erdos657.Geometry.Shells
