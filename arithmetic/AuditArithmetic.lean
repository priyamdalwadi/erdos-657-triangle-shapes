import SexticApplication

open Erdos657 Erdos657.Reduction Polynomial

/-- Restate the target without any names of imported point-counting predicates. -/
theorem uniform_sextic_abscissas :
    ∀ b : ℕ, ∃ B : ℕ, ∀ K : Subfield ℝ, Module.Finite ℚ K → Module.finrank ℚ K ≤ b →
      ∀ p : K[X], Squarefree p → p.natDegree = 6 →
      ∀ T : Finset K, (∀ c ∈ T, ∃ y : K, p.eval c = y * y) → T.card ≤ B := by
  intro b
  obtain ⟨B,h⟩ := Erdos657.Arithmetic.square_uniformity b
  exact ⟨B, fun K hf hd => h K ⟨hf,hd⟩⟩

/-- Two inputs remain for the independent route. -/
theorem from_geometry_and_shapes (core : CoreReduction) (many : ManyShapes) :
    PlanarDivergence :=
  conditional_planar core Erdos657.Arithmetic.square_uniformity many

#check Erdos657.Arithmetic.square_uniformity
#check uniform_sextic_abscissas
#check from_geometry_and_shapes
#print axioms Erdos657.Arithmetic.square_uniformity
#print axioms uniform_sextic_abscissas
#print axioms from_geometry_and_shapes
