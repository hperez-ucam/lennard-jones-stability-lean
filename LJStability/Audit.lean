import LJStability.Stability

/-! Audit: the statement spelled out with Mathlib notions only, plus sanity checks. -/

open LJ

/-- Same theorem without any project definition. -/
theorem lennard_jones_stability (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : Function.Injective x) :
    -(9.1773 : ℝ) * N ≤
      ∑ i, ∑ j ∈ Finset.Ioi i, (1 / dist (x i) (x j) ^ 12 - 2 / dist (x i) (x j) ^ 6) := by
  have h := lennardJones_energy_ge x hx
  norm_num [V] at h ⊢
  exact h

/-- The potential has value `-1` at distance `1`, and never less. -/
example : V 1 = -1 := by norm_num [V]
example (r : ℝ) (hr : 0 < r) : -1 ≤ V r := by
  have h : V r + 1 = (1 / r ^ 6 - 1) ^ 2 := by unfold V; field_simp; ring
  nlinarith [sq_nonneg (1 / r ^ 6 - 1)]

#print axioms lennard_jones_stability
