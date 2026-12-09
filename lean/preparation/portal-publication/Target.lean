import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Matrix.Order

open scoped MatrixOrder ComplexOrder

/-- A symmetric norm on complex square matrices, invariant under left and right unitaries. -/
structure BourinQuestionOne.SymmetricNorm (k : ℕ) where
  N : Matrix (Fin k) (Fin k) ℂ → ℝ
  nonneg : ∀ X, 0 ≤ N X
  eq_zero_iff : ∀ X, N X = 0 ↔ X = 0
  add_le : ∀ X Y, N (X + Y) ≤ N X + N Y
  smul_eq : ∀ (c : ℂ) X, N (c • X) = ‖c‖ * N X
  unitary_invariant : ∀ U V X, U ∈ Matrix.unitaryGroup (Fin k) ℂ →
    V ∈ Matrix.unitaryGroup (Fin k) ℂ → N (U * X * V) = N X

/-- The universal implication asked for in Bourin's Question 1. -/
def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ),
      (∀ X, 0 ≤ X → 0 ≤ Φ X) →
      Φ ⁻¹' {X | 0 ≤ X ∧ X ≤ 1} ⊆ {X | 0 ≤ X ∧ X ≤ 1} →
      ∀ (M : Matrix (Fin n) (Fin n) ℂ), 0 ≤ M →
        ∀ (N : BourinQuestionOne.SymmetricNorm k) (f : ℝ → ℝ),
          ConcaveOn ℝ (Set.Ici 0) f → (∀ x, 0 ≤ x → 0 ≤ f x) →
          N.N (cfc f (Φ M)) ≤ N.N (Φ (cfc f M))
