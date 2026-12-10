import Target
import Mathlib.Analysis.Matrix.Normed

/-!
Bourin's Question 1 has a negative answer.

Counterexample with `n = 1`, `k = 2`:

* `Φ(X) = X₀₀ · diag(1, 0)`. It is positive, and `0 ≤ Φ(X) ≤ 1` forces `0 ≤ X₀₀ ≤ 1`,
  so `Φ⁻¹(F₂) ⊆ F₁`.
* `M = 0` and the concave function `f ≡ 1`, so `f(Φ(M)) = I₂` and
  `Φ(f(M)) = Φ(I₁) = diag(1, 0)`.
* The Frobenius norm is a symmetric norm, and `‖I₂‖ = √2 > 1 = ‖diag(1, 0)‖`.
-/

open scoped Matrix MatrixOrder ComplexOrder

/-- The positive map `Φ(X) = X₀₀ · diag(1, 0)`. -/
noncomputable def bq1_phi : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := Matrix.diagonal (fun i : Fin 2 => X 0 0 * ![(1 : ℂ), 0] i)
  map_add' X Y := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' c X := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem bq1_phi_apply (X : Matrix (Fin 1) (Fin 1) ℂ) :
    bq1_phi X = Matrix.diagonal (fun i : Fin 2 => X 0 0 * ![(1 : ℂ), 0] i) := rfl

theorem bq1_phi_pos : ∀ X : Matrix (Fin 1) (Fin 1) ℂ, 0 ≤ X → 0 ≤ bq1_phi X := by
  intro X hX
  have hx : 0 ≤ X 0 0 := (Matrix.nonneg_iff_posSemidef.mp hX).diag_nonneg
  rw [bq1_phi_apply]
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp [hx]

theorem bq1_phi_reflect :
    bq1_phi ⁻¹' {X | 0 ≤ X ∧ X ≤ 1} ⊆ {X | 0 ≤ X ∧ X ≤ 1} := by
  intro X hX
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hX ⊢
  obtain ⟨h0, h1⟩ := hX
  have hp : 0 ≤ X 0 0 := by
    have := (Matrix.nonneg_iff_posSemidef.mp h0).diag_nonneg (i := (0 : Fin 2))
    simpa [bq1_phi_apply] using this
  have hq : 0 ≤ 1 - X 0 0 := by
    have := (Matrix.le_iff.mp h1).diag_nonneg (i := (0 : Fin 2))
    simpa [bq1_phi_apply] using this
  have he : X = Matrix.diagonal (fun _ : Fin 1 => X 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  constructor
  · rw [he]
    exact (Matrix.PosSemidef.diagonal (fun _ => hp)).nonneg
  · rw [Matrix.le_iff, he, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal (fun _ => hq)

open scoped Matrix.Norms.Frobenius

theorem bq1_frob_sq {m : Type} [Fintype m] (A : Matrix m m ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp only [Real.rpow_two]

theorem bq1_frob_sq_trace {m : Type} [Fintype m] (A : Matrix m m ℂ) :
    ‖A‖ ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  have key : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := by
    intro z
    have h : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact Complex.conj_mul' z
    rw [h, Complex.ofReal_re]
  rw [bq1_frob_sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [key]

theorem bq1_frob_unitary {k : ℕ} (U V X : Matrix (Fin k) (Fin k) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin k) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin k) ℂ) :
    ‖U * X * V‖ = ‖X‖ := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have h2 : ‖U * X * V‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [bq1_frob_sq_trace, bq1_frob_sq_trace]
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (Vᴴ * (Xᴴ * Uᴴ) * (U * X * V)).trace = (Vᴴ * (Xᴴ * X * V)).trace := by
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul]
      _ = (Xᴴ * X * V * Vᴴ).trace := by rw [Matrix.trace_mul_comm]
      _ = (Xᴴ * X).trace := by rw [Matrix.mul_assoc (Xᴴ * X) V Vᴴ, hV', Matrix.mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- The Frobenius norm as a symmetric norm on `k × k` complex matrices. -/
noncomputable def bq1_frobNorm (k : ℕ) : BourinQuestionOne.SymmetricNorm k where
  N X := ‖X‖
  nonneg X := norm_nonneg X
  eq_zero_iff _ := norm_eq_zero
  add_le X Y := norm_add_le X Y
  smul_eq c X := norm_smul c X
  unitary_invariant U V X hU hV := bq1_frob_unitary U V X hU hV

theorem bq1_frobNorm_apply {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) : (bq1_frobNorm k).N X = ‖X‖ := rfl

theorem bq1_norm_one_sq : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 = 2 := by
  rw [bq1_frob_sq]
  simp [Fin.sum_univ_two, Matrix.one_apply]
  norm_num

theorem bq1_norm_phi_one_sq : ‖bq1_phi 1‖ ^ 2 = 1 := by
  rw [bq1_frob_sq, bq1_phi_apply]
  simp [Fin.sum_univ_two, Matrix.diagonal_apply]

/-- `‖I₂‖ = √2` exceeds `‖Φ(I₁)‖ = 1` in the Frobenius norm. -/
theorem bq1_not_le_key : ¬ ((bq1_frobNorm 2).N 1 ≤ (bq1_frobNorm 2).N (bq1_phi 1)) := by
  intro hi
  rw [bq1_frobNorm_apply, bq1_frobNorm_apply] at hi
  have hs := pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [bq1_norm_one_sq, bq1_norm_phi_one_sq] at hs
  norm_num at hs

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hi := h 1 2 one_pos two_pos bq1_phi bq1_phi_pos bq1_phi_reflect 0 le_rfl (bq1_frobNorm 2)
    (fun _ => 1) (concaveOn_const 1 (convex_Ici 0)) (fun _ _ => zero_le_one)
  have e1 : cfc (fun _ : ℝ => (1 : ℝ)) (bq1_phi 0) = 1 := by
    rw [map_zero]
    exact cfc_const_one ℝ (0 : Matrix (Fin 2) (Fin 2) ℂ)
  have e2 : cfc (fun _ : ℝ => (1 : ℝ)) (0 : Matrix (Fin 1) (Fin 1) ℂ) = 1 :=
    cfc_const_one ℝ (0 : Matrix (Fin 1) (Fin 1) ℂ)
  rw [e1, e2] at hi
  exact bq1_not_le_key hi
