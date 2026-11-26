import PDMatchingNormalization

/-! # A homogeneous bound for each permutation monomial

Positive diagonal congruence scales the diagonal product, the permanent,
and every permutation monomial by the same factor. -/

open scoped BigOperators ComplexOrder Matrix
open Equiv

namespace PDMatchingMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transfer any unit-diagonal bound for one permutation and any real coefficient to
arbitrary Hermitian positive semidefinite matrices satisfying the principal split inequality. -/
theorem monomial_bound_of_correlation (σ : Perm ι) (c : ℝ)
    (hcor : ∀ B : Matrix ι ι ℂ, B.PosSemidef → (∀ i, B i i = 1) → PrincipalSplitBound B →
      1 + c * ‖∏ i, B i (σ i)‖ ≤ B.permanent.re)
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hSplit : PrincipalSplitBound A) :
    (∏ i, (A i i).re) + c * ‖∏ i, A i (σ i)‖ ≤ A.permanent.re := by
  classical
  by_cases hpos : ∀ i, 0 < (A i i).re
  · let d := fun i => (Real.sqrt (A i i).re)⁻¹
    have hd (i : ι) : 0 < d i := inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))
    have hunit (i : ι) : diagonalScale d A i i = 1 :=
      diagonalScale_inv_sqrt_diag A hA.isHermitian (hpos i)
    have hdiag (i : ι) : d i * (A i i).re * d i = 1 := by
      simpa only [diagonalScale, Complex.re_mul_ofReal, Complex.re_ofReal_mul, Complex.one_re]
        using congrArg Complex.re (hunit i)
    have hprod : (∏ i, d i) ^ 2 * (∏ i, (A i i).re) = 1 := by
      calc
        _ = ∏ i, d i * (A i i).re * d i := by simp only [Finset.prod_mul_distrib]; ring
        _ = 1 := by simp [hdiag]
    have hfac : 0 < (∏ i, d i) ^ 2 := pow_pos (Finset.prod_pos fun i _ => hd i) 2
    have h := hcor (diagonalScale d A) (diagonalScale_posSemidef d A hA) hunit
      (principalSplitBound_diagonalScale d A hSplit)
    have hscale := prod_diagonalScale d A 1 σ
    simp only [Perm.one_apply] at hscale
    rw [hscale, norm_mul, Complex.norm_of_nonneg hfac.le, permanent_diagonalScale,
      Complex.re_ofReal_mul] at h
    apply le_of_mul_le_mul_left _ hfac
    calc
      (∏ i, d i) ^ 2 * ((∏ i, (A i i).re) + c * ‖∏ i, A i (σ i)‖) =
          1 + c * ((∏ i, d i) ^ 2 * ‖∏ i, A i (σ i)‖) := by rw [mul_add, hprod]; ring
      _ ≤ _ := h
  · push_neg at hpos
    obtain ⟨i, hi⟩ := hpos
    have hi0 := le_antisymm hi (diag_re_nonneg A hA i)
    obtain ⟨hrow, hcol⟩ := zero_row_column_of_diag_re_zero A hA i hi0
    have hdiag : (∏ j, (A j j).re) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi0
    have hm : (∏ j, A j (σ j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hrow (σ i))
    have hp (τ : Perm ι) : (∏ j, A (τ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hcol (τ i))
    simp [hdiag, hm, Matrix.permanent, hp]

/-- The all-ones correlation matrix attains the support-two coefficient one. -/
theorem transposition_equality_example :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef ∧ PrincipalSplitBound A ∧
      (∀ i, A i i = 1) ∧ (Equiv.swap (0 : Fin 2) 1).support.card = 2 ∧
      ‖∏ i, A i (Equiv.swap 0 1 i)‖ = 1 ∧ A.permanent.re = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 1
  let C : Matrix (Fin 1) (Fin 2) ℂ := fun _ _ => 1
  have hgram : A = Cᴴ * C := by
    ext i j
    simp [A, C, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hval (s : Finset (Fin 2)) : principalPermanent A s = (s.card.factorial : ℝ) := by
    simp [principalPermanent, Matrix.permanent, A, Matrix.submatrix_apply, Fintype.card_perm]
  have hs : PrincipalSplitBound A := by
    intro s t hd
    rw [hval, hval, hval, Finset.card_union_of_disjoint hd]
    exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add s.card t.card))
  refine ⟨A, hgram ▸ Matrix.posSemidef_conjTranspose_mul_self C, hs, fun _ => rfl,
    Equiv.Perm.card_support_swap (by decide), ?_, ?_⟩
  · simp [A]
  · rw [← principalPermanent_univ, hval]
    norm_num [Nat.factorial]

end PDMatchingMatrix

#print axioms PDMatchingMatrix.monomial_bound_of_correlation
#print axioms PDMatchingMatrix.transposition_equality_example

