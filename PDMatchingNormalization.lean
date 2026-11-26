import PDMatchingLiebBlocks
import PDMatchingCharacter

/-! # Normalization of Hermitian positive semidefinite matrices

Diagonal congruence multiplies every permutation monomial by the same real
factor. Positive diagonal entries can therefore be normalized to one. A zero
diagonal entry of a positive semidefinite matrix forces its row and column
to vanish.
-/

open scoped BigOperators ComplexOrder
open Equiv UniversalMatching

namespace PDMatchingMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scale row and column `i` by the same real number `d i`. -/
noncomputable def diagonalScale (d : ι → ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => (d i : ℂ) * A i j * (d j : ℂ)

theorem diagonalScale_posSemidef (d : ι → ℝ) (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (diagonalScale d A).PosSemidef := by
  let D := Matrix.diagonal (fun i => (d i : ℂ))
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr
    (fun i => by simp [IsSelfAdjoint, Complex.star_def])
  have he : diagonalScale d A = D.conjTranspose * A * D := by
    rw [hD.eq]
    ext i j
    simp only [diagonalScale, D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [he]
  exact hA.conjTranspose_mul_mul_same D

omit [DecidableEq ι] in
theorem prod_diagonalScale (d : ι → ℝ) (A : Matrix ι ι ℂ) (p q : Perm ι) :
    (∏ i, diagonalScale d A (p i) (q i)) =
      (((∏ i, d i) ^ 2 : ℝ) : ℂ) * ∏ i, A (p i) (q i) := by
  have hp : (∏ i, (d (p i) : ℂ)) = ∏ i, (d i : ℂ) := Equiv.prod_comp p (fun i => (d i : ℂ))
  have hq : (∏ i, (d (q i) : ℂ)) = ∏ i, (d i : ℂ) := Equiv.prod_comp q (fun i => (d i : ℂ))
  simp only [diagonalScale, Finset.prod_mul_distrib, hp, hq, Complex.ofReal_pow, Complex.ofReal_prod]
  ring

theorem permanent_diagonalScale (d : ι → ℝ) (A : Matrix ι ι ℂ) :
    (diagonalScale d A).permanent = (((∏ i, d i) ^ 2 : ℝ) : ℂ) * A.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact prod_diagonalScale d A σ 1

omit [Fintype ι] in
theorem principalPermanent_diagonalScale (d : ι → ℝ) (A : Matrix ι ι ℂ) (s : Finset ι) :
    principalPermanent (diagonalScale d A) s =
      (∏ i ∈ s, d i) ^ 2 * principalPermanent A s := by
  let B := A.submatrix ((↑) : s → ι) ((↑) : s → ι)
  change (diagonalScale (fun i : s => d i) B).permanent.re = (∏ i ∈ s, d i) ^ 2 * B.permanent.re
  rw [permanent_diagonalScale, Complex.re_ofReal_mul, Finset.prod_coe_sort]

omit [Fintype ι] in
theorem principalSplitBound_diagonalScale (d : ι → ℝ) (A : Matrix ι ι ℂ)
    (hSplit : PrincipalSplitBound A) : PrincipalSplitBound (diagonalScale d A) := by
  intro s t hd
  simp only [principalPermanent_diagonalScale, Finset.prod_union hd]
  have h := mul_le_mul_of_nonneg_left (hSplit s t hd)
    (sq_nonneg ((∏ i ∈ s, d i) * ∏ i ∈ t, d i))
  calc
    _ = ((∏ i ∈ s, d i) * ∏ i ∈ t, d i) ^ 2 * (principalPermanent A s * principalPermanent A t) := by ring
    _ ≤ _ := h

theorem diag_re_nonneg (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (i : ι) :
    0 ≤ (A i i).re := by
  have h := hA.re_dotProduct_nonneg (Pi.single i 1)
  simpa only [Matrix.mulVec_single_one, ← Pi.single_star, star_one,
    single_one_dotProduct, Matrix.transpose_apply] using h

theorem zero_row_column_of_diag_re_zero (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (i : ι) (hi : (A i i).re = 0) : (∀ j, A i j = 0) ∧ (∀ j, A j i = 0) := by
  have hre := Complex.conj_eq_iff_re.mp (hA.isHermitian.apply i i)
  have hii : A i i = 0 := by rw [← hre, hi, Complex.ofReal_zero]
  have hq : dotProduct (star (Pi.single i (1 : ℂ))) (A.mulVec (Pi.single i 1)) = 0 := by
    simpa only [Matrix.mulVec_single_one, ← Pi.single_star, star_one,
      single_one_dotProduct, Matrix.transpose_apply] using hii
  have hv := (hA.dotProduct_mulVec_zero_iff _).mp hq
  rw [Matrix.mulVec_single_one] at hv
  have hcol (j : ι) : A j i = 0 := congrFun hv j
  exact ⟨fun j => by rw [← hA.isHermitian.apply i j, hcol, star_zero], hcol⟩

omit [Fintype ι] [DecidableEq ι] in
theorem diagonalScale_inv_sqrt_diag (A : Matrix ι ι ℂ) (hA : A.IsHermitian) {i : ι}
    (hi : 0 < (A i i).re) :
    diagonalScale (fun j => (Real.sqrt (A j j).re)⁻¹) A i i = 1 := by
  let d := fun j => (Real.sqrt (A j j).re)⁻¹
  have hre := Complex.conj_eq_iff_re.mp (hA.apply i i)
  have hreal : d i * (A i i).re * d i = 1 := by
    dsimp only [d]
    have hn := (Real.sqrt_pos.mpr hi).ne'
    field_simp
  calc
    diagonalScale d A i i = ((d i * (A i i).re * d i : ℝ) : ℂ) := by
      simp only [diagonalScale, Complex.ofReal_mul, hre]
    _ = 1 := by rw [hreal, Complex.ofReal_one]

variable {G : Type} [Group G] [Fintype G]

omit [DecidableEq ι] in
theorem normalizedCharacterSum_diagonalScale (ρ : G →* Perm ι) (V : FDRep ℂ G)
    (d : ι → ℝ) (A : Matrix ι ι ℂ) :
    normalizedCharacterSum ρ V (diagonalScale d A) =
      (((∏ i, d i) ^ 2 : ℝ) : ℂ) * normalizedCharacterSum ρ V A := by
  unfold normalizedCharacterSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have h := prod_diagonalScale d A 1 (ρ g)
  simp only [Perm.one_apply] at h
  rw [h, mul_left_comm]

/-- A character bound established for all unit-diagonal PSD matrices extends
to every PSD matrix satisfying the same classical two-block inequality. -/
theorem norm_characterSum_of_correlation (ρ : G →* Perm ι) (V : FDRep ℂ G)
    (hcor : ∀ B : Matrix ι ι ℂ, B.PosSemidef → (∀ i, B i i = 1) → PrincipalSplitBound B →
      ‖normalizedCharacterSum ρ V B‖ ≤ B.permanent.re)
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hSplit : PrincipalSplitBound A) :
    ‖normalizedCharacterSum ρ V A‖ ≤ A.permanent.re := by
  classical
  by_cases hpos : ∀ i, 0 < (A i i).re
  · let d := fun i => (Real.sqrt (A i i).re)⁻¹
    have hd (i : ι) : 0 < d i := inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))
    have hunit (i : ι) : diagonalScale d A i i = 1 :=
      diagonalScale_inv_sqrt_diag A hA.isHermitian (hpos i)
    have h := hcor (diagonalScale d A) (diagonalScale_posSemidef d A hA) hunit
      (principalSplitBound_diagonalScale d A hSplit)
    have hfac : 0 < (∏ i, d i) ^ 2 := pow_pos (Finset.prod_pos fun i _ => hd i) 2
    rw [normalizedCharacterSum_diagonalScale, norm_mul, Complex.norm_of_nonneg hfac.le,
      permanent_diagonalScale, Complex.re_ofReal_mul] at h
    exact le_of_mul_le_mul_left h hfac
  · push_neg at hpos
    obtain ⟨i, hi⟩ := hpos
    obtain ⟨hrow, hcol⟩ := zero_row_column_of_diag_re_zero A hA i
      (le_antisymm hi (diag_re_nonneg A hA i))
    have hp (σ : Perm ι) : (∏ j, A (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hcol (σ i))
    have hm (g : G) : (∏ j, A j (ρ g j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hrow (ρ g i))
    simp [normalizedCharacterSum, Matrix.permanent, hp, hm]

end PDMatchingMatrix

#print axioms PDMatchingMatrix.diagonalScale_posSemidef
#print axioms PDMatchingMatrix.permanent_diagonalScale
#print axioms PDMatchingMatrix.principalSplitBound_diagonalScale
#print axioms PDMatchingMatrix.normalizedCharacterSum_diagonalScale
#print axioms PDMatchingMatrix.norm_characterSum_of_correlation

