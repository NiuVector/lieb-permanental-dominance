import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open scoped ComplexOrder Matrix
open Equiv

namespace UniversalMatching

/-- The six terms of a permanent on three indices. -/
theorem permanent_fin_three {R : Type*} [CommSemiring R] (A : Matrix (Fin 3) (Fin 3) R) :
    A.permanent = A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 +
      A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
      A 0 2 * A 1 0 * A 2 1 + A 0 2 * A 1 1 * A 2 0 := by
  let s : Finset (Perm (Fin 3)) :=
    {1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1}
  have hcard : s.card = 6 := by decide
  have hs : s = Finset.univ := Finset.eq_univ_of_card s (by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact hcard)
  rw [Matrix.permanent, ← hs]
  dsimp only [s]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [Fin.prod_univ_succ, Equiv.swap_apply_def, Equiv.Perm.mul_apply,
    h01, h01.symm, h02, h02.symm, h12, h12.symm]
  ring

/-- A positive semidefinite complex matrix has determinant with nonnegative real part. -/
theorem psd_det_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ A.det.re := by
  apply (Complex.nonneg_iff.mp ?_).1
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_nonneg (fun i _ => by simpa using hA.eigenvalues_nonneg i)

/-- Every entry of a positive semidefinite complex correlation matrix has modulus at most one. -/
theorem psd_correlation_entry_le_one {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (hd : ∀ i, A i i = 1) (i j : n) : ‖A i j‖ ≤ 1 := by
  let e : Fin 2 → n := ![i,j]
  have hdet := psd_det_re_nonneg (hA.submatrix e)
  have hji : A j i = star (A i j) := (hA.isHermitian.apply j i).symm
  rw [Matrix.det_fin_two] at hdet
  change 0 ≤ (A i i * A j j - A i j * A j i).re at hdet
  rw [hd i, hd j, one_mul, hji, Complex.star_def, Complex.mul_conj,
    Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hdet
  nlinarith only [hdet, norm_nonneg (A i j)]

private theorem three_re_formulas {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.IsHermitian) (hd : ∀ i, A i i = 1) :
    A.permanent.re = 1 + (‖A 0 1‖ ^ 2 + ‖A 1 2‖ ^ 2 + ‖A 2 0‖ ^ 2) +
      2 * (A 0 1 * A 1 2 * A 2 0).re ∧
    A.det.re = 1 - (‖A 0 1‖ ^ 2 + ‖A 1 2‖ ^ 2 + ‖A 2 0‖ ^ 2) +
      2 * (A 0 1 * A 1 2 * A 2 0).re := by
  have h10 := (hA.apply 1 0).symm
  have h21 := (hA.apply 2 1).symm
  have h02 := (hA.apply 0 2).symm
  rw [permanent_fin_three, Matrix.det_fin_three, hd 0, hd 1, hd 2, h10, h21, h02]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im]
  constructor <;> ring

private theorem bounds_from_triangle {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef)
    (hd : ∀ i, A i i = 1) :
    1 + (‖A 0 1‖ ^ 2 + ‖A 1 2‖ ^ 2 + ‖A 2 0‖ ^ 2) -
      2 * (‖A 0 1‖ * ‖A 1 2‖ * ‖A 2 0‖) ≤ A.permanent.re ∧
    2 * (‖A 0 1‖ ^ 2 + ‖A 1 2‖ ^ 2 + ‖A 2 0‖ ^ 2) ≤ A.permanent.re := by
  obtain ⟨hper, hdet⟩ := three_re_formulas hA.isHermitian hd
  have hreal := (abs_le.mp (Complex.abs_re_le_norm (A 0 1 * A 1 2 * A 2 0))).1
  simp only [norm_mul] at hreal
  have hpos := psd_det_re_nonneg hA
  constructor <;> linarith only [hper, hdet, hreal, hpos]

private theorem triangle_scalar {x y z p : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h1 : 1 + (x ^ 2 + y ^ 2 + z ^ 2) - 2 * (x * y * z) ≤ p)
    (h2 : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ p) :
    1 + 4 * (x * y * z) ≤ p := by
  let S := x ^ 2 + y ^ 2 + z ^ 2
  change 1 + S - 2 * (x * y * z) ≤ p at h1
  change 2 * S ≤ p at h2
  have hxy : 2 * x * y ≤ S - z ^ 2 := by
    dsimp [S]
    nlinarith only [sq_nonneg (x - y)]
  have hxyz := mul_le_mul_of_nonneg_right hxy hz
  have hsos := mul_nonneg (sq_nonneg (z - 1 / 2)) (show 0 ≤ z + 1 by linarith only [hz])
  by_cases hS : S ≤ 3 / 4
  · have hbound : 0 ≤ S * (1 - 3 * z) + 3 * z ^ 3 := by
      by_cases hthird : z ≤ 1 / 3
      · have hS0 : 0 ≤ S := by dsimp [S]; positivity
        exact add_nonneg (mul_nonneg hS0 (by linarith only [hthird]))
          (mul_nonneg (by norm_num) (pow_nonneg hz 3))
      · have hmul := mul_le_mul_of_nonpos_right hS (show 1 - 3 * z ≤ 0 by linarith only [hthird])
        calc
          0 ≤ 3 * ((z - 1 / 2) ^ 2 * (z + 1)) := mul_nonneg (by norm_num) hsos
          _ = 3 / 4 * (1 - 3 * z) + 3 * z ^ 3 := by ring
          _ ≤ S * (1 - 3 * z) + 3 * z ^ 3 := add_le_add_right hmul _
    nlinarith only [h1, hxyz, hbound]
  · have hmul := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hS)) (sub_nonneg.mpr hz')
    have hm' := mul_le_mul_of_nonneg_left hmul (by norm_num : 0 ≤ (2 : ℝ))
    have hlarge : 0 ≤ 2 * (S * (1 - z)) + 2 * z ^ 3 - 1 := by
      calc
        0 ≤ 2 * ((z - 1 / 2) ^ 2 * (z + 1)) := mul_nonneg (by norm_num) hsos
        _ = 2 * (3 / 4 * (1 - z)) + 2 * z ^ 3 - 1 := by ring
        _ ≤ 2 * (S * (1 - z)) + 2 * z ^ 3 - 1 :=
          sub_le_sub_right (add_le_add_right hm' _) _
    nlinarith only [h2, hxyz, hlarge]

/-- A triangle block controls four times the modulus of its cycle monomial. -/
theorem permanent_ge_one_add_four_triangle {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.PosSemidef) (hd : ∀ i, A i i = 1) :
    1 + 4 * ‖A 0 1 * A 1 2 * A 2 0‖ ≤ A.permanent.re := by
  obtain ⟨h1, h2⟩ := bounds_from_triangle hA hd
  simp only [norm_mul]
  exact triangle_scalar (norm_nonneg _) (psd_correlation_entry_le_one hA hd 2 0) h1 h2

private theorem path_scalar {x y z p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : 1 + (x ^ 2 + y ^ 2 + z ^ 2) - 2 * (x * y * z) ≤ p)
    (h2 : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ p) :
    1 + 3 / 2 * (x * y) ≤ p := by
  by_cases hxy : x * y ≤ 1 / 2
  · have hmul := mul_nonneg (sub_nonneg.mpr hxy) (mul_nonneg hx hy)
    nlinarith only [h1, sq_nonneg (x - y), sq_nonneg (z - x * y), hmul]
  · nlinarith only [h2, hxy, sq_nonneg (x - y), sq_nonneg z]

/-- Two adjacent edges of a three-point block give a second uniform permanent bound. -/
theorem permanent_ge_one_add_three_halves_path {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.PosSemidef) (hd : ∀ i, A i i = 1) :
    1 + 3 / 2 * ‖A 0 1 * A 1 2‖ ≤ A.permanent.re := by
  obtain ⟨h1, h2⟩ := bounds_from_triangle hA hd
  rw [norm_mul]
  exact path_scalar (norm_nonneg _) (norm_nonneg _) h1 h2

/-- The exponent three halves distributes the two path weights across an odd cycle. -/
theorem permanent_ge_one_add_two_path_sqrt {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.PosSemidef) (hd : ∀ i, A i i = 1) :
    1 + 2 * ‖A 0 1 * A 1 2‖ * Real.sqrt ‖A 0 1 * A 1 2‖ ≤ A.permanent.re := by
  let x := ‖A 0 1‖
  let y := ‖A 1 2‖
  let z := ‖A 2 0‖
  let t := x * y
  simp only [norm_mul]
  change 1 + 2 * t * Real.sqrt t ≤ A.permanent.re
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have ht : 0 ≤ t := mul_nonneg hx hy
  have ht1 : t ≤ 1 := by
    calc
      x * y ≤ 1 * 1 := mul_le_mul (psd_correlation_entry_le_one hA hd 0 1)
        (psd_correlation_entry_le_one hA hd 1 2) hy zero_le_one
      _ = 1 := one_mul 1
  have h2t : 0 ≤ 2 * t := mul_nonneg (by norm_num) ht
  by_cases hsmall : t ≤ 1 / 2
  · have hroot : Real.sqrt t ≤ 3 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hsmall]⟩
    have hpath := permanent_ge_one_add_three_halves_path hA hd
    rw [norm_mul] at hpath
    change 1 + 3 / 2 * t ≤ A.permanent.re at hpath
    have hm := mul_le_mul_of_nonneg_left hroot h2t
    linarith only [hpath, hm]
  · have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr ht1) h2t
    have hb := (bounds_from_triangle hA hd).2
    change 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ A.permanent.re at hb
    have h4t : 4 * t ≤ A.permanent.re := by
      dsimp only [t]
      nlinarith only [hb, sq_nonneg (x - y), sq_nonneg z]
    linarith only [h4t, hm, hsmall]

/-- The three unit vectors with mutual inner products -1/2 attain the coefficient four. -/
theorem triangle_equality_example :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef ∧ (∀ i, A i i = 1) ∧
      ‖A 0 1 * A 1 2 * A 2 0‖ = 1 / 8 ∧ A.permanent.re = 3 / 2 := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![1, -(1 / 2), -(1 / 2);
    -(1 / 2), 1, -(1 / 2); -(1 / 2), -(1 / 2), 1]
  let C : Matrix (Fin 4) (Fin 3) ℂ := !![1, -(1 / 2), -(1 / 2);
    0, 1 / 2, -(1 / 2); 0, 1 / 2, -(1 / 2); 0, 1 / 2, -(1 / 2)]
  have hstar : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
  have hgram : A = Cᴴ * C := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, C, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, Complex.star_def, hstar]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · rw [hgram]
    exact Matrix.posSemidef_conjTranspose_mul_self C
  · intro i
    fin_cases i <;> rfl
  · change ‖(-(1 / 2) : ℂ) * (-(1 / 2)) * (-(1 / 2))‖ = _
    norm_num [norm_mul, norm_div]
  · rw [permanent_fin_three]
    let t : ℂ := -(1 / 2)
    change (1 * 1 * 1 + 1 * t * t + t * t * 1 + t * t * t + t * t * t + t * 1 * t).re = _
    norm_num [t, Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.div_im]

end UniversalMatching

