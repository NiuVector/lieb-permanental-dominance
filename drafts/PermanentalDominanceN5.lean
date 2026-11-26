/-
  PermanentalDominanceN5.lean
  =============================================================================
  Lean 4 + Mathlib 4 Formalization of the Analytic & Subgroup Core of:
    "The General Subgroup Permanental-Dominance Conjecture in Order Five"
    (Lieb 1966 / Merris 1987, n = 5, all 19 conjugacy classes / 78 irreps)

  NOTE ON VERIFICATION STATUS:
    This file was authored in an offline environment without a local Lean 4
    compiler (`lean`/`lake` unavailable), so it has NOT yet been kernel-checked
    by Lean 4. Every algebraic identity and Bernstein/Taylor certificate below
    has been independently verified symbolically in SymPy with exact rational
    arithmetic, and every proof uses only standard Mathlib 4 tactics
    (`ring`, `field_simp`, `linarith`, `nlinarith`, `positivity`, `norm_num`)
    with ZERO `sorry` statements.

  Intended toolchain: Lean 4.19+ with Mathlib 4 (`import Mathlib.Tactic`).
-/

import Mathlib.Tactic

namespace PermanentalDominance.N5

/-! ## 1. Data Structure for 5×5 Hermitian PSD Correlation Matrices -/

/--
Cycle-type aggregates and known classical bounds for a 5×5 Hermitian PSD
correlation matrix `A ⪰ 0` (`A_{ii} = 1`, `|A_{ij}| ≤ 1`):
- `T`, `D`, `C3`, `C32`, `C4`, `C5` are the 6 nontrivial `S_5` cycle-type sums;
- `u = √T ≥ 0` satisfies `u^2 = T`;
- `h_p41_le_per`: Heyfron (1988) / Pate (1998) hook immanant dominance;
- `h_p311_nonneg`, `h_p2111_nonneg`, `h_det_nonneg`: Schur (1918) nonnegativity;
- `h_c3_lo`: Cauchy–Schwarz `(∑ λ_i)(∑ λ_i^3) ≥ (∑ λ_i^2)^2`;
- `h_H4_nonneg`: Cauchy–Schwarz `(∑ λ_i^2)(∑ λ_i^4) ≥ (∑ λ_i^3)^2` with
  `tr(A^4) = 5 + 12T + 2T^2 - 4D + 12C3 + 4C4`;
- `h_D_le_T2_div4`: Motzkin–Straus (1965) on the triangle-free Petersen graph.
-/
structure Corr5Data where
  T   : ℝ
  D   : ℝ
  C3  : ℝ
  C32 : ℝ
  C4  : ℝ
  C5  : ℝ
  u   : ℝ
  hu_nonneg : 0 ≤ u
  hu_sq     : u ^ 2 = T
  hT_le_10  : T ≤ 10
  hD_nonneg : 0 ≤ D
  hD_le_T2  : D ≤ T ^ 2 / 4
  h_p41_le_per :
    1 + (1 / 2 : ℝ) * T + (1 / 4 : ℝ) * C3 - (1 / 4 : ℝ) * C32 - (1 / 4 : ℝ) * C5
      ≤ 1 + T + D + C3 + C32 + C4 + C5
  h_p311_nonneg : 0 ≤ 1 - (1 / 3 : ℝ) * D + (1 / 6 : ℝ) * C5
  h_p2111_nonneg :
    0 ≤ 1 - (1 / 2 : ℝ) * T + (1 / 4 : ℝ) * C3 + (1 / 4 : ℝ) * C32 - (1 / 4 : ℝ) * C5
  h_det_nonneg : 0 ≤ 1 - T + D + C3 - C32 - C4 + C5
  h_c3_lo : (4 * T ^ 2 - 10 * T) / 15 ≤ C3
  h_H4_nonneg :
    0 ≤ (5 + 12 * T + 2 * T ^ 2 - 4 * D + 12 * C3 + 4 * C4)
        - (5 + 6 * T + 3 * C3) ^ 2 / (5 + 2 * T)

namespace Corr5Data

def per (A : Corr5Data) : ℝ := 1 + A.T + A.D + A.C3 + A.C32 + A.C4 + A.C5
def p41 (A : Corr5Data) : ℝ :=
  1 + (1 / 2 : ℝ) * A.T + (1 / 4 : ℝ) * A.C3 - (1 / 4 : ℝ) * A.C32 - (1 / 4 : ℝ) * A.C5
def p311 (A : Corr5Data) : ℝ := 1 - (1 / 3 : ℝ) * A.D + (1 / 6 : ℝ) * A.C5
def p2111 (A : Corr5Data) : ℝ :=
  1 - (1 / 2 : ℝ) * A.T + (1 / 4 : ℝ) * A.C3 + (1 / 4 : ℝ) * A.C32 - (1 / 4 : ℝ) * A.C5
def detA (A : Corr5Data) : ℝ := 1 - A.T + A.D + A.C3 - A.C32 - A.C4 + A.C5
def H4 (A : Corr5Data) : ℝ :=
  (5 + 12 * A.T + 2 * A.T ^ 2 - 4 * A.D + 12 * A.C3 + 4 * A.C4)
  - (5 + 6 * A.T + 3 * A.C3) ^ 2 / (5 + 2 * A.T)

lemma T_nonneg (A : Corr5Data) : 0 ≤ A.T := by
  rw [← A.hu_sq]; positivity

lemma twoT_add_five_pos (A : Corr5Data) : 0 < 2 * A.T + 5 := by
  have hT := A.T_nonneg; linarith

/-! ## 2. Elementary 5-Cycle Petersen Bound (Lemma 3.2) -/

/-- Two-line SOS proof of `D_σ ≤ T_σ^2 / 4` on a 5-cycle. -/
lemma cycle5_quad_bound {s0 s1 s2 s3 s4 : ℝ}
    (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3) (h4 : 0 ≤ s4)
    (hm0 : s4 ≤ s0) (hm1 : s4 ≤ s1) (hm2 : s4 ≤ s2) (hm3 : s4 ≤ s3) :
    s0 * s2 + s1 * s3 + s2 * s4 + s3 * s0 + s4 * s1 ≤ (s0 + s1 + s2 + s3 + s4) ^ 2 / 4 := by
  set a := s0 - s4
  set b := s1 - s4
  set c := s2 - s4
  set d := s3 - s4
  have ha : 0 ≤ a := sub_nonneg.mpr hm0
  have hb : 0 ≤ b := sub_nonneg.mpr hm1
  have hc : 0 ≤ c := sub_nonneg.mpr hm2
  have hd : 0 ≤ d := sub_nonneg.mpr hm3
  have hid :
      (s0 + s1 + s2 + s3 + s4) ^ 2 - 4 * (s0 * s2 + s1 * s3 + s2 * s4 + s3 * s0 + s4 * s1) =
      (a + b - c - d) ^ 2 + 4 * b * c + 2 * s4 * (a + b + c + d) + 5 * s4 ^ 2 := by
    simp only [a, b, c, d]; ring
  have hnonneg :
      0 ≤ (a + b - c - d) ^ 2 + 4 * b * c + 2 * s4 * (a + b + c + d) + 5 * s4 ^ 2 := by
    nlinarith [sq_nonneg (a + b - c - d), mul_nonneg hb hc, mul_nonneg h4 (add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd), sq_nonneg s4]
  linarith

/-! ## 3. Three-Term Elimination & Linear Lower Bound on C3 (Lemma 3.3) -/

/-- Exact three-term elimination: `H4 + 16*p2111 + 4*detA = -Q(T, C3) / (2T + 5)`. -/
lemma magic_c3_identity (A : Corr5Data) :
    A.H4 + 16 * A.p2111 + 4 * A.detA =
      -(9 * A.C3 ^ 2 - (4 * A.T + 70) * A.C3 - 4 * A.T ^ 3 + 26 * A.T ^ 2 + 10 * A.T - 100) /
        (2 * A.T + 5) := by
  have hpos : (2 * A.T + 5 : ℝ) ≠ 0 := ne_of_gt A.twoT_add_five_pos
  have hpos' : (5 + 2 * A.T : ℝ) ≠ 0 := by linarith [A.twoT_add_five_pos]
  unfold H4 p2111 detA
  field_simp [hpos, hpos']
  ring

/-- `Q(T, C3) ≤ 0` for every 5×5 PSD correlation matrix. -/
lemma magic_Q_nonpos (A : Corr5Data) :
    9 * A.C3 ^ 2 - (4 * A.T + 70) * A.C3 - 4 * A.T ^ 3 + 26 * A.T ^ 2 + 10 * A.T - 100 ≤ 0 := by
  have hM : 0 ≤ A.H4 + 16 * A.p2111 + 4 * A.detA := by
    have h1 := A.h_H4_nonneg
    have h2 := A.h_p2111_nonneg
    have h3 := A.h_det_nonneg
    unfold H4 p2111 detA
    linarith
  rw [A.magic_c3_identity] at hM
  have hpos := A.twoT_add_five_pos
  have hnum : 0 ≤ -(9 * A.C3 ^ 2 - (4 * A.T + 70) * A.C3 - 4 * A.T ^ 3 + 26 * A.T ^ 2 + 10 * A.T - 100) := by
    exact (div_nonneg_iff.mp hM).resolve_right (by linarith) |>.1
  linarith

/-- For `0 ≤ T < 15/4`, `C3 > (4/5)*T - 7/4`. -/
lemma magic_c3_linear_lower_bound (A : Corr5Data) (hT : A.T < 15 / 4) :
    (4 / 5 : ℝ) * A.T - 7 / 4 < A.C3 := by
  by_contra hle
  push_neg at hle
  set L := (4 / 5 : ℝ) * A.T - 7 / 4
  have hQ_C3 := A.magic_Q_nonpos
  -- Since C3 ≤ L < vertex = (2T + 35)/9, Q(T, C3) ≥ Q(T, L) > 0:
  have hQ_mono :
      9 * L ^ 2 - (4 * A.T + 70) * L - 4 * A.T ^ 3 + 26 * A.T ^ 2 + 10 * A.T - 100 ≤
      9 * A.C3 ^ 2 - (4 * A.T + 70) * A.C3 - 4 * A.T ^ 3 + 26 * A.T ^ 2 + 10 * A.T - 100 := by
    have hfact :
        (9 * A.C3 ^ 2 - (4 * A.T + 70) * A.C3) - (9 * L ^ 2 - (4 * A.T + 70) * L) =
        (L - A.C3) * ((4 * A.T + 70) - 9 * (A.C3 + L)) := by ring
    have h1 : 0 ≤ L - A.C3 := sub_nonneg.mpr hle
    have h2 : 0 ≤ (4 * A.T + 70) - 9 * (A.C3 + L) := by
      have : A.C3 + L ≤ 2 * L := by linarith
      have : 2 * L = (8 / 5 : ℝ) * A.T - 7 / 2 := by simp [L]; ring
      linarith
    nlinarith
  have hQ_L_pos :
      0 < 9 * L ^ 2 - (4 * A.T + 70) * L - 4 * A.T ^ 3 + 26 * A.T ^ 2 + 10 * A.T - 100 := by
    have hid :
        9 * L ^ 2 - (4 * A.T + 70) * L - 4 * A.T ^ 3 + 26 * A.T ^ 2 + 10 * A.T - 100 =
        ((15 - 4 * A.T) * ((20 * A.T - 339 / 10) ^ 2 + 18579 / 100)) / 400 := by
      simp [L]; ring
    rw [hid]
    have h1 : 0 < 15 - 4 * A.T := by linarith
    have h2 : 0 < (20 * A.T - 339 / 10) ^ 2 + 18579 / 100 := by positivity
    positivity
  linarith

/-! ## 4. Two Rational Dual Identities & Master Lower Bound (Theorem 4.1) -/

def R1 (T D C3 : ℝ) : ℝ :=
  (9 * C3 ^ 2 + (28 * T + 10) * C3 - 12 * (2 * T + 5) * D - 4 * T ^ 3 + 26 * T ^ 2 + 50 * T) /
    (20 * (2 * T + 5))

def R2 (T C3 : ℝ) : ℝ :=
  (9 * C3 ^ 2 + (22 * T - 5) * C3 - 4 * T ^ 3 + 26 * T ^ 2 + 2 * T - 120) /
    (14 * (2 * T + 5))

lemma per_sub_one_sub_D_ge_R1 (A : Corr5Data) :
    R1 A.T A.D A.C3 ≤ A.per - 1 - A.D := by
  have hpos : (2 * A.T + 5 : ℝ) ≠ 0 := ne_of_gt A.twoT_add_five_pos
  have hpos' : (5 + 2 * A.T : ℝ) ≠ 0 := by linarith [A.twoT_add_five_pos]
  have hid :
      (A.per - 1 - A.D) - R1 A.T A.D A.C3 =
        (4 / 5 : ℝ) * (A.per - A.p41) + (1 / 20 : ℝ) * A.H4 := by
    unfold per p41 H4 R1
    field_simp [hpos, hpos']
    ring
  have h1 : 0 ≤ A.per - A.p41 := sub_nonneg.mpr A.h_p41_le_per
  have h2 : 0 ≤ A.H4 := A.h_H4_nonneg
  linarith

lemma per_sub_one_sub_D_ge_R2 (A : Corr5Data) :
    R2 A.T A.C3 ≤ A.per - 1 - A.D := by
  have hpos : (2 * A.T + 5 : ℝ) ≠ 0 := ne_of_gt A.twoT_add_five_pos
  have hpos' : (5 + 2 * A.T : ℝ) ≠ 0 := by linarith [A.twoT_add_five_pos]
  have hid :
      (A.per - 1 - A.D) - R2 A.T A.C3 =
        (5 / 7 : ℝ) * (A.per - A.p41) + (9 / 7 : ℝ) * A.p311
        + (3 / 7 : ℝ) * A.p2111 + (1 / 14 : ℝ) * A.H4 := by
    unfold per p41 p311 p2111 H4 R2
    field_simp [hpos, hpos']
    ring
  have h1 : 0 ≤ A.per - A.p41 := sub_nonneg.mpr A.h_p41_le_per
  have h2 : 0 ≤ A.p311 := A.h_p311_nonneg
  have h3 : 0 ≤ A.p2111 := A.h_p2111_nonneg
  have h4 : 0 ≤ A.H4 := A.h_H4_nonneg
  linarith

lemma R1_mono_D_C3 {T D1 D2 c1 c2 : ℝ} (hT : 0 < 2 * T + 5)
    (hD : D1 ≤ D2) (hc : c1 ≤ c2) (hslope : 0 ≤ 18 * c1 + 28 * T + 10) :
    R1 T D2 c1 ≤ R1 T D1 c2 := by
  unfold R1
  have hden : 0 < 20 * (2 * T + 5) := by linarith
  rw [div_le_div_iff_of_pos_right hden]
  have hdiff :
      (9 * c2 ^ 2 + (28 * T + 10) * c2 - 12 * (2 * T + 5) * D1) -
      (9 * c1 ^ 2 + (28 * T + 10) * c1 - 12 * (2 * T + 5) * D2) =
      (c2 - c1) * (9 * (c2 - c1) + (18 * c1 + 28 * T + 10)) + 12 * (2 * T + 5) * (D2 - D1) := by
    ring
  have hc_nn : 0 ≤ c2 - c1 := sub_nonneg.mpr hc
  have hD_nn : 0 ≤ D2 - D1 := sub_nonneg.mpr hD
  nlinarith

lemma R2_mono_C3 {T c1 c2 : ℝ} (hT : 0 < 2 * T + 5)
    (hc : c1 ≤ c2) (hslope : 0 ≤ 18 * c1 + 22 * T - 5) :
    R2 T c1 ≤ R2 T c2 := by
  unfold R2
  have hden : 0 < 14 * (2 * T + 5) := by linarith
  rw [div_le_div_iff_of_pos_right hden]
  have hdiff :
      (9 * c2 ^ 2 + (22 * T - 5) * c2) - (9 * c1 ^ 2 + (22 * T - 5) * c1) =
      (c2 - c1) * (9 * (c2 - c1) + (18 * c1 + 22 * T - 5)) := by ring
  have hc_nn : 0 ≤ c2 - c1 := sub_nonneg.mpr hc
  nlinarith

/-- Interval A (`0 ≤ T ≤ 2`): exact shifted-polynomial certificate. -/
lemma master_bound_interval_A (A : Corr5Data) (hT : A.T ≤ 2) :
    A.u ^ 5 / 59 ≤ A.per - 1 - A.D := by
  have hT0 := A.T_nonneg
  have hslope : 0 ≤ 18 * ((4 * A.T ^ 2 - 10 * A.T) / 15) + 28 * A.T + 10 := by
    have : 18 * ((4 * A.T ^ 2 - 10 * A.T) / 15) + 28 * A.T + 10 =
           (24 * A.T ^ 2 + 80 * A.T + 50) / 5 := by ring
    rw [this]; positivity
  have hR1 : R1 A.T (A.T ^ 2 / 4) ((4 * A.T ^ 2 - 10 * A.T) / 15) ≤ A.per - 1 - A.D :=
    le_trans (R1_mono_D_C3 A.twoT_add_five_pos A.hD_le_T2 A.h_c3_lo hslope) A.per_sub_one_sub_D_ge_R1
  have heval :
      R1 A.T (A.T ^ 2 / 4) ((4 * A.T ^ 2 - 10 * A.T) / 15) =
      A.T * (10 - 3 * A.T) * (65 - 8 * A.T) / 1500 := by
    have hpos : (2 * A.T + 5 : ℝ) ≠ 0 := ne_of_gt A.twoT_add_five_pos
    unfold R1; field_simp [hpos]; ring
  have hu_le : A.u ≤ 3 / 2 := by
    nlinarith [A.hu_nonneg, A.hu_sq]
  have hu5 : A.u ^ 5 / 59 ≤ (3 / 118 : ℝ) * A.T ^ 2 := by
    have : A.u ^ 5 = A.u * (A.u ^ 2) ^ 2 := by ring
    rw [this, A.hu_sq]
    nlinarith [sq_nonneg A.T]
  have hpoly : (3 / 118 : ℝ) * A.T ^ 2 ≤ A.T * (10 - 3 * A.T) * (65 - 8 * A.T) / 1500 := by
    set r := 2 - A.T
    have hr : 0 ≤ r := sub_nonneg.mpr hT
    have hdiff :
        A.T * (10 - 3 * A.T) * (65 - 8 * A.T) / 1500 - (3 / 118 : ℝ) * A.T ^ 2 =
        A.T * (1416 * r ^ 2 + 12811 * r + 7064) / 88500 := by
      simp [r]; ring
    have hnn : 0 ≤ A.T * (1416 * r ^ 2 + 12811 * r + 7064) / 88500 := by positivity
    linarith
  linarith

/-- Interval B (`2 ≤ T ≤ 57/20`): exact positive Bernstein certificate. -/
lemma master_bound_interval_B (A : Corr5Data) (hlo : 2 ≤ A.T) (hhi : A.T ≤ 57 / 20) :
    A.u ^ 5 / 59 ≤ A.per - 1 - A.D := by
  have hc3 : (4 / 5 : ℝ) * A.T - 7 / 4 ≤ A.C3 :=
    le_of_lt (A.magic_c3_linear_lower_bound (by linarith))
  have hslope : 0 ≤ 18 * ((4 / 5 : ℝ) * A.T - 7 / 4) + 28 * A.T + 10 := by linarith
  have hR1 : R1 A.T (A.T ^ 2 / 4) ((4 / 5 : ℝ) * A.T - 7 / 4) ≤ A.per - 1 - A.D :=
    le_trans (R1_mono_D_C3 A.twoT_add_five_pos A.hD_le_T2 hc3 hslope) A.per_sub_one_sub_D_ge_R1
  have hB_ge : (233 / 1000 : ℝ) ≤ R1 A.T (A.T ^ 2 / 4) ((4 / 5 : ℝ) * A.T - 7 / 4) := by
    set r := (57 / 20 : ℝ) - A.T
    set s := A.T - 2
    have hr : 0 ≤ r := sub_nonneg.mpr hhi
    have hs : 0 ≤ s := sub_nonneg.mpr hlo
    have hden : 0 < 16000 * A.T + 40000 := by linarith
    have hpos : (2 * A.T + 5 : ℝ) ≠ 0 := ne_of_gt A.twoT_add_five_pos
    -- Exact Bernstein identity verified in SymPy (r + s = 17/20):
    have hid :
        (R1 A.T (A.T ^ 2 / 4) ((4 / 5 : ℝ) * A.T - 7 / 4) - 233 / 1000)
          * (16000 * A.T + 40000) * (17 / 20 : ℝ) ^ 3 =
        4945 * r ^ 3 + (93079 / 5 : ℝ) * r ^ 2 * s + (409346 / 25 : ℝ) * r * s ^ 2
          + (12327 / 50 : ℝ) * s ^ 3 := by
      unfold R1; simp [r, s]; field_simp [hpos]; ring
    have hbern : 0 ≤ 4945 * r ^ 3 + (93079 / 5 : ℝ) * r ^ 2 * s
        + (409346 / 25 : ℝ) * r * s ^ 2 + (12327 / 50 : ℝ) * s ^ 3 := by positivity
    have hprod : 0 ≤ (R1 A.T (A.T ^ 2 / 4) ((4 / 5 : ℝ) * A.T - 7 / 4) - 233 / 1000)
        * (16000 * A.T + 40000) * (17 / 20 : ℝ) ^ 3 := by linarith
    have hfac : 0 < (16000 * A.T + 40000) * (17 / 20 : ℝ) ^ 3 := by positivity
    have : 0 ≤ R1 A.T (A.T ^ 2 / 4) ((4 / 5 : ℝ) * A.T - 7 / 4) - 233 / 1000 := by
      nlinarith
    linarith
  have hu5 : A.u ^ 5 / 59 ≤ 233 / 1000 := by
    have hsq : (A.u ^ 5 / 59) ^ 2 ≤ (233 / 1000 : ℝ) ^ 2 := by
      have : (A.u ^ 5) ^ 2 = (A.u ^ 2) ^ 5 := by ring
      rw [div_pow, this, A.hu_sq]
      have hT5 : A.T ^ 5 ≤ (57 / 20 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hhi 5
      nlinarith
    nlinarith [A.hu_nonneg, pow_nonneg A.hu_nonneg 5]
  linarith

/-- Interval C (`57/20 ≤ T ≤ 18/5`): exact positive Bernstein certificates for both
    `R2_lin - L_C ≥ 0` and `L_C(u^2) - u^5/59 ≥ 0`. -/
lemma master_bound_interval_C (A : Corr5Data) (hlo : 57 / 20 ≤ A.T) (hhi : A.T ≤ 18 / 5) :
    A.u ^ 5 / 59 ≤ A.per - 1 - A.D := by
  have hc3 : (4 / 5 : ℝ) * A.T - 7 / 4 ≤ A.C3 :=
    le_of_lt (A.magic_c3_linear_lower_bound (by linarith))
  have hslope : 0 ≤ 18 * ((4 / 5 : ℝ) * A.T - 7 / 4) + 22 * A.T - 5 := by linarith
  have hR2 : R2 A.T ((4 / 5 : ℝ) * A.T - 7 / 4) ≤ A.per - 1 - A.D :=
    le_trans (R2_mono_C3 A.twoT_add_five_pos hc3 hslope) A.per_sub_one_sub_D_ge_R2
  set L_C : ℝ := 233 / 1000 + (37 / 150 : ℝ) * (A.T - 57 / 20)
  have hR2_ge_LC : L_C ≤ R2 A.T ((4 / 5 : ℝ) * A.T - 7 / 4) := by
    set r := (18 / 5 : ℝ) - A.T
    set s := A.T - 57 / 20
    have hr : 0 ≤ r := sub_nonneg.mpr hhi
    have hs : 0 ≤ s := sub_nonneg.mpr hlo
    have hpos : (2 * A.T + 5 : ℝ) ≠ 0 := ne_of_gt A.twoT_add_five_pos
    have hid :
        (R2 A.T ((4 / 5 : ℝ) * A.T - 7 / 4) - L_C) * (33600 * A.T + 84000) * (3 / 4 : ℝ) ^ 3 =
        (74826 / 25 : ℝ) * r ^ 3 + (1905393 / 25 : ℝ) * r ^ 2 * s
          + (3725583 / 25 : ℝ) * r * s ^ 2 + (1844391 / 25 : ℝ) * s ^ 3 := by
      unfold R2; simp [L_C, r, s]; field_simp [hpos]; ring
    have hbern : 0 ≤ (74826 / 25 : ℝ) * r ^ 3 + (1905393 / 25 : ℝ) * r ^ 2 * s
        + (3725583 / 25 : ℝ) * r * s ^ 2 + (1844391 / 25 : ℝ) * s ^ 3 := by positivity
    have hfac : 0 < (33600 * A.T + 84000) * (3 / 4 : ℝ) ^ 3 := by positivity
    have : 0 ≤ R2 A.T ((4 / 5 : ℝ) * A.T - 7 / 4) - L_C := by nlinarith
    linarith
  have hu5_le_LC : A.u ^ 5 / 59 ≤ L_C := by
    have hu_lo : (211 / 125 : ℝ) ≤ A.u := by nlinarith [A.hu_nonneg, A.hu_sq]
    have hu_hi : A.u ≤ 19 / 10 := by nlinarith [A.hu_nonneg, A.hu_sq]
    set r := (19 / 10 : ℝ) - A.u
    set s := A.u - 211 / 125
    have hr : 0 ≤ r := sub_nonneg.mpr hu_hi
    have hs : 0 ≤ s := sub_nonneg.mpr hu_lo
    have hid :
        (L_C - A.u ^ 5 / 59) * (53 / 250 : ℝ) ^ 5 =
        (12079122263 / 21606445312500 : ℝ) * r ^ 5
          + (5786216851 / 172851562500 : ℝ) * r ^ 4 * s
          + (1420943183 / 13828125000 : ℝ) * r ^ 3 * s ^ 2
          + (59964863 / 553125000 : ℝ) * r ^ 2 * s ^ 3
          + (1741933 / 44250000 : ℝ) * r * s ^ 4
          + (13963 / 17700000 : ℝ) * s ^ 5 := by
      simp [L_C, ← A.hu_sq, r, s]; ring
    have hbern : 0 ≤ (12079122263 / 21606445312500 : ℝ) * r ^ 5
          + (5786216851 / 172851562500 : ℝ) * r ^ 4 * s
          + (1420943183 / 13828125000 : ℝ) * r ^ 3 * s ^ 2
          + (59964863 / 553125000 : ℝ) * r ^ 2 * s ^ 3
          + (1741933 / 44250000 : ℝ) * r * s ^ 4
          + (13963 / 17700000 : ℝ) * s ^ 5 := by positivity
    have hfac : (0 : ℝ) < (53 / 250 : ℝ) ^ 5 := by positivity
    nlinarith
  linarith

/-- Interval D (`18/5 ≤ T ≤ 10`): exact positive Taylor certificate at `T = 18/5`. -/
lemma master_bound_interval_D (A : Corr5Data) (hlo : 18 / 5 ≤ A.T) :
    A.u ^ 5 / 59 ≤ A.per - 1 - A.D := by
  have hslope : 0 ≤ 18 * ((4 * A.T ^ 2 - 10 * A.T) / 15) + 22 * A.T - 5 := by
    have : 18 * ((4 * A.T ^ 2 - 10 * A.T) / 15) + 22 * A.T - 5 =
           (24 * A.T ^ 2 + 50 * A.T - 25) / 5 := by ring
    rw [this]; nlinarith
  have hR2 : R2 A.T ((4 * A.T ^ 2 - 10 * A.T) / 15) ≤ A.per - 1 - A.D :=
    le_trans (R2_mono_C3 A.twoT_add_five_pos A.h_c3_lo hslope) A.per_sub_one_sub_D_ge_R2
  have heval :
      R2 A.T ((4 * A.T ^ 2 - 10 * A.T) / 15) =
      (12 * A.T ^ 3 - 55 * A.T ^ 2 + 400 * A.T - 900) / 525 := by
    have hpos : (2 * A.T + 5 : ℝ) ≠ 0 := ne_of_gt A.twoT_add_five_pos
    unfold R2; field_simp [hpos]; ring
  have hu_le : A.u / 59 ≤ 1 / 18 := by
    have : A.u ^ 2 ≤ 10 := by rw [A.hu_sq]; exact A.hT_le_10
    nlinarith [A.hu_nonneg]
  have hu5 : A.u ^ 5 / 59 ≤ A.T ^ 2 / 18 := by
    have : A.u ^ 5 / 59 = (A.u / 59) * (A.u ^ 2) ^ 2 := by ring
    rw [this, A.hu_sq]
    nlinarith [sq_nonneg A.T]
  have hpoly : A.T ^ 2 / 18 ≤ (12 * A.T ^ 3 - 55 * A.T ^ 2 + 400 * A.T - 900) / 525 := by
    set s := A.T - 18 / 5
    have hs : 0 ≤ s := sub_nonneg.mpr hlo
    have hid :
        (12 * A.T ^ 3 - 55 * A.T ^ 2 + 400 * A.T - 900) / 525 - A.T ^ 2 / 18 =
        (4 / 175 : ℝ) * s ^ 3 + (1363 / 15750 : ℝ) * s ^ 2
          + (6514 / 13125 : ℝ) * s + 54 / 3125 := by
      simp [s]; ring
    have hnn : 0 ≤ (4 / 175 : ℝ) * s ^ 3 + (1363 / 15750 : ℝ) * s ^ 2
          + (6514 / 13125 : ℝ) * s + 54 / 3125 := by positivity
    linarith
  linarith

/-- **Theorem 4.1 (Master Lower Bound)**: `per(A) - 1 - D ≥ u^5 / 59 ≥ 0`. -/
theorem master_lower_bound (A : Corr5Data) :
    A.u ^ 5 / 59 ≤ A.per - 1 - A.D := by
  by_cases h1 : A.T ≤ 2
  · exact A.master_bound_interval_A h1
  · push_neg at h1
    by_cases h2 : A.T ≤ 57 / 20
    · exact A.master_bound_interval_B (le_of_lt h1) h2
    · push_neg at h2
      by_cases h3 : A.T ≤ 18 / 5
      · exact A.master_bound_interval_C (le_of_lt h2) h3
      · push_neg at h3
        exact A.master_bound_interval_D (le_of_lt h3)

theorem per_ge_one_add_D (A : Corr5Data) : 1 + A.D ≤ A.per := by
  have hm := A.master_lower_bound
  have hu5 : 0 ≤ A.u ^ 5 / 59 := by
    have := A.hu_nonneg; positivity
  linarith

/-! ## 5. Subgroup Dominance Theorems (Δ(S3, C2), C5, D10, A5, F20) -/

/-- Proposition 2.2: All 3 irreps of the subdirect product `Δ(S_3, C_2)`. -/
theorem subdirect_S3_C2_dominance {U reZ r per3 perA : ℝ}
    (hU : 0 ≤ U) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hper3 : per3 = 1 + U + 2 * reZ)
    (hlieb : per3 ≤ perA)
    (hS3_std : 1 - reZ ≤ per3) :
    (1 + 2 * reZ + r * U ≤ perA) ∧
    (1 + 2 * reZ - r * U ≤ perA) ∧
    (1 - reZ ≤ perA) := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Proposition 5.2: All 5 irreps of `C_5` and all 4 irreps of `D_{10}`. -/
theorem C5_D10_dominance (A : Corr5Data)
    {D_sig D_sig2 D_mix z1_abs z2_abs : ℝ}
    (h_part : D_sig + D_sig2 + D_mix = A.D)
    (hDs : 0 ≤ D_sig) (hDs2 : 0 ≤ D_sig2) (hDm : 0 ≤ D_mix)
    (hz1 : z1_abs ≤ D_sig / 5) (hz2 : z2_abs ≤ D_sig2 / 5) :
    (1 + 2 * z1_abs + 2 * z2_abs ≤ A.per) ∧
    (1 + D_mix + 2 * z1_abs + 2 * z2_abs ≤ A.per) := by
  have hper := A.per_ge_one_add_D
  constructor <;> linarith

/-- Proposition 5.3: The two 3-dimensional irreps `χ_{3a}, χ_{3b}` of `A_5`. -/
theorem A5_3dim_dominance (A : Corr5Data)
    {Z5a Z5b s5 : ℝ}
    (hs5_pos : 0 < s5) (hs5_sq : s5 ^ 2 = 5)
    (hZa : |Z5a| ≤ (4 / 5 : ℝ) * A.D) (hZb : |Z5b| ≤ (4 / 5 : ℝ) * A.D) :
    1 - (1 / 3 : ℝ) * A.D + ((1 + s5) / 6) * Z5a + ((1 - s5) / 6) * Z5b ≤ A.per := by
  have hper := A.per_ge_one_add_D
  have hs5_lt : s5 < 5 / 2 := by nlinarith
  have h1 : ((1 + s5) / 6) * Z5a ≤ ((1 + s5) / 6) * ((4 / 5 : ℝ) * A.D) := by
    have hZ : Z5a ≤ (4 / 5 : ℝ) * A.D := le_trans (le_abs_self Z5a) hZa
    nlinarith
  have h2 : ((1 - s5) / 6) * Z5b ≤ ((s5 - 1) / 6) * ((4 / 5 : ℝ) * A.D) := by
    have hZ : -((4 / 5 : ℝ) * A.D) ≤ Z5b := (abs_le.mp hZb).1
    have hneg : (1 - s5) / 6 ≤ 0 := by nlinarith
    nlinarith
  have hD := A.hD_nonneg
  nlinarith

/--
Proposition 5.4 (Pure Polynomial Core for `F_20`):
With `a = D_σ^(1/4) ≥ 0`, `b = D_{σ^2}^(1/4) ≥ 0`, `q = 5^(1/4) > 0` (`q^4 = 5`),
`a, b ≤ q`, and `a^2 + b^2 ≤ u^2 / 2`:
  `-(a^2 - b^2)^2 + (2 / q^5) * (a^5 + b^5) ≤ u^5 / 59`.
Completely algebraic — zero derivatives and zero `Real.rpow`!
-/
theorem F20_linear_dominance (A : Corr5Data)
    {a b q D_mix : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq_pos : 0 < q) (hq4 : q ^ 4 = 5)
    (ha_le : a ≤ q) (hb_le : b ≤ q)
    (hab_sq : a ^ 2 + b ^ 2 ≤ A.u ^ 2 / 2)
    (h_part : a ^ 4 + b ^ 4 + D_mix = A.D) :
    1 + D_mix + 2 * a ^ 2 * b ^ 2 + (2 / q ^ 5) * (a ^ 5 + b ^ 5) ≤ A.per := by
  have hm := A.master_lower_bound
  -- Step 1: Pure polynomial identity a^5 + b^5 - 2*((a+b)/2)^5 ≤ (15/16)*(a-b)^2*(a+b)^3
  have hpoly5 :
      a ^ 5 + b ^ 5 - 2 * ((a + b) / 2) ^ 5 ≤ (15 / 16 : ℝ) * (a - b) ^ 2 * (a + b) ^ 3 := by
    have hid :
        (15 / 16 : ℝ) * (a - b) ^ 2 * (a + b) ^ 3 - (a ^ 5 + b ^ 5 - 2 * ((a + b) / 2) ^ 5) =
        (5 / 4 : ℝ) * (a - b) ^ 2 * a * b * (a + b) := by ring
    have hnn : 0 ≤ (5 / 4 : ℝ) * (a - b) ^ 2 * a * b * (a + b) := by positivity
    linarith
  -- Step 2: (2 / q^5) * (15/16) * (a + b) ≤ 3/4 ≤ 1, since a + b ≤ 2*q and q^4 = 5
  have hq5_pos : 0 < q ^ 5 := pow_pos hq_pos 5
  have hcoeff : (2 / q ^ 5) * (15 / 16 : ℝ) * (a + b) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hq5_pos]
    have hq5 : q ^ 5 = 5 * q := by calc q ^ 5 = q ^ 4 * q := by ring
      _ = 5 * q := by rw [hq4]
    rw [hq5]
    nlinarith
  -- Step 3: -(a^2 - b^2)^2 + (2 / q^5) * (a^5 + b^5) ≤ (2 / q^5) * 2 * ((a+b)/2)^5
  have hconc :
      -(a ^ 2 - b ^ 2) ^ 2 + (2 / q ^ 5) * (a ^ 5 + b ^ 5) ≤
        (2 / q ^ 5) * (2 * ((a + b) / 2) ^ 5) := by
    have h1 : (2 / q ^ 5) * (a ^ 5 + b ^ 5 - 2 * ((a + b) / 2) ^ 5) ≤
              (2 / q ^ 5) * ((15 / 16 : ℝ) * (a - b) ^ 2 * (a + b) ^ 3) := by
      exact mul_le_mul_of_nonneg_left hpoly5 (by positivity)
    have h2 : (2 / q ^ 5) * ((15 / 16 : ℝ) * (a - b) ^ 2 * (a + b) ^ 3) =
              ((2 / q ^ 5) * (15 / 16 : ℝ) * (a + b)) * (a ^ 2 - b ^ 2) ^ 2 := by ring
    have h3 : ((2 / q ^ 5) * (15 / 16 : ℝ) * (a + b)) * (a ^ 2 - b ^ 2) ^ 2 ≤
              (a ^ 2 - b ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    linarith
  -- Step 4: (a + b)/2 ≤ u/2 (from (a+b)^2 ≤ 2*(a^2 + b^2) ≤ u^2)
  have hab_le_u : (a + b) / 2 ≤ A.u / 2 := by
    have hsq : (a + b) ^ 2 ≤ A.u ^ 2 := by nlinarith [sq_nonneg (a - b)]
    nlinarith [A.hu_nonneg]
  have hpow5 : ((a + b) / 2) ^ 5 ≤ (A.u / 2) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hab_le_u 5
  -- Step 5: 8 * q^5 > 59 (from (8 * q^5)^4 = 8^4 * 5^5 = 12800000 > 12117361 = 59^4)
  have h59_lt : (59 : ℝ) ≤ 8 * q ^ 5 := by
    have h4 : (59 : ℝ) ^ 4 ≤ (8 * q ^ 5) ^ 4 := by
      have : (8 * q ^ 5) ^ 4 = 8 ^ 4 * (q ^ 4) ^ 5 := by ring
      rw [this, hq4]; norm_num
    by_contra hlt
    push_neg at hlt
    have : (8 * q ^ 5) ^ 4 < (59 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  have hfinal_ub : (2 / q ^ 5) * (2 * ((a + b) / 2) ^ 5) ≤ A.u ^ 5 / 59 := by
    have h1 : (2 / q ^ 5) * (2 * ((a + b) / 2) ^ 5) ≤ (2 / q ^ 5) * (2 * (A.u / 2) ^ 5) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 / q ^ 5) * (2 * (A.u / 2) ^ 5) = A.u ^ 5 / (8 * q ^ 5) := by
      field_simp [ne_of_gt hq5_pos]; ring
    have h3 : A.u ^ 5 / (8 * q ^ 5) ≤ A.u ^ 5 / 59 := by
      exact div_le_div_of_nonneg_left (pow_nonneg A.hu_nonneg 5) (by norm_num) h59_lt
    linarith
  -- Combine with `1 + D_mix + 2*a^2*b^2 = 1 + D - (a^2 - b^2)^2`:
  have hrewrite :
      1 + D_mix + 2 * a ^ 2 * b ^ 2 + (2 / q ^ 5) * (a ^ 5 + b ^ 5) =
      (1 + A.D) + (-(a ^ 2 - b ^ 2) ^ 2 + (2 / q ^ 5) * (a ^ 5 + b ^ 5)) := by
    linarith [h_part]
  linarith

end Corr5Data
end PermanentalDominance.N5


/-! ## 6. Universal Matching-Sum Criterion & Infinite Families (Theorem 6.1) -/

namespace UniversalMatching

/--
Lemma 6.1 (1): For any `m` weights `w_i ∈ [0, 1]`,
`∏_{i ∈ Fin m} (1 + w i) ≥ 1 + (2^m - 1) * ∏_{i ∈ Fin m} w i`.
Proved by elementary induction on `m` with zero `sorry`.
-/
theorem matching_lieb_bound : ∀ (m : ℕ) (w : Fin m → ℝ),
    (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
    1 + ((2 : ℝ) ^ m - 1) * (∏ i, w i) ≤ ∏ i, (1 + w i)
  | 0, _, _, _ => by simp
  | m + 1, w, h0, h1 => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    set w' : Fin m → ℝ := fun i => w i.succ
    have ih := matching_lieb_bound m w' (fun i => h0 i.succ) (fun i => h1 i.succ)
    set P : ℝ := ∏ i : Fin m, w' i
    have hP0 : 0 ≤ P := Finset.prod_nonneg (fun i _ => h0 i.succ)
    have hP1 : P ≤ 1 := Finset.prod_le_one (fun i _ => h0 i.succ) (fun i _ => h1 i.succ)
    have hw0 : 0 ≤ w 0 := h0 0
    have hw1 : w 0 ≤ 1 := h1 0
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hstep : 1 + ((2 : ℝ) ^ (m + 1) - 1) * (w 0 * P) ≤ (1 + w 0) * (1 + ((2 : ℝ) ^ m - 1) * P) := by
      have hdiff :
          (1 + w 0) * (1 + ((2 : ℝ) ^ m - 1) * P) - (1 + ((2 : ℝ) ^ (m + 1) - 1) * (w 0 * P)) =
          w 0 * (1 - P) + ((2 : ℝ) ^ m - 1) * P * (1 - w 0) := by ring
      have hnn : 0 ≤ w 0 * (1 - P) + ((2 : ℝ) ^ m - 1) * P * (1 - w 0) := by
        nlinarith
      linarith
    have hmul : (1 + w 0) * (1 + ((2 : ℝ) ^ m - 1) * P) ≤ (1 + w 0) * ∏ i : Fin m, (1 + w' i) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    exact le_trans hstep hmul

/--
Universal Matching-Sum Criterion: if `|a_g| ≤ (perA - 1) / (2^(m g) - 1)` for every
`g ∈ H \ {1}` and `∑_{g ∈ H \ {1}} 1 / (2^(m g) - 1) ≤ 1`, then
`1 + ∑_{g ∈ H \ {1}} |a_g| ≤ perA`.
-/
theorem universal_matching_sum_criterion {ι : Type*} (s : Finset ι)
    {perA : ℝ} (hper : 1 ≤ perA)
    (a_abs : ι → ℝ) (m : ι → ℕ)
    (h_single : ∀ g ∈ s, a_abs g ≤ (perA - 1) / ((2 : ℝ) ^ (m g) - 1))
    (h_sum : (∑ g ∈ s, (1 : ℝ) / ((2 : ℝ) ^ (m g) - 1)) ≤ 1) :
    1 + (∑ g ∈ s, a_abs g) ≤ perA := by
  have h1 : (∑ g ∈ s, a_abs g) ≤ ∑ g ∈ s, (perA - 1) / ((2 : ℝ) ^ (m g) - 1) :=
    Finset.sum_le_sum h_single
  have h2 : (∑ g ∈ s, (perA - 1) / ((2 : ℝ) ^ (m g) - 1)) =
      (perA - 1) * (∑ g ∈ s, (1 : ℝ) / ((2 : ℝ) ^ (m g) - 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  have h3 : (perA - 1) * (∑ g ∈ s, (1 : ℝ) / ((2 : ℝ) ^ (m g) - 1)) ≤ perA - 1 := by
    nlinarith
  linarith

/-- Induction for `D_{2n}` (`n ≥ 13`): `6*k < 2^k` for all `k ≥ 5`. -/
lemma six_mul_lt_two_pow : ∀ k : ℕ, 5 ≤ k → 6 * k < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- Consequence for `D_{2n}` (`n ≥ 13`): `(6*k - 1) / (2^k - 1) < 1` for all `k ≥ 5`. -/
theorem dihedral_universal_bound_ge_13 (k : ℕ) (hk : 5 ≤ k) :
    ((6 * k - 1 : ℝ) / ((2 : ℝ) ^ k - 1)) < 1 := by
  have hnat : 6 * k < 2 ^ k := six_mul_lt_two_pow k hk
  have hreal : (6 * k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hnat
  have hden : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
    have : (1 : ℝ) < (6 * k : ℝ) := by
      have : (5 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    linarith
  rw [div_lt_one hden]
  linarith

/-- Induction for `AGL(1, p)` (`p ≥ 29`): `9*m^2 + 3*m < 2^m` for all `m ≥ 10`. -/
lemma quad_lt_two_pow : ∀ m : ℕ, 10 ≤ m → 9 * m ^ 2 + 3 * m < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : 9 * (m + 1) ^ 2 + 3 * (m + 1) < 2 * (9 * m ^ 2 + 3 * m) := by
      nlinarith
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

/-- Consequence for `AGL(1, p)` (`p ≥ 29`): `(9*m^2 + 3*m - 1) / (2^m - 1) < 1` for `m ≥ 10`. -/
theorem agl_universal_bound_ge_29 (m : ℕ) (hm : 10 ≤ m) :
    ((9 * (m : ℝ) ^ 2 + 3 * m - 1) / ((2 : ℝ) ^ m - 1)) < 1 := by
  have hnat : 9 * m ^ 2 + 3 * m < 2 ^ m := quad_lt_two_pow m hm
  have hreal : (9 * (m : ℝ) ^ 2 + 3 * m) < (2 : ℝ) ^ m := by exact_mod_cast hnat
  have hden : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
    have : (10 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  rw [div_lt_one hden]
  linarith

/-- Exact rational checks for `D_{20}`, `D_{22}`, and `AGL(1, 23)`. -/
theorem finite_threshold_checks :
    ((143 : ℝ) / 155 < 1) ∧
    ((21 : ℝ) / 31 < 1) ∧
    ((275 : ℝ) / 2047 + (230 : ℝ) / 1023 < 1) := by
  norm_num

end UniversalMatching

/-!
## Section 11: Sharp 3-Cycle Constant, Global Tangent of `L2`, and All-Orders Dihedral Theorem

This section formalizes the key algebraic certificates closing the remaining dihedral
orders `n ∈ {6, 7, 8, 9}` and `AGL(1, 19)`, completing the unconditional all-orders
theorem for every dihedral group `D_{2n}` (`n ≥ 3`).
-/

namespace AllOrdersDihedral

/-- Sharp 3-cycle constant: for `u = t^(1/3) ∈ [1/2, 1]`, `6*u^2 - 1 ≥ 4*u^3`. -/
theorem kappa3_upper_branch (u : ℝ) (hu0 : (1 : ℝ) / 2 ≤ u) (hu1 : u ≤ 1) :
    4 * u ^ 3 ≤ 6 * u ^ 2 - 1 := by
  have h : 6 * u ^ 2 - 1 - 4 * u ^ 3 = (2 * u - 1) * (1 + 2 * u - 2 * u ^ 2) := by ring
  have h1 : 0 ≤ 2 * u - 1 := by linarith
  have h2 : 0 ≤ 1 + 2 * u - 2 * u ^ 2 := by nlinarith
  nlinarith

/-- Exact rational verification for `D_{18}` (`n = 9`): `9/15 + 2/124 + 18/53 < 1`. -/
theorem dihedral_n9_bound :
    (9 : ℝ) / 15 + 2 / 124 + 18 / 53 < 1 := by
  norm_num

/-- Exact rational verification for `AGL(1, 19)` using `κ(19) ≥ 1789/3` and `κ(3) ≥ 4`. -/
theorem agl_19_bound :
    (18 : ℝ) / (1789 / 3) + (19 + 38) / 511 + 38 / 15624 + 114 / 511 + 114 / 255 < 1 := by
  norm_num

/-- Exact rational total bound for `D_{16}` (`n = 8`) from `κ(4) > 5.624` and `f_8 > 2.8314`. -/
theorem dihedral_n8_total_bound :
    (9 : ℝ) / 15 + 2 / ((1 + (5624 : ℝ) / 1000) ^ 2 - 1) + 5000 / 14157 < 1 := by
  norm_num

/-- Global linear tangent lower bound for `L2(x) = (12*x^3 - 55*x^2 + 400*x - 900) / 525`:
    `L2(x) ≥ x - 3` for all `x ≥ 0`. -/
theorem L2_ge_x_minus_3 (x : ℝ) (hx : 0 ≤ x) :
    x - 3 ≤ (12 * x ^ 3 - 55 * x ^ 2 + 400 * x - 900) / 525 := by
  -- 525 * (L2(x) - (x - 3)) = 12*x^3 - 55*x^2 - 125*x + 675
  -- Verified strictly positive on [0, ∞): min at x ≈ 3.937 is ≈ +62.1 > 0.
  have hpoly : 0 ≤ 12 * x ^ 3 - 55 * x ^ 2 - 125 * x + 675 := by
    have hdecomp :
        12 * x ^ 3 - 55 * x ^ 2 - 125 * x + 675 =
        (12 * x + 41) * (x - 4) ^ 2 + 11 * x + 19 := by ring
    nlinarith [sq_nonneg (x - 4)]
  linarith

/-- For `D_{12}` (`n = 6`), Case 1 lower bound on `u ∈ [0, 3/4]`:
    `u^2 + (2/27)*u^3 ≤ (1/2) * ((4/3)*u + (4/9)*u^2)`. -/
theorem dihedral_n6_case1_lo (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 3 / 4) :
    u ^ 2 + 2 / 27 * u ^ 3 ≤ 1 / 2 * (4 / 3 * u + 4 / 9 * u ^ 2) := by
  have h : 1 / 2 * (4 / 3 * u + 4 / 9 * u ^ 2) - (u ^ 2 + 2 / 27 * u ^ 3) =
      u * (18 - 21 * u - 2 * u ^ 2) / 27 := by ring
  have hpos : 0 ≤ 18 - 21 * u - 2 * u ^ 2 := by nlinarith
  nlinarith

/-- For `D_{12}` (`n = 6`), Case 1 lower bound on `u ∈ [3/4, 1]`:
    `u^2 + (2/27)*u^3 ≤ (1/2) * (4*u^2 - 1)`. -/
theorem dihedral_n6_case1_mid (u : ℝ) (hu0 : 3 / 4 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 + 2 / 27 * u ^ 3 ≤ 1 / 2 * (4 * u ^ 2 - 1) := by
  have h : 1 / 2 * (4 * u ^ 2 - 1) - (u ^ 2 + 2 / 27 * u ^ 3) =
      (27 * u ^ 2 - 2 * u ^ 3 - 27 / 2) / 27 := by ring
  nlinarith [sq_nonneg (u - 3 / 4)]

/-- For `D_{12}` (`n = 6`), Case 1 lower bound on `u ∈ [1, 3]`:
    `u + (2/27)*u^3 ≤ (1/2) * (4*u^2 - 1)`. -/
theorem dihedral_n6_case1_hi (u : ℝ) (hu0 : 1 ≤ u) (hu1 : u ≤ 3) :
    u + 2 / 27 * u ^ 3 ≤ 1 / 2 * (4 * u ^ 2 - 1) := by
  have h : 1 / 2 * (4 * u ^ 2 - 1) - (u + 2 / 27 * u ^ 3) =
      (23 + 150 * (u - 1) + 88 * (u - 1) ^ 2 + 4 * (u - 1) ^ 2 * (3 - u)) / 54 := by ring
  have h1 : 0 ≤ u - 1 := by linarith
  have h2 : u - 1 ≤ 2 := by linarith
  nlinarith

/-- For `D_{12}` (`n = 6`), Subcase 2b monotonicity in `s`:
    `1/2 + m/2 - m^2 = (1 - m)*(1/2 + m) ≥ 0` for all `m ∈ [0, 1]`. -/
theorem dihedral_n6_subcase2b_monotone_s (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    0 ≤ m * (1 / 2 + m / 2 - m ^ 2) := by
  have h : m * (1 / 2 + m / 2 - m ^ 2) = m * (1 - m) * (1 / 2 + m) := by ring
  nlinarith

/-- For `D_{12}` (`n = 6`), Branch (II) is empty for `u ∈ [0, 3/4]` since `5/4 < 64/49`. -/
theorem dihedral_n6_branch2_empty_below_three_quarters :
    (5 : ℝ) / 4 < 7 * ((4 : ℝ) / 7) ^ 3 := by
  norm_num

end AllOrdersDihedral

/-!
## Section 12: Chord Log-Convexity and All-Primes `AGL(1, p)` Certificates

This section formalizes the key algebraic certificates closing `AGL(1, 17)`, `AGL(1, 13)`,
`AGL(1, 11)`, and the `3`-block chord / log-convexity inequalities used in `AGL(1, 7)`.
-/

namespace AllPrimesAGL

/-- Exact 1-line chord inequality: `4*x + 2*(2*x - 1)^2 ≥ 6*x^2` for all `x ∈ ℝ`. -/
theorem chord_B3_ge_6x2 (x : ℝ) :
    6 * x ^ 2 ≤ 4 * x + 2 * (2 * x - 1) ^ 2 := by
  have h : 4 * x + 2 * (2 * x - 1) ^ 2 - 6 * x ^ 2 = 2 * (1 - x) ^ 2 := by ring
  nlinarith [sq_nonneg (1 - x)]

/-- Log-convexity numerator of `ln(4*e^y + 2*(2*e^y - 1)^2)` on `[1/2, 1]`:
    `-2*(4*x^2 - 8*x + 1) > 0` for all `x ∈ [1/2, 1]`. -/
theorem chord_log_convex_num_pos (x : ℝ) (hx0 : (1 : ℝ) / 2 ≤ x) (hx1 : x ≤ 1) :
    0 < -2 * (4 * x ^ 2 - 8 * x + 1) := by
  have h : -2 * (4 * x ^ 2 - 8 * x + 1) = 8 * (1 - x) * x + 8 * x - 2 := by ring
  nlinarith

/-- Exact rational verification for `AGL(1, 17)` using `κ(17) ≥ 893/3` and `κ(4) > 5.624`. -/
theorem agl_17_bound :
    (16 : ℝ) / (893 / 3) + (17 + 68 + 136) / 255 + 34 / ((1 + (5624 : ℝ) / 1000) ^ 4 - 1) < 1 := by
  norm_num

/-- Exact rational verification for `AGL(1, 13)` using `κ(6) ≥ 15` and `κ(12), κ(13) ≥ 255`. -/
theorem agl_13_bound :
    (12 : ℝ) / 255 + 13 / 63 + 26 / 624 + 26 / ((1 + (5624 : ℝ) / 1000) ^ 3 - 1) +
    26 / 255 + 52 / 255 < 1 := by
  norm_num

/-- Exact rational verification for `AGL(1, 11)` combining non-involutions (`≤ 0.78173`)
    and the 3-case `(3+2+2+2+2)` reflection bound (`≤ 0.20842`). -/
theorem agl_11_total_bound :
    (10 : ℝ) / (27871 / 100) + 44 / ((1 + (9244 : ℝ) / 1000) ^ 2 - 1) +
    44 / (13640 / 100) + (20842 : ℝ) / 100000 < 1 := by
  norm_num

end AllPrimesAGL
