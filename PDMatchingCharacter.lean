import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Tactic

/-! # Character estimates for the matching-sum criterion -/

noncomputable section

open scoped BigOperators

namespace UniversalMatching

private theorem norm_trace_of_pow_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {k : ℕ} (hk : k ≠ 0) (hM : M ^ k = 1) :
    ‖M.trace‖ ≤ Fintype.card ι := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · simp [Matrix.trace]
  have hunit (z : ℂ) (hz : z ∈ M.charpoly.roots) : ‖z‖ = 1 := by
    have he := Polynomial.isRoot_of_mem_roots hz
    change M.charpoly.eval z = 0 at he
    rw [Matrix.charpoly, Matrix.eval_det, Matrix.matPolyEquiv_charmatrix] at he
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
    have hspec : z ∈ spectrum ℂ M := by
      apply spectrum.mem_iff.mpr
      intro h
      exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero he
    have hp : z ^ k ∈ spectrum ℂ (M ^ k) :=
      spectrum.pow_image_subset M k ⟨z, hspec, rfl⟩
    rw [hM, spectrum.one_eq] at hp
    exact Complex.norm_eq_one_of_pow_eq_one (Set.mem_singleton_iff.mp hp) hk
  have hcard : M.charpoly.roots.card = Fintype.card ι := by
    simpa using (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits M.charpoly)).symm
  rw [M.trace_eq_sum_roots_charpoly]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_congr (s := M.charpoly.roots) rfl hunit]
  simp [hcard]

/-- A finite group acts with roots of unity as eigenvalues. -/
theorem norm_character_le_degree {G : Type} [Group G] [Finite G]
    (V : FDRep ℂ G) (g : G) : ‖V.character g‖ ≤ Module.finrank ℂ V := by
  classical
  let b := Module.finBasis ℂ V
  let M := LinearMap.toMatrixAlgEquiv b (V.ρ g)
  have hpow : M ^ orderOf g = 1 := by
    dsimp only [M]
    rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  rw [FDRep.character, LinearMap.trace_eq_matrix_trace ℂ b]
  simpa [M] using norm_trace_of_pow_eq_one M (orderOf_pos g).ne' hpow

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {α : Type*} [Fintype α]

/-- The ordinary normalized generalized matrix function for a finite permutation action. -/
noncomputable def normalizedCharacterSum (ρ : G →* Equiv.Perm α) (V : FDRep ℂ G)
    (A : Matrix α α ℂ) : ℂ :=
  ∑ g : G, (V.character g / V.character 1) * ∏ i, A i (ρ g i)

/-- Transfer a bound on the sum of the absolute permutation monomials to every character. -/
theorem norm_characterSum_le_of_monomials (ρ : G →* Equiv.Perm α) (V : FDRep ℂ G)
    (hd : 0 < Module.finrank ℂ V) (A : Matrix α α ℂ) (hdiag : ∀ i, A i i = 1)
    {B : ℝ} (hsum : 1 + ∑ g ∈ Finset.univ.erase (1 : G), ‖∏ i, A i (ρ g i)‖ ≤ B) :
    ‖normalizedCharacterSum ρ V A‖ ≤ B := by
  classical
  have hdeg : 0 < (Module.finrank ℂ V : ℝ) := by exact_mod_cast hd
  have hχ (g : G) : ‖V.character g / V.character 1‖ ≤ 1 := by
    rw [norm_div, FDRep.char_one, Complex.norm_natCast, div_le_one hdeg]
    exact norm_character_le_degree V g
  calc
    ‖normalizedCharacterSum ρ V A‖ ≤
        ∑ g : G, ‖(V.character g / V.character 1) * ∏ i, A i (ρ g i)‖ := norm_sum_le _ _
    _ ≤ ∑ g : G, ‖∏ i, A i (ρ g i)‖ := by
      apply Finset.sum_le_sum
      intro g _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ g)
    _ = 1 + ∑ g ∈ Finset.univ.erase (1 : G), ‖∏ i, A i (ρ g i)‖ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
      simp [hdiag]
    _ ≤ B := hsum

end UniversalMatching

