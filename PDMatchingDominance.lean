import PDMatchingPointwise
import PDMatchingNormalization

/-! # From a pointwise estimate to a normalized character inequality -/

open scoped BigOperators ComplexOrder
open Equiv PDMatchingMatrix

namespace UniversalMatching

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A nonidentity element of a faithful action moves at least two points. -/
theorem blockMultiplier_gt_one {σ : Perm α} (hσ : σ ≠ 1) : 1 < blockMultiplier σ := by
  have h := support_le_blockMultiplier σ
  have hn := σ.two_le_card_support_of_ne_one hσ
  omega

omit [Group G] [Fintype G] [DecidableEq G] in
/-- The summation step also applies to a product of nonidentical block factors. -/
private theorem sum_bound_of_reciprocals (s : Finset G) (p : ℝ) (hp : 1 ≤ p) (v d : G → ℝ)
    (hsingle : ∀ g ∈ s, v g ≤ (p - 1) / d g)
    (hsum : (∑ g ∈ s, 1 / d g) ≤ 1) : 1 + ∑ g ∈ s, v g ≤ p := by
  have hsplit : (∑ g ∈ s, (p - 1) / d g) = (p - 1) * ∑ g ∈ s, 1 / d g := by
    simp only [Finset.mul_sum, mul_one_div]
  have h := (Finset.sum_le_sum hsingle).trans_eq hsplit
  have hscale := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hp)
  linarith only [h, hscale]

/-- The original pair-matching criterion, applied to an actual positive semidefinite
complex matrix and the character of an actual representation. -/
theorem dominance_of_matching_sum (ρ : G →* Perm α) (hfaith : Function.Injective ρ)
    (V : FDRep ℂ G) (hV : 0 < Module.finrank ℂ V) (hsum : reciprocalSum ρ ≤ 1)
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (hL : PrincipalSplitBound A) :
    ‖normalizedCharacterSum ρ V A‖ ≤ A.permanent.re := by
  apply norm_characterSum_of_correlation ρ V _ A hA hL
  intro B hB hd hsplit
  apply norm_characterSum_le_of_monomials ρ V hV B hd
  have hone : 1 ≤ B.permanent.re := by
    simpa using one_le_principalPermanent B hd hsplit Finset.univ
  apply universal_matching_sum_criterion _ hone _ (fun g => cycleMatchingNumber (ρ g)) _ hsum
  intro g hg
  have hn : ρ g ≠ 1 := fun he => (Finset.mem_erase.mp hg).1 (hfaith (he.trans (map_one ρ).symm))
  exact single_permutation_bound B hB hd (liebMatchingBound_of_principalSplit B hB.isHermitian hd hsplit) (ρ g) hn

/-- A pointwise mixed-block estimate yields dominance for any action passing its reciprocal test. -/
theorem dominance_of_block_estimates (ρ : G →* Perm α) (hfaith : Function.Injective ρ)
    (V : FDRep ℂ G) (hV : 0 < Module.finrank ℂ V) (hsum : blockReciprocalSum ρ ≤ 1)
    (hpoint : ∀ (B : Matrix α α ℂ), B.PosSemidef → (∀ i, B i i = 1) → PrincipalSplitBound B →
      ∀ σ : Perm α, 1 + ((blockMultiplier σ : ℝ) - 1) * ‖∏ i, B i (σ i)‖ ≤ B.permanent.re)
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (hL : PrincipalSplitBound A) :
    ‖normalizedCharacterSum ρ V A‖ ≤ A.permanent.re := by
  apply norm_characterSum_of_correlation ρ V _ A hA hL
  intro B hB hd hsplit
  apply norm_characterSum_le_of_monomials ρ V hV B hd
  have hone : 1 ≤ B.permanent.re := by
    simpa using one_le_principalPermanent B hd hsplit Finset.univ
  apply sum_bound_of_reciprocals _ _ hone _ (fun g => (blockMultiplier (ρ g) : ℝ) - 1) _ hsum
  intro g hg
  have hn : ρ g ≠ 1 := fun he => (Finset.mem_erase.mp hg).1 (hfaith (he.trans (map_one ρ).symm))
  have hden : (0 : ℝ) < (blockMultiplier (ρ g) : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast blockMultiplier_gt_one hn)
  rw [le_div_iff₀ hden]
  linarith only [hpoint B hB hd hsplit (ρ g)]

end UniversalMatching

