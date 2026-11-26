import PDMatchingWeights
import PDMatchingLiebBlocks

/-! # Combining principal-block estimates along disjoint cycles -/

open scoped BigOperators ComplexOrder
open Equiv PDMatchingMatrix

namespace UniversalMatching

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Absolute permutation monomial on the moving points. -/
noncomputable def movedMonomial (A : Matrix α α ℂ) (σ : Perm α) : ℝ :=
  ∏ i ∈ σ.support, ‖A i (σ i)‖

theorem movedMonomial_eq_norm (A : Matrix α α ℂ) (hd : ∀ i, A i i = 1) (σ : Perm α) :
    movedMonomial A σ = ‖∏ i, A i (σ i)‖ := by
  rw [Complex.norm_prod]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  simp [Perm.not_mem_support.mp hi, hd]

theorem movedMonomial_nonneg (A : Matrix α α ℂ) (σ : Perm α) : 0 ≤ movedMonomial A σ :=
  Finset.prod_nonneg (fun _ _ => norm_nonneg _)

theorem movedMonomial_le_one (A : Matrix α α ℂ) (hA : A.PosSemidef) (hd : ∀ i, A i i = 1)
    (σ : Perm α) : movedMonomial A σ ≤ 1 :=
  Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => norm_entry_le_one A hA hd i _)

theorem movedMonomial_mul (A : Matrix α α ℂ) {σ τ : Perm α} (h : σ.Disjoint τ) :
    movedMonomial A (σ * τ) = movedMonomial A σ * movedMonomial A τ := by
  simp only [movedMonomial, h.support_mul, Finset.prod_union h.disjoint_support]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Perm.mul_apply, Perm.not_mem_support.mp (Finset.disjoint_left.mp h.disjoint_support hi)]
  · apply Finset.prod_congr rfl
    intro i hi
    have hx : τ i ∉ σ.support := fun hy =>
      Finset.disjoint_left.mp h.disjoint_support hy (Perm.apply_mem_support.mpr hi)
    rw [Perm.mul_apply, Perm.not_mem_support.mp hx]

/-- Ordinary disjoint two-vertex blocks suffice on the support of any permutation. -/
theorem matching_on_support (A : Matrix α α ℂ) (hA : A.PosSemidef) (hd : ∀ i, A i i = 1)
    (hL : PrincipalSplitBound A) (σ : Perm α) :
    1 + ((2 : ℝ) ^ cycleMatchingNumber σ - 1) * movedMonomial A σ ≤
      principalPermanent A σ.support := by
  classical
  let w := fun i => ‖A i (σ i)‖
  have h0 : ∀ i, 0 ≤ w i := fun i => norm_nonneg _
  have h1 : ∀ i, w i ≤ 1 := fun i => norm_entry_le_one A hA hd i _
  obtain ⟨s, hmatch, hcard, hbound⟩ := exists_dominating_matching σ w h0 h1
  have hstarts : s ⊆ σ.support := by
    intro i hi
    exact Perm.mem_support.mpr (fun he => hmatch i hi (by rwa [he]))
  have hends : s.map σ.toEmbedding ⊆ σ.support := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact Perm.apply_mem_support.mpr (hstarts hi)
  have hw := mixed_block_product s (fun _ => (2 : ℝ)) (fun i => w i ^ 2)
    (fun _ => by norm_num) (fun i => sq_nonneg _) (fun i => pow_le_one₀ (h0 i) (h1 i))
  simp only [Finset.prod_const, hcard, Finset.prod_pow, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hw
  have hm : movedMonomial A σ ≤ (∏ i ∈ s, w i) ^ 2 := by
    simpa only [movedMonomial_eq_norm A hd, Complex.norm_prod] using hbound
  have hcoef : 0 ≤ (2 : ℝ) ^ cycleMatchingNumber σ - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hm hcoef) 1).trans
    (hw.trans (matching_bound_on A hA.isHermitian hd hL σ hmatch hstarts hends))

/-- Independent estimates on single cycles combine into a bound for any permutation. -/
theorem product_of_cycle_bounds (A : Matrix α α ℂ) (hA : A.PosSemidef)
    (hd : ∀ i, A i i = 1) (hL : PrincipalSplitBound A)
    (hcycle : ∀ σ : Perm α, σ.IsCycle →
      1 + ((cycleBlockFactor σ.support.card : ℝ) - 1) * movedMonomial A σ ≤ principalPermanent A σ.support)
    (σ : Perm α) :
    1 + ((blockMultiplier σ : ℝ) - 1) * movedMonomial A σ ≤ principalPermanent A σ.support := by
  induction σ using Perm.cycle_induction_on with
  | base_one => simp
  | base_cycles σ hσ => simpa only [blockMultiplier, hσ.cycleType, Multiset.map_singleton, Multiset.prod_singleton] using hcycle σ hσ
  | induction_disjoint σ τ h _ ihσ ihτ =>
    rw [blockMultiplier_mul h, Nat.cast_mul, movedMonomial_mul A h, h.support_mul]
    have hσ : (1 : ℝ) ≤ blockMultiplier σ := by exact_mod_cast one_le_blockMultiplier σ
    have hτ : (1 : ℝ) ≤ blockMultiplier τ := by exact_mod_cast one_le_blockMultiplier τ
    have hcombine := two_block_product hσ hτ
      (movedMonomial_nonneg A σ) (movedMonomial_le_one A hA hd σ)
      (movedMonomial_nonneg A τ) (movedMonomial_le_one A hA hd τ)
    have hpart := hL σ.support τ.support h.disjoint_support
    exact hcombine.trans ((mul_le_mul ihσ ihτ
      (add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hτ) (movedMonomial_nonneg A τ)))
      (zero_le_one.trans (one_le_principalPermanent A hd hL σ.support))).trans hpart)

end UniversalMatching

