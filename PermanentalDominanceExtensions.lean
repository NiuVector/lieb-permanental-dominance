import PDMatchingDominance
import PDMatchingOddCycles
import PDMatchingHomogeneous
import PDMatchingThresholds
import PDMatchingF20

/-! # Pointwise permanent bounds and permutation-group dominance

The results on arbitrary complex PSD matrices take the classical two-block
permanental Fischer inequality as the hypothesis `PrincipalSplitBound`.
The character, support, cycle, and finite-field arguments are proved here.
-/

open scoped BigOperators ComplexOrder
open Equiv PDMatchingMatrix

namespace UniversalMatching

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Per-cycle factors combine into a pointwise estimate on an actual correlation matrix. -/
theorem correlation_block_bound (A : Matrix α α ℂ) (hA : A.PosSemidef)
    (hd : ∀ i, A i i = 1) (hL : PrincipalSplitBound A) (σ : Perm α) :
    1 + ((blockMultiplier σ : ℝ) - 1) * ‖∏ i, A i (σ i)‖ ≤ A.permanent.re := by
  have hcycle (τ : Perm α) (ht : τ.IsCycle) :
      1 + ((cycleBlockFactor τ.support.card : ℝ) - 1) * movedMonomial A τ ≤
        principalPermanent A τ.support := by
    by_cases hthree : τ.support.card = 3
    · simpa only [hthree, cycleBlockFactor_three, movedMonomial, Nat.cast_ofNat,
        show (5 : ℝ) - 1 = 4 by norm_num] using principalPermanent_three_cycle A hA hd τ ht hthree
    by_cases heven : τ.support.card % 2 = 0
    · simpa only [cycleBlockFactor_even heven, Nat.cast_pow, Nat.cast_ofNat,
        cycleMatchingNumber_of_isCycle ht] using matching_on_support A hA hd hL τ
    · let k := (τ.support.card - 3) / 2
      have htwo := ht.two_le_card_support
      have hk : 0 < k := by dsimp [k]; omega
      have hlen : τ.support.card = 2 * k + 3 := by dsimp [k]; omega
      rw [hlen, cycleBlockFactor_odd hk, Nat.cast_mul, Nat.cast_pow]
      exact principalPermanent_odd_cycle A hA hd hL τ ht k hlen
  rw [← movedMonomial_eq_norm A hd σ]
  exact (product_of_cycle_bounds A hA hd hL hcycle σ).trans
    ((principalPermanent_mono A hd hL (Finset.subset_univ _)).trans_eq (principalPermanent_univ A))

/-- A homogeneous pointwise bound, with its full cycle-dependent coefficient. -/
theorem homogeneous_block_bound (A : Matrix α α ℂ) (hA : A.PosSemidef)
    (hL : PrincipalSplitBound A) (σ : Perm α) :
    (∏ i, (A i i).re) + ((blockMultiplier σ : ℝ) - 1) * ‖∏ i, A i (σ i)‖ ≤ A.permanent.re :=
  monomial_bound_of_correlation σ _ (fun B hB hd hs => correlation_block_bound B hB hd hs σ) A hA hL

/-- The uniform coefficient depends only on the number of points moved by the permutation. -/
theorem homogeneous_support_bound (A : Matrix α α ℂ) (hA : A.PosSemidef)
    (hL : PrincipalSplitBound A) (σ : Perm α) :
    (∏ i, (A i i).re) + (Real.sqrt ((2 : ℝ) ^ σ.support.card) - 1) * ‖∏ i, A i (σ i)‖ ≤
      A.permanent.re := by
  have hs : (2 : ℝ) ^ σ.support.card ≤ (blockMultiplier σ : ℝ)^2 := by
    exact_mod_cast pow_support_le_multiplier_sq σ
  have hroot : Real.sqrt ((2 : ℝ) ^ σ.support.card) ≤ (blockMultiplier σ : ℝ) :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, hs⟩)
  exact (add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_sub_right hroot 1)
    (norm_nonneg _)) _).trans (homogeneous_block_bound A hA hL σ)

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- A cycle-type test for every nonzero finite-dimensional complex representation. -/
theorem dominance_of_block_sum (ρ : G →* Perm α) (hfaith : Function.Injective ρ)
    (V : FDRep ℂ G) (hV : 0 < Module.finrank ℂ V) (htest : blockReciprocalSum ρ ≤ 1)
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (hL : PrincipalSplitBound A) :
    ‖normalizedCharacterSum ρ V A‖ ≤ A.permanent.re :=
  dominance_of_block_estimates ρ hfaith V hV htest correlation_block_bound A hA hL

/-- Every subgroup of an action passing the mixed-block test inherits dominance. -/
theorem dominance_of_subaction {H : Type} [Group H] [Fintype H] [DecidableEq H]
    (ρ : G →* Perm α) (hf : Function.Injective ρ) (htest : blockReciprocalSum ρ ≤ 1)
    (ι : H →* G) (hι : Function.Injective ι) (V : FDRep ℂ H) (hV : 0 < Module.finrank ℂ V)
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (hL : PrincipalSplitBound A) :
    ‖normalizedCharacterSum (ρ.comp ι) V A‖ ≤ A.permanent.re :=
  dominance_of_block_sum (ρ.comp ι) (fun _ _ h => hι (hf h)) V hV ((blockReciprocalSum_comp_le ρ ι hι).trans htest)
    A hA hL

/-- Every nonidentity element moves sufficiently many points compared with the order of its group. -/
theorem dominance_of_squared_order (ρ : G →* Perm α) (hfaith : Function.Injective ρ)
    (horder : ∀ g, g ≠ 1 → (Fintype.card G)^2 ≤ 2 ^ (ρ g).support.card)
    (V : FDRep ℂ G) (hV : 0 < Module.finrank ℂ V)
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (hL : PrincipalSplitBound A) :
    ‖normalizedCharacterSum ρ V A‖ ≤ A.permanent.re :=
  dominance_of_block_sum ρ hfaith V hV (blockReciprocalSum_le_of_squared_order ρ horder) A hA hL

omit [Fintype α] [DecidableEq α] [Fintype G] [DecidableEq G] in
private theorem faithful_of_move (ρ : G →* Perm α) (h : ∀ g, g ≠ 1 → ρ g ≠ 1) :
    Function.Injective ρ := by
  intro a b hab
  by_contra hn
  apply h (b⁻¹ * a) (fun he => hn (inv_mul_eq_one.mp he).symm)
  rw [map_mul, map_inv, hab, inv_mul_cancel]

/-- All free finite actions on nonempty sets, including the small degrees. -/
theorem free_action_dominance [Nonempty α] (ρ : G →* Perm α)
    (hfree : ∀ g, g ≠ 1 → ∀ x, ρ g x ≠ x)
    (V : FDRep ℂ G) (hV : 0 < Module.finrank ℂ V)
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (hL : PrincipalSplitBound A) :
    ‖normalizedCharacterSum ρ V A‖ ≤ A.permanent.re := by
  have hf : Function.Injective ρ := by
    apply faithful_of_move
    intro g hg he
    exact hfree g hg (Classical.choice inferInstance) (by rw [he]; rfl)
  exact dominance_of_block_sum ρ hf V hV (blockReciprocalSum_le_of_free ρ hfree) A hA hL

/-- Every finite group in its left regular action. -/
theorem regular_action_dominance (V : FDRep ℂ G) (hV : 0 < Module.finrank ℂ V)
    (A : Matrix G G ℂ) (hA : A.PosSemidef) (hL : PrincipalSplitBound A) :
    ‖normalizedCharacterSum (MulAction.toPermHom G G) V A‖ ≤ A.permanent.re :=
  free_action_dominance _ (fun _ hg _ => mul_ne_right.mpr hg) V hV A hA hL

/-- A faithful action of a prime-order group can have fixed points. Every
nonidentity permutation still has a cycle of the full prime length. -/
theorem prime_order_dominance (ρ : G →* Perm α) (hf : Function.Injective ρ)
    (hp : Nat.Prime (Fintype.card G)) (V : FDRep ℂ G) (hV : 0 < Module.finrank ℂ V)
    (A : Matrix α α ℂ) (hA : A.PosSemidef) (hL : PrincipalSplitBound A) :
    ‖normalizedCharacterSum ρ V A‖ ≤ A.permanent.re := by
  apply dominance_of_block_sum ρ hf V hV _ A hA hL
  apply blockReciprocalSum_le_of_order_le_support
  intro g hg
  haveI : Fact (Nat.Prime (Fintype.card G)) := ⟨hp⟩
  have hn : ρ g ≠ 1 := fun he => hg (hf (he.trans (map_one ρ).symm))
  obtain ⟨l, hl⟩ := Multiset.exists_mem_of_ne_zero (fun he => hn (Perm.cycleType_eq_zero.mp he))
  have hpwr : (ρ g) ^ Fintype.card G = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  have heq := (Perm.pow_prime_eq_one_iff.mp hpwr) l hl
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hl
  have hsum := (ρ g).sum_cycleType
  rw [hs, Multiset.sum_cons] at hsum
  omega

/-- The affine group on a finite field, in its action on the affine line. -/
theorem affine_line_dominance (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hq : 19 ≤ Fintype.card K) (V : FDRep ℂ (affineLineGroup K)) (hV : 0 < Module.finrank ℂ V)
    (A : Matrix K K ℂ) (hA : A.PosSemidef) (hL : PrincipalSplitBound A) :
    ‖normalizedCharacterSum (affineLineGroup K).subtype V A‖ ≤ A.permanent.re :=
  dominance_of_block_sum _ Subtype.val_injective V hV (affineLine_blockReciprocalSum K hq) A hA hL

/-- The group of fractional linear transformations on the finite projective line. -/
theorem projective_line_dominance (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hq : 31 ≤ Fintype.card K) (V : FDRep ℂ (projectiveLineGroup K)) (hV : 0 < Module.finrank ℂ V)
    (A : Matrix (Option K) (Option K) ℂ) (hA : A.PosSemidef) (hL : PrincipalSplitBound A) :
    ‖normalizedCharacterSum (projectiveLineGroup K).subtype V A‖ ≤ A.permanent.re :=
  dominance_of_block_sum _ Subtype.val_injective V hV (projectiveLine_blockReciprocalSum K hq) A hA hL

/-- Dihedral symmetry on the vertices of a polygon. -/
theorem polygon_dominance {n : ℕ} [NeZero n] (hn : 9 ≤ n)
    (V : FDRep ℂ (DihedralGroup n)) (hV : 0 < Module.finrank ℂ V)
    (A : Matrix (ZMod n) (ZMod n) ℂ) (hA : A.PosSemidef) (hL : PrincipalSplitBound A) :
    ‖normalizedCharacterSum (polygonAction n) V A‖ ≤ A.permanent.re := by
  have hf : Function.Injective (polygonAction n) := by
    apply faithful_of_move
    intro g hg he
    have h := polygonAction_support g hg
    rw [he, Perm.support_one, Finset.card_empty] at h
    omega
  exact dominance_of_block_sum _ hf V hV (polygon_blockReciprocalSum hn) A hA hL

/-- On the regular elementary abelian group of order nine the mixed sum is exactly 2/31. -/
theorem elementaryAbelianNine_blockSum :
    blockReciprocalSum (MulAction.toPermHom (Multiplicative (ZMod 3 × ZMod 3))
      (Multiplicative (ZMod 3 × ZMod 3))) = 2 / 31 := by
  let E := Multiplicative (ZMod 3 × ZMod 3)
  let ρ := MulAction.toPermHom E E
  have hcard : Fintype.card E = 9 := by norm_num [E, ZMod.card]
  have hexp : ∀ g : E, g ^ 3 = 1 := by decide
  change (∑ g ∈ Finset.univ.erase (1 : E), (1 : ℝ) / ((blockMultiplier (ρ g) : ℝ) - 1)) = 2 / 31
  calc
    _ = ∑ _g ∈ Finset.univ.erase (1 : E), (1 : ℝ) / (125 - 1) := by
      apply Finset.sum_congr rfl
      intro g hg
      have hn := (Finset.mem_erase.mp hg).1
      have h3 : (ρ g)^3 = 1 := by rw [← map_pow, hexp, map_one]
      haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hrep : (ρ g).cycleType = Multiset.replicate (ρ g).cycleType.card 3 :=
        Multiset.eq_replicate.mpr ⟨rfl, Perm.pow_prime_eq_one_iff.mp h3⟩
      have hm : cycleMatchingNumber (ρ g) = 3 := regular_order_nine_matchingNumber hcard hn (hexp g)
      unfold cycleMatchingNumber at hm
      rw [hrep, Multiset.map_replicate, Multiset.sum_replicate] at hm
      have hlen : (ρ g).cycleType.card = 3 := by simpa using hm
      have hrep' : (ρ g).cycleType = Multiset.replicate 3 3 := hrep.trans (by rw [hlen])
      norm_num [blockMultiplier, hrep', Multiset.map_replicate, Multiset.prod_replicate]
    _ = _ := by norm_num [Finset.card_erase_of_mem (Finset.mem_univ (1 : E)), hcard]

end UniversalMatching

