import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Matching sums for finite permutation actions

Each nontrivial cycle of length `n` contributes `n / 2` disjoint pairs.
The sum of these contributions controls an entire action through the support
sizes of its nonidentity elements.
-/

namespace UniversalMatching

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Sum of the maximum matching sizes of the nontrivial cycles of a permutation. -/
noncomputable def cycleMatchingNumber (σ : Equiv.Perm α) : ℕ :=
  (σ.cycleType.map (fun n => n / 2)).sum

@[simp] theorem cycleMatchingNumber_one :
    cycleMatchingNumber (1 : Equiv.Perm α) = 0 := by
  simp [cycleMatchingNumber]

theorem cycleMatchingNumber_of_isCycle {σ : Equiv.Perm α} (hσ : σ.IsCycle) :
    cycleMatchingNumber σ = σ.support.card / 2 := by
  simp [cycleMatchingNumber, hσ.cycleType]

theorem cycleMatchingNumber_mul_disjoint {σ τ : Equiv.Perm α} (h : σ.Disjoint τ) :
    cycleMatchingNumber (σ * τ) = cycleMatchingNumber σ + cycleMatchingNumber τ := by
  simp [cycleMatchingNumber, h.cycleType]

/-- On each cycle of length at least two, `n ≤ 3 * (n / 2)`. -/
theorem support_card_le_three_matching (σ : Equiv.Perm α) :
    σ.support.card ≤ 3 * cycleMatchingNumber σ := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one => simp
  | base_cycles σ hσ =>
    rw [cycleMatchingNumber_of_isCycle hσ]
    have := hσ.two_le_card_support
    omega
  | induction_disjoint σ τ h _ hσ hτ =>
    rw [h.card_support_mul, cycleMatchingNumber_mul_disjoint h]
    omega

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Sum of the reciprocal matching denominators over the nonidentity group elements. -/
noncomputable def reciprocalSum (ρ : G →* Equiv.Perm α) : ℝ :=
  ∑ g ∈ Finset.univ.erase (1 : G), (1 : ℝ) / (2 ^ cycleMatchingNumber (ρ g) - 1)

theorem reciprocalSum_le_one_of_matchingNumber (ρ : G →* Equiv.Perm α) {k : ℕ}
    (hk : 0 < k) (horder : Fintype.card G ≤ 2 ^ k)
    (hmatch : ∀ g, g ≠ 1 → k ≤ cycleMatchingNumber (ρ g)) :
    reciprocalSum ρ ≤ 1 := by
  have hden : 0 < (2 : ℝ) ^ k - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hk.ne')
  have hcard : (Finset.univ.erase (1 : G)).card + 1 = Fintype.card G := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ (1 : G))
  have hcardReal : ((Finset.univ.erase (1 : G)).card : ℝ) + 1 = Fintype.card G := by
    exact_mod_cast hcard
  have horderReal : (Fintype.card G : ℝ) ≤ 2 ^ k := by exact_mod_cast horder
  calc
    reciprocalSum ρ ≤ ∑ _g ∈ Finset.univ.erase (1 : G), (1 : ℝ) / (2 ^ k - 1) := by
      apply Finset.sum_le_sum
      intro g hg
      have he := hmatch g (Finset.mem_erase.mp hg).1
      exact one_div_le_one_div_of_le hden (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) he) 1)
    _ = ((Finset.univ.erase (1 : G)).card : ℝ) / (2 ^ k - 1) := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hden).mpr (by linarith)

/-- Restricting an action along an injective homomorphism decreases its reciprocal sum. -/
theorem reciprocalSum_comp_le {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (ρ : G →* Equiv.Perm α) (ι : H →* G) (hinj : Function.Injective ι) :
    reciprocalSum (ρ.comp ι) ≤ reciprocalSum ρ := by
  let f : H ↪ G := ⟨ι, hinj⟩
  let s := Finset.univ.erase (1 : H)
  let w (g : G) : ℝ := 1 / (2 ^ cycleMatchingNumber (ρ g) - 1)
  have hsub : s.map f ⊆ Finset.univ.erase (1 : G) := by
    intro g hg
    obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp hg
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro he
    apply (Finset.mem_erase.mp hh).1
    exact hinj (he.trans (map_one ι).symm)
  calc
    reciprocalSum (ρ.comp ι) = ∑ g ∈ s.map f, w g := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑ g ∈ Finset.univ.erase (1 : G), w g := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro g _ _
      exact one_div_nonneg.mpr (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    _ = reciprocalSum ρ := rfl

/-- A minimum-support and group-order certificate for the matching sum. -/
theorem reciprocalSum_le_one_of_support (ρ : G →* Equiv.Perm α) {k : ℕ}
    (hk : 0 < k) (horder : Fintype.card G ≤ 2 ^ k)
    (hsupport : ∀ g, g ≠ 1 → 3 * (k - 1) < (ρ g).support.card) :
    reciprocalSum ρ ≤ 1 := by
  apply reciprocalSum_le_one_of_matchingNumber ρ hk horder
  intro g hg
  have := hsupport g hg
  have := support_card_le_three_matching (ρ g)
  omega

/-- A uniform bound on fixed points implies the support condition. -/
theorem reciprocalSum_le_one_of_fixedPoints (ρ : G →* Equiv.Perm α) {k b : ℕ}
    (hk : 0 < k) (horder : Fintype.card G ≤ 2 ^ k)
    (hdegree : 3 * (k - 1) + b < Fintype.card α)
    (hfixed : ∀ g, g ≠ 1 → Fintype.card (Function.fixedPoints (ρ g)) ≤ b) :
    reciprocalSum ρ ≤ 1 := by
  apply reciprocalSum_le_one_of_support ρ hk horder
  intro g hg
  have hf := hfixed g hg
  rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType] at hf
  omega

private theorem three_mul_le_two_pow {k : ℕ} (hk : 4 ≤ k) : 3 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem degree_le_two_pow_ceil_third {n : ℕ} (hn : 10 ≤ n) :
    n ≤ 2 ^ ((n + 2) / 3) := by
  exact (show n ≤ 3 * ((n + 2) / 3) by omega).trans
    (three_mul_le_two_pow (by omega))

/-- Free finite actions in degree at least ten satisfy the matching-sum criterion. -/
theorem free_reciprocalSum_le_one (ρ : G →* Equiv.Perm α) (hdegree : 10 ≤ Fintype.card α)
    (hfree : ∀ g, g ≠ 1 → ∀ x, ρ g x ≠ x) :
    reciprocalSum ρ ≤ 1 := by
  have hpos : 0 < Fintype.card α := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hpos
  have hinj : Function.Injective (fun g : G => ρ g x) := by
    intro a b hab
    change ρ a x = ρ b x at hab
    by_contra hne
    have hnon : b⁻¹ * a ≠ 1 := fun h => hne (inv_mul_eq_one.mp h).symm
    apply hfree _ hnon x
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, hab, Equiv.Perm.inv_apply_self]
  have horder := (Fintype.card_le_of_injective _ hinj).trans (degree_le_two_pow_ceil_third hdegree)
  apply reciprocalSum_le_one_of_support ρ (k := (Fintype.card α + 2) / 3) (by omega) horder
  intro g hg
  have hall : (ρ g).support = Finset.univ :=
    Finset.eq_univ_of_forall (fun y => Equiv.Perm.mem_support.mpr (hfree g hg y))
  rw [hall, Finset.card_univ]
  omega

/-- The left regular action of every finite group of order at least ten satisfies the criterion. -/
theorem regular_reciprocalSum_le_one (horder : 10 ≤ Fintype.card G) :
    reciprocalSum (MulAction.toPermHom G G) ≤ 1 := by
  apply free_reciprocalSum_le_one _ horder
  intro g hg x
  exact (mul_ne_right.mpr hg : g * x ≠ x)

/-- In the left regular action, an element of exponent three in order nine has three 3-cycles. -/
theorem regular_order_nine_matchingNumber (hcard : Fintype.card G = 9) {g : G}
    (hg : g ≠ 1) (hg3 : g ^ 3 = 1) :
    cycleMatchingNumber (MulAction.toPermHom G G g) = 3 := by
  let σ := MulAction.toPermHom G G g
  have hall : σ.support = Finset.univ :=
    Finset.eq_univ_of_forall (fun x => Equiv.Perm.mem_support.mpr (mul_ne_right.mpr hg : g * x ≠ x))
  have hcube : σ ^ 3 = 1 := by
    change (MulAction.toPermHom G G g) ^ 3 = 1
    rw [← map_pow, hg3, map_one]
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcycles := (Equiv.Perm.pow_prime_eq_one_iff (σ := σ) (p := 3)).mp hcube
  have hrep : σ.cycleType = Multiset.replicate σ.cycleType.card 3 :=
    Multiset.eq_replicate.mpr ⟨rfl, hcycles⟩
  have hsum := σ.sum_cycleType
  rw [hrep, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, hall, Finset.card_univ, hcard] at hsum
  have hlen : σ.cycleType.card = 3 := by omega
  rw [hlen] at hrep
  change (σ.cycleType.map (fun n => n / 2)).sum = 3
  rw [hrep, Multiset.map_replicate, Multiset.sum_replicate]
  decide

/-- The reciprocal matching test has exact value 8/7 on the regular elementary abelian
group of order nine. This makes ten the sharp eventual threshold for this test on regular groups. -/
theorem elementaryAbelianNine_reciprocalSum :
    reciprocalSum (MulAction.toPermHom (Multiplicative (ZMod 3 × ZMod 3)) (Multiplicative (ZMod 3 × ZMod 3))) = 8 / 7 := by
  let E := Multiplicative (ZMod 3 × ZMod 3)
  have hcard : Fintype.card E = 9 := by norm_num [E, ZMod.card]
  have hexp : ∀ g : E, g ^ 3 = 1 := by decide
  change (∑ g ∈ Finset.univ.erase (1 : E),
    (1 : ℝ) / (2 ^ cycleMatchingNumber (MulAction.toPermHom E E g) - 1)) = 8 / 7
  calc
    _ = ∑ _g ∈ Finset.univ.erase (1 : E), (1 : ℝ) / (2 ^ 3 - 1) := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [regular_order_nine_matchingNumber hcard (Finset.mem_erase.mp hg).1 (hexp g)]
    _ = (8 : ℝ) / 7 := by
      norm_num [Finset.card_erase_of_mem (Finset.mem_univ (1 : E)), hcard]

end UniversalMatching

