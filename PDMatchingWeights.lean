import PDMatchingGroup
import Mathlib.Tactic

/-! # Mixed two-vertex and three-vertex block estimates -/

open scoped BigOperators

namespace UniversalMatching

/-- Combining two blocks multiplies their factors, even when their weights differ. -/
theorem two_block_product {a b u v : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    1 + (a * b - 1) * (u * v) ≤ (1 + (a - 1) * u) * (1 + (b - 1) * v) := by
  have h₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) hu) (sub_nonneg.mpr hv')
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) hv) (sub_nonneg.mpr hu')
  linarith only [h₁, h₂]

/-- The matching product inequality with an independently chosen factor for each block. -/
theorem mixed_block_product {ι : Type*} (s : Finset ι) (c w : ι → ℝ)
    (hc : ∀ i, 1 ≤ c i) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) :
    1 + ((∏ i ∈ s, c i) - 1) * (∏ i ∈ s, w i) ≤
      ∏ i ∈ s, (1 + (c i - 1) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have hcprod : 1 ≤ ∏ j ∈ s, c j := by
      simpa using (Finset.prod_le_prod (s := s) (f := fun _ => (1 : ℝ))
        (g := c) (fun _ _ => zero_le_one) (fun j _ => hc j))
    have h := two_block_product (hc i) hcprod
      (hw i) (hw' i) (Finset.prod_nonneg (s := s) (fun j _ => hw j))
      (Finset.prod_le_one (s := s) (fun j _ => hw j) (fun j _ => hw' j))
    exact h.trans (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one
      (mul_nonneg (sub_nonneg.mpr (hc i)) (hw i))))

/-- Two-vertex blocks on even cycles, a closed triangle on a 3-cycle, and
one three-vertex path with pairs on a longer odd cycle. -/
def cycleBlockFactor (l : ℕ) : ℕ :=
  if l = 3 then 5 else if l % 2 = 0 ∨ l < 3 then 2 ^ (l / 2) else 3 * 2 ^ ((l - 3) / 2)

@[simp] theorem cycleBlockFactor_three : cycleBlockFactor 3 = 5 := by decide

theorem cycleBlockFactor_even {l : ℕ} (h : l % 2 = 0) : cycleBlockFactor l = 2 ^ (l / 2) := by
  simp [cycleBlockFactor, show l ≠ 3 by omega, h]

theorem cycleBlockFactor_odd {k : ℕ} (hk : 0 < k) : cycleBlockFactor (2 * k + 3) = 3 * 2 ^ k := by
  have h : ¬((2 * k + 3) % 2 = 0 ∨ 2 * k + 3 < 3) := by omega
  unfold cycleBlockFactor
  rw [if_neg (show 2 * k + 3 ≠ 3 by omega), if_neg h, show (2 * k + 3 - 3) / 2 = k by omega]

theorem one_le_cycleBlockFactor (l : ℕ) : 1 ≤ cycleBlockFactor l := by
  unfold cycleBlockFactor
  split
  · decide
  · split
    · exact Nat.one_le_two_pow
    · exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

/-- The square of a single cycle's factor is at least two to the number of moving points. -/
theorem pow_length_le_factor_sq {l : ℕ} (hl : 2 ≤ l) : 2 ^ l ≤ (cycleBlockFactor l) ^ 2 := by
  by_cases hthree : l = 3
  · subst l
    decide
  by_cases heven : l % 2 = 0
  · rw [cycleBlockFactor_even heven, ← pow_mul, show l / 2 * 2 = l by omega]
  · let k := (l - 3) / 2
    have hlen : l = 2 * k + 3 := by dsimp [k]; omega
    have hk : 0 < k := by dsimp [k]; omega
    rw [hlen, cycleBlockFactor_odd hk, pow_add, Nat.mul_comm 2 k, pow_mul, mul_pow]
    norm_num
    omega

theorem length_le_cycleBlockFactor {l : ℕ} (hl : 2 ≤ l) : l ≤ cycleBlockFactor l := by
  by_cases hfour : 4 ≤ l
  · have hs : ∀ j : ℕ, 4 ≤ j → j ^ 2 ≤ 2 ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ j hj ih =>
        rw [pow_succ (2 : ℕ) j]
        have hstep : (j + 1) ^ 2 ≤ 2 * j ^ 2 := by nlinarith only [hj, Nat.zero_le ((j - 2)^2)]
        omega
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
      ((hs l hfour).trans (pow_length_le_factor_sq hl))
  · interval_cases l <;> decide

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Product of the factors attached to the nontrivial cycles. -/
def blockMultiplier (σ : Equiv.Perm α) : ℕ :=
  (σ.cycleType.map cycleBlockFactor).prod

@[simp] theorem blockMultiplier_one : blockMultiplier (1 : Equiv.Perm α) = 1 := by
  simp [blockMultiplier]

theorem blockMultiplier_mul {σ τ : Equiv.Perm α} (h : σ.Disjoint τ) :
    blockMultiplier (σ * τ) = blockMultiplier σ * blockMultiplier τ := by
  simp [blockMultiplier, h.cycleType]

private theorem lengths_le_product (s : Multiset ℕ) (h : ∀ l ∈ s, 2 ≤ l) :
    s.sum ≤ (s.map cycleBlockFactor).prod ∧ (s = 0 ∨ 2 ≤ (s.map cycleBlockFactor).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := length_le_cycleBlockFactor (h a (Multiset.mem_cons_self a s))
    have ha' : 2 ≤ cycleBlockFactor a := (h a (Multiset.mem_cons_self a s)).trans ha
    obtain ⟨hs, hempty | htwo⟩ := ih (fun l hl => h l (Multiset.mem_cons_of_mem hl))
    · subst s
      simpa using And.intro ha ha'
    · simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons]
      have hproduct := Nat.add_le_mul ha' htwo
      exact ⟨(Nat.add_le_add ha hs).trans hproduct, Or.inr (by omega)⟩

theorem support_le_blockMultiplier (σ : Equiv.Perm α) :
    σ.support.card ≤ blockMultiplier σ := by
  rw [← σ.sum_cycleType]
  exact (lengths_le_product σ.cycleType (fun _ => Equiv.Perm.two_le_of_mem_cycleType)).1

theorem one_le_blockMultiplier (σ : Equiv.Perm α) : 1 ≤ blockMultiplier σ := by
  rcases (lengths_le_product σ.cycleType (fun _ => Equiv.Perm.two_le_of_mem_cycleType)).2 with h | h
  · simp [blockMultiplier, h]
  · exact Nat.le_trans (by decide : 1 ≤ 2) h

private theorem pow_sum_le_prod_sq (s : Multiset ℕ) (h : ∀ l ∈ s, 2 ≤ l) :
    2 ^ s.sum ≤ (s.map cycleBlockFactor).prod ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons l s ih =>
    rw [Multiset.sum_cons, pow_add, Multiset.map_cons, Multiset.prod_cons, mul_pow]
    exact Nat.mul_le_mul (pow_length_le_factor_sq (h l (Multiset.mem_cons_self _ _)))
      (ih (fun i hi => h i (Multiset.mem_cons_of_mem hi)))

theorem pow_support_le_multiplier_sq (σ : Equiv.Perm α) :
    2 ^ σ.support.card ≤ (blockMultiplier σ) ^ 2 := by
  rw [← σ.sum_cycleType]
  exact pow_sum_le_prod_sq σ.cycleType (fun _ => Equiv.Perm.two_le_of_mem_cycleType)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The reciprocal sum using three-vertex blocks on the exceptional short cycles. -/
noncomputable def blockReciprocalSum (ρ : G →* Equiv.Perm α) : ℝ :=
  ∑ g ∈ Finset.univ.erase (1 : G), (1 : ℝ) / ((blockMultiplier (ρ g) : ℝ) - 1)

theorem blockReciprocalSum_le_of_multiplier (ρ : G →* Equiv.Perm α)
    (hfactor : ∀ g, g ≠ 1 → Fintype.card G ≤ blockMultiplier (ρ g)) :
    blockReciprocalSum ρ ≤ 1 := by
  classical
  rcases subsingleton_or_nontrivial G with hsmall | hlarge
  · have hempty : Finset.univ.erase (1 : G) = ∅ := by
      ext g
      simp [Subsingleton.elim g (1 : G)]
    simp [blockReciprocalSum, hempty]
  have hN : 1 < Fintype.card G := Fintype.one_lt_card
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hcard : (Finset.univ.erase (1 : G)).card + 1 = Fintype.card G := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ (1 : G))
  have hcard' : ((Finset.univ.erase (1 : G)).card : ℝ) + 1 = (Fintype.card G : ℝ) := by exact_mod_cast hcard
  calc
    blockReciprocalSum ρ ≤ ∑ _g ∈ Finset.univ.erase (1 : G), (1 : ℝ) / ((Fintype.card G : ℝ) - 1) := by
      apply Finset.sum_le_sum
      intro g hg
      have h := hfactor g (Finset.mem_erase.mp hg).1
      exact one_div_le_one_div_of_le hpos (sub_le_sub_right (by exact_mod_cast h) 1)
    _ = 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact (div_eq_one_iff_eq hpos.ne').mpr (by linarith)

theorem blockReciprocalSum_le_of_order_le_support (ρ : G →* Equiv.Perm α)
    (h : ∀ g, g ≠ 1 → Fintype.card G ≤ (ρ g).support.card) : blockReciprocalSum ρ ≤ 1 :=
  blockReciprocalSum_le_of_multiplier ρ (fun g hg => (h g hg).trans (support_le_blockMultiplier (ρ g)))

/-- An integer-only sufficient condition using the minimum degree of the permutation group. -/
theorem blockReciprocalSum_le_of_squared_order (ρ : G →* Equiv.Perm α)
    (h : ∀ g, g ≠ 1 → (Fintype.card G)^2 ≤ 2 ^ (ρ g).support.card) :
    blockReciprocalSum ρ ≤ 1 := by
  apply blockReciprocalSum_le_of_multiplier
  intro g hg
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
    ((h g hg).trans (pow_support_le_multiplier_sq (ρ g)))

/-- Every free action on a nonempty finite set satisfies the strengthened reciprocal test. -/
theorem blockReciprocalSum_le_of_free [Nonempty α] (ρ : G →* Equiv.Perm α)
    (hfree : ∀ g, g ≠ 1 → ∀ x, ρ g x ≠ x) : blockReciprocalSum ρ ≤ 1 := by
  classical
  let x : α := Classical.choice inferInstance
  have hinj : Function.Injective (fun g : G => ρ g x) := by
    intro a b hab
    by_contra hne
    apply hfree (b⁻¹ * a) (fun h => hne (inv_mul_eq_one.mp h).symm) x
    change ρ a x = ρ b x at hab
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, hab, Equiv.Perm.inv_apply_self]
  apply blockReciprocalSum_le_of_order_le_support
  intro g hg
  have hall : (ρ g).support = Finset.univ :=
    Finset.eq_univ_of_forall (fun y => Equiv.Perm.mem_support.mpr (hfree g hg y))
  rw [hall, Finset.card_univ]
  exact Fintype.card_le_of_injective _ hinj

theorem regular_blockReciprocalSum_le : blockReciprocalSum (MulAction.toPermHom G G) ≤ 1 :=
  blockReciprocalSum_le_of_free _ (fun _ hg _ => mul_ne_right.mpr hg)

end UniversalMatching

