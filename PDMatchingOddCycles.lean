import PDMatchingShortCycles
import PDMatchingRotations
import PDMatchingWeights

/-! # A path of three vertices on every odd cycle

Choose an origin for which the rotated tiling dominates the product of all
edge moduli. The first three vertices form the path block, followed by
disjoint pairs on the remaining vertices.
-/

open Equiv UniversalMatching
open scoped BigOperators ComplexOrder

namespace PDMatchingMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An odd cycle of length `2*k+3` has factor `3*2^k` using one three-vertex
path and `k` two-vertex principal blocks. -/
theorem principalPermanent_odd_cycle (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hd : ∀ i, A i i = 1) (hSplit : PrincipalSplitBound A)
    (σ : Perm ι) (hσ : σ.IsCycle) (k : ℕ) (hlen : σ.support.card = 2 * k + 3) :
    1 + ((3 : ℝ) * 2 ^ k - 1) * (∏ i ∈ σ.support, ‖A i (σ i)‖) ≤
      principalPermanent A σ.support := by
  classical
  obtain ⟨x, hx⟩ := hσ.nonempty_support
  obtain ⟨E, _, hE⟩ := cycle_enumeration σ hσ hlen hx
  let e : ZMod (2 * k + 3) ≃ σ.support := E
  have he (z : ZMod (2*k+3)) : σ (e z) = (e (z + 1) : ι) := by
    apply (hE z).trans
    apply congrArg (fun j : Fin (2*k+3) => (E j : ι))
    apply Fin.ext
    change (z.val + 1) % (2*k+3) = (z + 1).val
    rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  let w := fun z : ZMod (2*k+3) => ‖A (e z) (σ (e z))‖
  have hw0 (z) : 0 ≤ w z := norm_nonneg _
  have hw1 (z) : w z ≤ 1 := norm_entry_le_one A hA hd _ _
  have hprod : (∏ i ∈ σ.support, ‖A i (σ i)‖) = ∏ z, w z := by
    rw [← Finset.prod_coe_sort σ.support (fun i => ‖A i (σ i)‖)]
    exact (e.prod_comp (fun i : σ.support => ‖A i (σ i)‖)).symm
  obtain ⟨t, ht⟩ := exists_oddRotationWeight_ge_product k w hw0
  let v := fun a : ℕ => (e (t + (a : ZMod (2*k+3))) : ι)
  have hv : Set.InjOn v (Set.Iio (2*k+3)) := by
    intro a ha b hb h
    exact oddOffset_injOn k t ha hb (e.injective (Subtype.ext h))
  have hne {a b : ℕ} (ha : a < 2*k+3) (hb : b < 2*k+3) (hab : a ≠ b) : v a ≠ v b :=
    fun h => hab (hv ha hb h)
  have hvstep (a : ℕ) : σ (v a) = v (a+1) := by
    change σ (e (t + (a : ZMod (2*k+3)))) = (e (t + ((a+1 : ℕ) : ZMod (2*k+3))) : ι)
    rw [he, Nat.cast_add, Nat.cast_one, add_assoc]
  have hweight (a : ℕ) : w (t + a) = ‖A (v a) (v (a+1))‖ := by
    change ‖A (v a) (σ (v a))‖ = _
    rw [hvstep]
  have hfirst : w t = ‖A (v 0) (v 1)‖ := by simpa using hweight 0
  have hsecond : w (t + 1) = ‖A (v 1) (v 2)‖ := by simpa using hweight 1
  have hpweight (j : Fin k) :
      w (t + (3 + 2*(j.val : ZMod (2*k+3)))) =
        ‖A (v (3 + 2*j.val)) (v (4 + 2*j.val))‖ := by
    have h := hweight (3 + 2*j.val)
    rw [show 3 + 2*j.val + 1 = 4 + 2*j.val by omega] at h
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  let r := w t * w (t+1)
  let coeff : Option (Fin k) → ℝ
    | none => 3
    | some _ => 2
  let weight : Option (Fin k) → ℝ
    | none => r * Real.sqrt r
    | some j => w (t + (3 + 2*(j.val : ZMod (2*k+3)))) ^ 2
  let blocks : Option (Fin k) → Finset ι
    | none => {v 0, v 1, v 2}
    | some j => {v (3+2*j.val), v (4+2*j.val)}
  have hc (j) : 1 ≤ coeff j := by cases j <;> norm_num [coeff]
  have hr0 : 0 ≤ r := mul_nonneg (hw0 _) (hw0 _)
  have hr1 : r ≤ 1 := (mul_le_of_le_one_right (hw0 _) (hw1 _)).trans (hw1 _)
  have h0 (j) : 0 ≤ weight j := by
    cases j with
    | none => exact mul_nonneg hr0 (Real.sqrt_nonneg _)
    | some j => exact sq_nonneg _
  have h1 (j) : weight j ≤ 1 := by
    cases j with
    | none => exact (mul_le_of_le_one_right hr0 (Real.sqrt_le_one.mpr hr1)).trans hr1
    | some j => exact pow_le_one₀ (hw0 _) (hw1 _)
  have hcoeff : (∏ j, coeff j) = 3 * (2 : ℝ) ^ k := by
    rw [Fintype.prod_option]
    simp [coeff]
  have hwprod : (∏ j, weight j) = oddRotationWeight k w t := by
    rw [Fintype.prod_option]
    rfl
  have hlocal (j) : 1 + (coeff j - 1) * weight j ≤ principalPermanent A (blocks j) := by
    cases j with
    | none =>
      have h := principalPermanent_three_path_sqrt A hA hd
        (u := v 0) (v := v 1) (w := v 2)
        (hne (by omega) (by omega) (by decide)) (hne (by omega) (by omega) (by decide))
        (hne (by omega) (by omega) (by decide))
      rw [← hfirst, ← hsecond] at h
      change 1 + ((3:ℝ)-1) * (r * Real.sqrt r) ≤ principalPermanent A {v 0,v 1,v 2}
      change 1 + 2 * r * Real.sqrt r ≤ _ at h
      linarith only [h]
    | some j =>
      have hj := j.isLt
      have hdis := hne (a := 3+2*j.val) (b := 4+2*j.val) (by omega) (by omega) (by omega)
      change 1 + ((2:ℝ)-1) * _ ≤ principalPermanent A {v (3+2*j.val), v (4+2*j.val)}
      rw [principalPermanent_pair A hA.isHermitian hd hdis]
      norm_num [weight, hpweight]
  have hdblocks : ∀ a ∈ Finset.univ, ∀ b ∈ Finset.univ, a ≠ b → Disjoint (blocks a) (blocks b) := by
    intro a _ b _ hab
    cases a with
    | none =>
      cases b with
      | none => exact False.elim (hab rfl)
      | some j => exact (oddPair_disjoint_path k v hv j).symm
    | some i =>
      cases b with
      | none => exact oddPair_disjoint_path k v hv i
      | some j => exact oddPairs_pairwise_disjoint k v hv (fun h => hab (congrArg some h))
  have hsub : ∀ j ∈ Finset.univ, blocks j ⊆ σ.support := by
    intro j _ z hz
    cases j with
    | none =>
      simp only [blocks, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact (e _).property
    | some j =>
      simp only [blocks, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact (e _).property
  have mixed := mixed_block_product Finset.univ coeff weight hc h0 h1
  rw [hcoeff, hwprod] at mixed
  have hfactor : 0 ≤ 3 * (2:ℝ)^k - 1 := by
    have hh := one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2)
    linarith only [hh]
  calc
    _ ≤ 1 + ((3:ℝ) * 2^k - 1) * oddRotationWeight k w t := by
      rw [hprod]
      exact add_le_add_left (mul_le_mul_of_nonneg_left ht hfactor) _
    _ ≤ _ := mixed
    _ ≤ ∏ j, principalPermanent A (blocks j) := Finset.prod_le_prod
      (fun j _ => add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr (hc j)) (h0 j)))
      (fun j _ => hlocal j)
    _ ≤ _ := prod_principalPermanent_le_on A hd hSplit Finset.univ blocks hdblocks hsub

end PDMatchingMatrix

#print axioms PDMatchingMatrix.principalPermanent_odd_cycle

