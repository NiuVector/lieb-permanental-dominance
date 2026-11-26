import PermanentalDominanceN5RevisionChecked
import PDMatchingGroup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Matchings on the cycles of a permutation

A set of starting vertices indexes disjoint edges `i ↦ σ i` exactly when its
image by the permutation has empty intersection with it.
-/

open scoped BigOperators ComplexOrder
open Equiv UniversalMatching

namespace PDMatchingMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The directed edges with these starting vertices have disjoint endpoints. -/
def IsMatching (σ : Perm ι) (s : Finset ι) : Prop :=
  ∀ i ∈ s, σ i ∉ s

private theorem exists_matching_on_cycle (σ : Perm ι) (hσ : σ.IsCycle) :
    ∃ s : Finset ι, s ⊆ σ.support ∧ IsMatching σ s ∧ s.card = cycleMatchingNumber σ := by
  classical
  have hc : σ.IsCycleOn (σ.support : Set ι) := by
    rw [σ.coe_support_eq_set_support]
    exact hσ.isCycleOn
  have hsize : cycleMatchingNumber σ = σ.support.card / 2 := by
    simp [cycleMatchingNumber, hσ.cycleType]
  obtain ⟨x, hx', _⟩ := hσ
  have hx : x ∈ σ.support := Perm.mem_support.mpr hx'
  let n := σ.support.card
  let e : Fin (n / 2) → ι := fun j => (σ ^ (2 * j.val)) x
  have hdistinct {a b : ℕ} (ha : a < n) (hb : b < n)
      (heq : (σ ^ a) x = (σ ^ b) x) : a = b := by
    have hmod : a % n = b % n := (hc.pow_apply_eq_pow_apply hx).mp heq
    simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod
  have he : Function.Injective e := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have heq := hdistinct (a := 2 * i.val) (b := 2 * j.val) (by omega) (by omega) hij
    exact Fin.ext (by omega)
  refine ⟨Finset.univ.image e, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Perm.pow_apply_mem_support.mpr hx
  · intro y hy hnext
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hnext
    have hi := i.isLt
    have hj := j.isLt
    have hstep : σ (e i) = (σ ^ (2 * i.val + 1)) x := by
      simp only [e, pow_succ', Perm.mul_apply]
    have heq' : (σ ^ (2 * j.val)) x = (σ ^ (2 * i.val + 1)) x := heq.trans hstep
    have := hdistinct (a := 2 * j.val) (b := 2 * i.val + 1) (by omega) (by omega) heq'
    omega
  · rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin, hsize]

/-- Every permutation admits a matching of the cycle-type size. -/
theorem exists_cycle_matching (σ : Perm ι) :
    ∃ s : Finset ι, s ⊆ σ.support ∧ IsMatching σ s ∧ s.card = cycleMatchingNumber σ := by
  classical
  induction σ using Perm.cycle_induction_on with
  | base_one => exact ⟨∅, by simp, by simp [IsMatching], by simp [cycleMatchingNumber]⟩
  | base_cycles σ hσ => exact exists_matching_on_cycle σ hσ
  | induction_disjoint σ τ hd _ ihσ ihτ =>
    obtain ⟨s, hs, hsm, hsc⟩ := ihσ
    obtain ⟨t, ht, htm, htc⟩ := ihτ
    have hd' := Finset.disjoint_left.mp hd.disjoint_support
    have hst : Disjoint s t := Finset.disjoint_left.mpr (fun _ ha hb => hd' (hs ha) (ht hb))
    refine ⟨s ∪ t, ?_, ?_, ?_⟩
    · rw [hd.support_mul]
      exact Finset.union_subset_union hs ht
    · intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · have hfix : τ i = i := Perm.not_mem_support.mp (hd' (hs h))
        rw [Perm.mul_apply, hfix, Finset.mem_union]
        exact fun hij => hij.elim (hsm i h) (fun hj => hd' (Perm.apply_mem_support.mpr (hs h)) (ht hj))
      · have hfix : σ (τ i) = τ i := Perm.not_mem_support.mp
          (fun hx => hd' hx (Perm.apply_mem_support.mpr (ht h)))
        rw [Perm.mul_apply, hfix, Finset.mem_union]
        exact fun hij => hij.elim (fun hj => hd' (hs hj) (Perm.apply_mem_support.mpr (ht h))) (htm i h)
    · simp only [Finset.card_union_of_disjoint hst, hsc, htc, cycleMatchingNumber, hd.cycleType,
        Multiset.map_add, Multiset.sum_add]

/-- A permutation monomial with edge moduli in the unit interval is bounded by
the product of squared edge moduli along one matching of the full cycle-type size. -/
theorem exists_dominating_matching (σ : Perm ι) (w : ι → ℝ)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) :
    ∃ s : Finset ι, IsMatching σ s ∧ s.card = cycleMatchingNumber σ ∧
      (∏ i, w i) ≤ (∏ i ∈ s, w i) ^ 2 := by
  classical
  obtain ⟨s, _, hm, hcard⟩ := exists_cycle_matching σ
  let t := s.map σ.toEmbedding
  have ht (i : ι) : i ∈ t ↔ ∃ j ∈ s, σ j = i := Finset.mem_map
  have hmt : IsMatching σ t := by
    intro i hi hnext
    obtain ⟨j, hj, rfl⟩ := (ht i).mp hi
    obtain ⟨k, hk, hkj⟩ := (ht (σ (σ j))).mp hnext
    exact hm j hj (σ.injective hkj ▸ hk)
  have hd : Disjoint s t := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hit
    obtain ⟨j, hj, rfl⟩ := (ht i).mp hit
    exact hm j hj hi
  let edgeProd := fun (u : Finset ι) => ∏ i ∈ u, w i
  have hrest : edgeProd (s ∪ t)ᶜ ≤ 1 :=
    Finset.prod_le_one (fun i _ => h0 i) (fun i _ => h1 i)
  have hsplit : (∏ i, w i) ≤ edgeProd s * edgeProd t := by
    have hle := mul_le_mul_of_nonneg_left hrest (Finset.prod_nonneg (s := s ∪ t) (fun i _ => h0 i))
    calc
      (∏ i, w i) = edgeProd (s ∪ t) * edgeProd (s ∪ t)ᶜ := (Finset.prod_mul_prod_compl _ _).symm
      _ ≤ edgeProd (s ∪ t) := by simpa only [mul_one] using hle
      _ = edgeProd s * edgeProd t := Finset.prod_union hd
  have hS : 0 ≤ edgeProd s := Finset.prod_nonneg (fun i _ => h0 i)
  have hT : 0 ≤ edgeProd t := Finset.prod_nonneg (fun i _ => h0 i)
  rcases le_total (edgeProd s) (edgeProd t) with h | h
  · refine ⟨t, hmt, (Finset.card_map _).trans hcard, hsplit.trans ?_⟩
    simpa only [sq] using mul_le_mul_of_nonneg_right h hT
  · refine ⟨s, hm, hcard, hsplit.trans ?_⟩
    simpa only [sq] using mul_le_mul_of_nonneg_left h hS


/-- A nonidentity permutation has at least one alternating edge. -/
theorem matchingNumber_pos {σ : Perm ι} (hσ : σ ≠ 1) : 0 < cycleMatchingNumber σ := by
  obtain ⟨l, hl⟩ := Multiset.exists_mem_of_ne_zero (fun h => hσ (Perm.cycleType_eq_zero.mp h))
  have hlen := Perm.two_le_of_mem_cycleType hl
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (Multiset.mem_map_of_mem (fun n : ℕ => n / 2) hl)
  unfold cycleMatchingNumber
  rw [ht, Multiset.sum_cons]
  change 0 < l / 2 + t.sum
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- Reindex the submitted matching product inequality on an arbitrary finset. -/
private theorem weighted_matching_product (s : Finset ι) (w : ι → ℝ)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) :
    1 + ((2 : ℝ) ^ s.card - 1) * (∏ i ∈ s, w i) ≤ ∏ i ∈ s, (1 + w i) := by
  classical
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hp (v : ι → ℝ) : (∏ j, v (e j)) = ∏ i ∈ s, v i :=
    (e.prod_comp (fun i : s => v i)).trans (Finset.prod_coe_sort s v)
  have h := UniversalMatching.matching_lieb_bound s.card (fun j => w (e j))
    (fun j => h0 (e j)) (fun j => h1 (e j))
  simpa only [hp w, hp (fun i => 1 + w i)] using h

omit [DecidableEq ι] in
/-- The two-by-two principal quadratic form bounds each entry of a PSD
correlation matrix. -/
theorem norm_entry_le_one (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (i j : ι) : ‖A i j‖ ≤ 1 := by
  let e : Fin 2 → ι := ![i, j]
  let v : Fin 2 → ℂ := ![-A i j, 1]
  have hji : A j i = star (A i j) := (hA.isHermitian.apply j i).symm
  have hform : dotProduct (star v) ((A.submatrix e e).mulVec v) = 1 - (Complex.normSq (A i j) : ℂ) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, e, v, Matrix.submatrix_apply,
      hdiag, hji, Complex.star_def, Complex.normSq_eq_conj_mul_self, sub_eq_add_neg, add_comm]
  have hpos := (hA.submatrix e).re_dotProduct_nonneg v
  rw [hform] at hpos
  change 0 ≤ (1 - (Complex.normSq (A i j) : ℂ)).re at hpos
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hpos
  nlinarith [norm_nonneg (A i j)]

/-- The specialization of Lieb's block-permanent inequality to disjoint
two-by-two principal blocks of a correlation matrix. -/
def LiebMatchingBound (A : Matrix ι ι ℂ) : Prop :=
  ∀ (σ : Perm ι) (s : Finset ι), IsMatching σ s →
    (∏ i ∈ s, (1 + ‖A i (σ i)‖ ^ 2)) ≤ A.permanent.re

/-- The single-permutation hypothesis of the submitted criterion follows from
Lieb's matching block bound for every PSD correlation matrix. -/
theorem single_permutation_bound (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) (hLieb : LiebMatchingBound A) (σ : Perm ι) (hσ : σ ≠ 1) :
    ‖∏ i, A i (σ i)‖ ≤ (A.permanent.re - 1) / ((2 : ℝ) ^ cycleMatchingNumber σ - 1) := by
  classical
  let w := fun i => ‖A i (σ i)‖
  have h0 : ∀ i, 0 ≤ w i := fun _ => norm_nonneg _
  have h1 : ∀ i, w i ≤ 1 := fun i => norm_entry_le_one A hA hdiag i (σ i)
  obtain ⟨s, hmatch, hcard, hmono⟩ := exists_dominating_matching σ w h0 h1
  have hweighted := weighted_matching_product s (fun i => w i ^ 2)
    (fun _ => sq_nonneg _) (fun i => pow_le_one₀ (h0 i) (h1 i))
  have hblock := hLieb σ s hmatch
  have hL : 1 + ((2 : ℝ) ^ cycleMatchingNumber σ - 1) * (∏ i ∈ s, w i) ^ 2 ≤ A.permanent.re := by
    rw [← hcard, ← Finset.prod_pow]
    exact hweighted.trans hblock
  have hden : 0 < (2 : ℝ) ^ cycleMatchingNumber σ - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (matchingNumber_pos hσ).ne')
  rw [Complex.norm_prod, le_div_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_left hmono hden.le
  change (∏ i, w i) * ((2 : ℝ) ^ cycleMatchingNumber σ - 1) ≤ A.permanent.re - 1
  linarith only [hmul, hL]

end PDMatchingMatrix

#print axioms PDMatchingMatrix.exists_cycle_matching
#print axioms PDMatchingMatrix.exists_dominating_matching
#print axioms PDMatchingMatrix.matchingNumber_pos
#print axioms PDMatchingMatrix.norm_entry_le_one
#print axioms PDMatchingMatrix.single_permutation_bound

