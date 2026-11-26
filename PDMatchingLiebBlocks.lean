import PDMatchingMatrix

/-! # From Lieb's two-block inequality to matching blocks

The hypothesis `PrincipalSplitBound` has the usual two-principal-block form.
The lemmas below calculate the one- and two-vertex permanents and iterate
this bound over an arbitrary matching.
-/

open scoped BigOperators ComplexOrder
open Equiv

namespace PDMatchingMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real part of the permanent of the principal submatrix on `s`. -/
noncomputable def principalPermanent (A : Matrix ι ι ℂ) (s : Finset ι) : ℝ :=
  (A.submatrix ((↑) : s → ι) ((↑) : s → ι)).permanent.re

/-- Lieb's two-block inequality, applied to principal submatrices of `A`. -/
def PrincipalSplitBound (A : Matrix ι ι ℂ) : Prop :=
  ∀ s t : Finset ι, Disjoint s t →
    principalPermanent A s * principalPermanent A t ≤ principalPermanent A (s ∪ t)

/-- A simultaneous relabeling of rows and columns preserves the permanent. -/
theorem permanent_submatrix_equiv {κ : Type*} [DecidableEq κ] [Fintype κ]
    (e : κ ≃ ι) (A : Matrix ι ι ℂ) : (A.submatrix e e).permanent = A.permanent := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Matrix.submatrix_apply]

@[simp] theorem principalPermanent_univ (A : Matrix ι ι ℂ) :
    principalPermanent A Finset.univ = A.permanent.re := by
  let e : (Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i)
  exact congrArg Complex.re (permanent_submatrix_equiv e A)

omit [Fintype ι] in
@[simp] theorem principalPermanent_empty (A : Matrix ι ι ℂ) :
    principalPermanent A ∅ = 1 := by
  simp [principalPermanent, Matrix.permanent_isEmpty]

omit [Fintype ι] in
@[simp] theorem principalPermanent_singleton (A : Matrix ι ι ℂ) (i : ι) :
    principalPermanent A {i} = (A i i).re := by
  unfold principalPermanent
  rw [Matrix.permanent_eq_elem_of_subsingleton _ (⟨i, by simp⟩ : ({i} : Finset ι))]
  rfl

private theorem permanent_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.permanent = A 0 0 * A 1 1 + A 1 0 * A 0 1 := by
  have hne : (1 : Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp at h0
  have hperms : ({1, Equiv.swap 0 1} : Finset (Perm (Fin 2))) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [Matrix.permanent, ← hperms, Finset.sum_pair hne]
  simp [Fin.prod_univ_two]

omit [Fintype ι] in
theorem principalPermanent_pair (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hdiag : ∀ i, A i i = 1) {i j : ι} (hij : i ≠ j) :
    principalPermanent A {i, j} = 1 + ‖A i j‖ ^ 2 := by
  classical
  let f : Fin 2 → ({i, j} : Finset ι) := ![⟨i, by simp⟩, ⟨j, by simp⟩]
  have hinj : Function.Injective f := by
    intro a b hab
    have hh := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm hij]
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rcases Finset.mem_insert.mp hx with h | h
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext (Finset.mem_singleton.mp h).symm⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let B := A.submatrix ((↑) : ({i, j} : Finset ι) → ι) ((↑) : ({i, j} : Finset ι) → ι)
  change B.permanent.re = _
  rw [← permanent_submatrix_equiv e B, permanent_two]
  change (A i i * A j j + A j i * A i j).re = _
  rw [hdiag, hdiag, ← hA.apply j i, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  simp only [one_mul, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [Fintype ι] in
theorem one_le_principalPermanent (A : Matrix ι ι ℂ) (hdiag : ∀ i, A i i = 1)
    (hSplit : PrincipalSplitBound A) (s : Finset ι) : 1 ≤ principalPermanent A s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := hSplit {i} s (Finset.disjoint_singleton_left.mpr hi)
    simpa [hdiag] using (show principalPermanent A {i} * 1 ≤ principalPermanent A ({i} ∪ s) from
      (mul_le_mul_of_nonneg_left ih (by simp [hdiag])).trans h)

omit [Fintype ι] in
/-- For unit diagonal, Lieb's inequality makes the principal permanent monotone. -/
theorem principalPermanent_mono (A : Matrix ι ι ℂ) (hdiag : ∀ i, A i i = 1)
    (hSplit : PrincipalSplitBound A) {s t : Finset ι} (hst : s ⊆ t) :
    principalPermanent A s ≤ principalPermanent A t := by
  have h0 := zero_le_one.trans (one_le_principalPermanent A hdiag hSplit s)
  have hrest := one_le_principalPermanent A hdiag hSplit (t \ s)
  calc
    principalPermanent A s ≤ principalPermanent A s * principalPermanent A (t \ s) :=
      le_mul_of_one_le_right h0 hrest
    _ ≤ principalPermanent A (s ∪ (t \ s)) := hSplit _ _ Finset.disjoint_sdiff
    _ = principalPermanent A t := by rw [Finset.union_sdiff_of_subset hst]

omit [Fintype ι] in
private theorem matching_pairs_disjoint {σ : Perm ι} {s : Finset ι} (h : IsMatching σ s)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    Disjoint ({i, σ i} : Finset ι) {j, σ j} := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl
  · exact hy.elim hne (fun he => h j hj (he ▸ hi))
  · exact hy.elim (fun he => h i hi (he.symm ▸ hj)) (fun he => hne (σ.injective he))

omit [Fintype ι] in
/-- Taking a partition of a principal submatrix into disjoint blocks gives
a product bound for all block sizes, including nonuniform partitions. -/
theorem prod_principalPermanent_le_on {κ : Type*} (A : Matrix ι ι ℂ) (hdiag : ∀ i, A i i = 1)
    (hSplit : PrincipalSplitBound A) (s : Finset κ) (blocks : κ → Finset ι)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (blocks i) (blocks j))
    {u : Finset ι} (hu : ∀ i ∈ s, blocks i ⊆ u) :
    (∏ i ∈ s, principalPermanent A (blocks i)) ≤ principalPermanent A u := by
  classical
  have hpart (t : Finset κ) (ht : t ⊆ s) :
      (∏ i ∈ t, principalPermanent A (blocks i)) ≤ principalPermanent A (t.biUnion blocks) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have ht' : t ⊆ s := (Finset.subset_insert i t).trans ht
      have hd' : Disjoint (blocks i) (t.biUnion blocks) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        exact hd i (ht (Finset.mem_insert_self _ _)) j (ht' hj) (fun he => hi (he.symm ▸ hj))
      rw [Finset.prod_insert hi, Finset.biUnion_insert]
      exact (mul_le_mul_of_nonneg_left (ih ht') (zero_le_one.trans
        (one_le_principalPermanent A hdiag hSplit (blocks i)))).trans (hSplit _ _ hd')
  exact (hpart s Finset.Subset.rfl).trans <|
    principalPermanent_mono A hdiag hSplit (Finset.biUnion_subset.mpr hu)

theorem prod_principalPermanent_le {κ : Type*} (A : Matrix ι ι ℂ) (hdiag : ∀ i, A i i = 1)
    (hSplit : PrincipalSplitBound A) (s : Finset κ) (blocks : κ → Finset ι)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (blocks i) (blocks j)) :
    (∏ i ∈ s, principalPermanent A (blocks i)) ≤ A.permanent.re := by
  simpa only [principalPermanent_univ] using
    prod_principalPermanent_le_on A hdiag hSplit s blocks hd (fun i _ => Finset.subset_univ (blocks i))

omit [Fintype ι] in
/-- The matching estimate on any principal submatrix containing all selected vertices. -/
theorem matching_bound_on (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 1)
    (hSplit : PrincipalSplitBound A) (σ : Perm ι) {s u : Finset ι} (hs : IsMatching σ s)
    (hstarts : s ⊆ u) (hends : s.map σ.toEmbedding ⊆ u) :
    (∏ i ∈ s, (1 + ‖A i (σ i)‖ ^ 2)) ≤ principalPermanent A u := by
  classical
  calc
    (∏ i ∈ s, (1 + ‖A i (σ i)‖ ^ 2)) = ∏ i ∈ s, principalPermanent A {i, σ i} := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ σ i := fun he => hs i hi (he ▸ hi)
      exact (principalPermanent_pair A hA hdiag hne).symm
    _ ≤ _ := by
      apply prod_principalPermanent_le_on A hdiag hSplit s (fun i => {i, σ i})
        (fun _ hi _ hj hij => matching_pairs_disjoint hs hi hj hij)
      intro i hi x hx
      rcases Finset.mem_insert.mp hx with he | he
      · exact he ▸ hstarts hi
      · obtain rfl := Finset.mem_singleton.mp he
        exact hends (Finset.mem_map.mpr ⟨i, hi, rfl⟩)

/-- Iterating Lieb's two-block inequality proves its matching specialization. -/
theorem liebMatchingBound_of_principalSplit (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hdiag : ∀ i, A i i = 1) (hSplit : PrincipalSplitBound A) : LiebMatchingBound A := by
  intro σ s hs
  simpa only [principalPermanent_univ] using
    matching_bound_on A hA hdiag hSplit σ hs (Finset.subset_univ s) (Finset.subset_univ _)

end PDMatchingMatrix

#print axioms PDMatchingMatrix.principalPermanent_pair
#print axioms PDMatchingMatrix.principalPermanent_mono
#print axioms PDMatchingMatrix.prod_principalPermanent_le_on
#print axioms PDMatchingMatrix.matching_bound_on
#print axioms PDMatchingMatrix.prod_principalPermanent_le
#print axioms PDMatchingMatrix.liebMatchingBound_of_principalSplit

