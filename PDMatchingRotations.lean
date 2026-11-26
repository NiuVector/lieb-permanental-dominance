import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace UniversalMatching

private theorem prod_translate {n : ℕ} [NeZero n] (w : ZMod n → ℝ) (d : ZMod n) :
    (∏ i, w (i + d)) = ∏ i, w i := Equiv.prod_comp (Equiv.addRight d) w

/-- Starting at `t`, take the two edges of the three-vertex path and then pair the remaining
`2*k` successive vertices. The path receives its three-halves weight and each pair its square. -/
noncomputable def oddRotationWeight (k : ℕ) (w : ZMod (2 * k + 3) → ℝ)
    (t : ZMod (2 * k + 3)) : ℝ :=
  (w t * w (t + 1)) * Real.sqrt (w t * w (t + 1)) *
    ∏ j : Fin k, w (t + (3 + 2 * (j.val : ZMod (2 * k + 3)))) ^ 2

private theorem oddRotationWeight_nonneg (k : ℕ) (w : ZMod (2 * k + 3) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (t : ZMod (2 * k + 3)) : 0 ≤ oddRotationWeight k w t :=
  mul_nonneg (mul_nonneg (mul_nonneg (hw _) (hw _)) (Real.sqrt_nonneg _))
    (Finset.prod_nonneg (fun _ _ => sq_nonneg _))

/-- The product of all rotations recovers exactly the cycle product raised to the cycle length. -/
theorem oddRotationWeight_product (k : ℕ) (w : ZMod (2 * k + 3) → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∏ t, oddRotationWeight k w t) = (∏ i, w i) ^ (2 * k + 3) := by
  let P := ∏ i, w i
  let u (t : ZMod (2 * k + 3)) := w t * w (t + 1)
  let d (j : Fin k) : ZMod (2 * k + 3) := 3 + 2 * (j.val : ZMod (2 * k + 3))
  have hP : 0 ≤ P := Finset.prod_nonneg (fun i _ => hw i)
  have hu (t) : 0 ≤ u t := mul_nonneg (hw _) (hw _)
  have hprod : (∏ t, u t) = P ^ 2 := by
    dsimp only [u, P]
    rw [Finset.prod_mul_distrib, prod_translate w 1, sq]
  have hroot : (∏ t, Real.sqrt (u t)) = P := by
    apply (sq_eq_sq₀ (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)) hP).mp
    calc
      (∏ t, Real.sqrt (u t)) ^ 2 = ∏ t, Real.sqrt (u t) ^ 2 := by rw [Finset.prod_pow]
      _ = ∏ t, u t := Finset.prod_congr rfl (fun t _ => Real.sq_sqrt (hu t))
      _ = P ^ 2 := hprod
  have hpairs : (∏ t, ∏ j : Fin k, w (t + d j) ^ 2) = P ^ (2 * k) := by
    rw [Finset.prod_comm]
    calc
      (∏ j : Fin k, ∏ t, w (t + d j) ^ 2) = ∏ _j : Fin k, P ^ 2 := by
        apply Finset.prod_congr rfl
        intro j _
        rw [Finset.prod_pow, prod_translate w (d j)]
      _ = P ^ (2 * k) := by simp [pow_mul]
  change (∏ t, (u t * Real.sqrt (u t)) * ∏ j : Fin k, w (t + d j) ^ 2) = P ^ (2 * k + 3)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hprod, hroot, hpairs, pow_add]
  ring

/-- One rotated tiling controls the full monomial of every odd cycle, including zero weights. -/
theorem exists_oddRotationWeight_ge_product (k : ℕ) (w : ZMod (2 * k + 3) → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ t, (∏ i, w i) ≤ oddRotationWeight k w t := by
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod (2 * k + 3)))
    (oddRotationWeight k w) Finset.univ_nonempty
  refine ⟨t, le_of_pow_le_pow_left₀ (n := 2 * k + 3) (by omega) (oddRotationWeight_nonneg k w hw t) ?_⟩
  rw [← oddRotationWeight_product k w hw]
  calc
    (∏ s, oddRotationWeight k w s) ≤ ∏ _s : ZMod (2 * k + 3), oddRotationWeight k w t :=
      Finset.prod_le_prod (fun s _ => oddRotationWeight_nonneg k w hw s) ht
    _ = oddRotationWeight k w t ^ (2 * k + 3) := by simp [ZMod.card]

/-- Translation preserves distinct labels in one complete set of natural representatives. -/
theorem oddOffset_injOn (k : ℕ) (t : ZMod (2 * k + 3)) :
    Set.InjOn (fun n : ℕ => t + (n : ZMod (2 * k + 3))) (Set.Iio (2 * k + 3)) := by
  intro a ha b hb h
  have hval := congrArg ZMod.val (add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

/-- Every residual pair is disjoint from the first three vertices. -/
theorem oddPair_disjoint_path {ι : Type*} [DecidableEq ι] (k : ℕ) (v : ℕ → ι)
    (hv : Set.InjOn v (Set.Iio (2 * k + 3))) (j : Fin k) :
    Disjoint ({v (3 + 2 * j.val), v (4 + 2 * j.val)} : Finset ι) {v 0, v 1, v 2} := by
  apply Finset.disjoint_left.mpr
  intro a hpair hpath
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpair hpath
  have hj := j.isLt
  rcases hpair with rfl | rfl <;> rcases hpath with h | h | h <;>
    have he := hv (show _ < 2 * k + 3 by omega) (show _ < 2 * k + 3 by omega) h <;> omega

/-- Distinct residual pairs use distinct vertices. -/
theorem oddPairs_pairwise_disjoint {ι : Type*} [DecidableEq ι] (k : ℕ) (v : ℕ → ι)
    (hv : Set.InjOn v (Set.Iio (2 * k + 3))) :
    Pairwise fun i j : Fin k => Disjoint
      ({v (3 + 2 * i.val), v (4 + 2 * i.val)} : Finset ι)
      {v (3 + 2 * j.val), v (4 + 2 * j.val)} := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro a hi hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  have hi' := i.isLt
  have hj' := j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases hi with rfl | rfl <;> rcases hj with h | h <;>
    have he := hv (show _ < 2 * k + 3 by omega) (show _ < 2 * k + 3 by omega) h <;> omega

end UniversalMatching

