import PDMatchingFamilies
import Mathlib.Algebra.Field.ZMod
import PDMatchingHomogeneous
import PDMatchingPointwise

/-! # The normalized four-dimensional character row of AGL(1,5)

For the five-point affine action the standard row is the permutation character
minus the trivial character. Its normalized coefficients are 1 at the identity,
-1/4 on the four nonzero translations and 0 at every other element.
-/

open scoped BigOperators ComplexOrder
open Equiv UniversalMatching PDMatchingMatrix

namespace PDMatchingF20

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev F := ZMod 5
abbrev G := affineLineGroup F

private def affineElement (p : Fˣ × F) : G :=
  ⟨affineLinePerm F p.1 p.2 p.1.ne_zero, affineLinePerm_mem F p.1 p.2 p.1.ne_zero⟩

private theorem affineElement_bijective : Function.Bijective affineElement := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    have hz := congrArg (fun g : G => g.val 0) h
    have ho := congrArg (fun g : G => g.val 1) h
    change (a:F)*0+b=(c:F)*0+d at hz
    change (a:F)*1+b=(c:F)*1+d at ho
    have hbd : b=d := by simpa using hz
    subst d
    have hac : (a:F)=(c:F) := add_right_cancel (by simpa only [mul_one] using ho)
    exact Prod.ext (Units.ext hac) rfl
  · intro g
    obtain ⟨a,b,ha,hg⟩ := g.property
    refine ⟨(Units.mk0 a ha,b), Subtype.ext (Equiv.ext (fun x => ?_))⟩
    exact (hg x).symm

/-- The actual affine transformation enumerated by its slope and translation. -/
noncomputable def affineParameters : Fˣ × F ≃ G := Equiv.ofBijective affineElement affineElement_bijective

theorem group_card : Fintype.card G = 20 := by
  rw [← Fintype.card_congr affineParameters, Fintype.card_prod, Fintype.card_units, ZMod.card]

/-- The permutation character minus the trivial character, divided by the dimension four. -/
noncomputable def standardCoefficient (g : G) : ℂ :=
  (((Finset.univ.filter (fun x : F => g.val x = x)).card : ℂ) - 1) / 4

theorem standardCoefficient_parameters (a : Fˣ) (b : F) :
    standardCoefficient (affineParameters (a,b)) =
      if a = 1 then (if b = 0 then 1 else -(1 / 4 : ℂ)) else 0 := by
  have hcount : ∀ u v : F, (Finset.univ.filter (fun x : F => u*x+v=x)).card =
      if u=1 then (if v=0 then 5 else 0) else 1 := by decide
  change (((Finset.univ.filter (fun x : F => (a:F)*x+b=x)).card : ℂ) - 1) / 4 = _
  rw [hcount]
  by_cases ha : a=1
  · subst a
    by_cases hb : b=0 <;> norm_num [hb]
  · have hav : (a:F) ≠ 1 := fun h => ha (Units.ext h)
    norm_num [ha,hav]

/-- The five-point generalized matrix function with the normalized standard-character row. -/
noncomputable def standardMatrixFunction (A : Matrix F F ℂ) : ℂ :=
  ∑ g : G, standardCoefficient g * (∏ x, A x (g.val x))

theorem standardMatrixFunction_eq_translations (A : Matrix F F ℂ) :
    standardMatrixFunction A = (∏ x, A x x) +
      ∑ b ∈ Finset.univ.erase (0 : F), (-(1 / 4) : ℂ) * ∏ x, A x (x+b) := by
  classical
  unfold standardMatrixFunction

  rw [← Equiv.sum_comp affineParameters (fun g : G => standardCoefficient g * ∏ x, A x (g.val x))]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (1 : Fˣ)]
  · have hre : (∑ b : F, standardCoefficient (affineParameters (1,b)) *
        ∏ x, A x ((affineParameters (1,b)).val x)) =
        ∑ b : F, (if b=0 then (1:ℂ) else -(1/4)) * ∏ x, A x (x+b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [standardCoefficient_parameters, if_pos rfl]
      change _ * (∏ x, A x ((1:F)*x+b)) = _
      simp only [one_mul]
    rw [hre, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    simp only [eq_self, if_true, add_zero, one_mul]
    congr 1
  · intro a _ ha
    simp [standardCoefficient_parameters, ha]
  · simp

private theorem nonidentity_monomial_bound (A : Matrix F F ℂ) (hA : A.PosSemidef)
    (hs : PrincipalSplitBound A) (σ : Perm F) (hσ : σ ≠ 1) :
    (∏ i, (A i i).re) + ‖∏ i, A i (σ i)‖ ≤ A.permanent.re := by
  have hc (B : Matrix F F ℂ) (hB : B.PosSemidef) (hd : ∀ i, B i i=1) (hS : PrincipalSplitBound B) :
      1 + (1 : ℝ) * ‖∏ i, B i (σ i)‖ ≤ B.permanent.re := by
    have hm := matching_on_support B hB hd hS σ
    have hmono := principalPermanent_mono B hd hS (Finset.subset_univ σ.support)
    rw [principalPermanent_univ] at hmono
    rw [movedMonomial_eq_norm B hd σ] at hm
    have hk := matchingNumber_pos hσ
    have hpow : (2 : ℝ)^1 ≤ 2 ^ cycleMatchingNumber σ :=
      pow_le_pow_right₀ (by norm_num) hk
    have hm' := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 ^ cycleMatchingNumber σ - 1 by
      norm_num at hpow
      linarith) (norm_nonneg (∏ i, B i (σ i)))
    linarith only [hm'.trans (by linarith only [hm,hmono] :
      ((2:ℝ)^cycleMatchingNumber σ-1)*‖∏i,B i (σ i)‖ ≤ B.permanent.re-1)]
  simpa only [one_mul] using monomial_bound_of_correlation σ 1 hc A hA hs

/-- The normalized four-dimensional row is dominated on actual five-by-five PSD matrices. -/
theorem standardMatrixFunction_dominance (A : Matrix F F ℂ) (hA : A.PosSemidef)
    (hs : PrincipalSplitBound A) : ‖standardMatrixFunction A‖ ≤ A.permanent.re := by
  classical
  let D := ∏ i, (A i i).re
  have hdiag : ‖∏ i, A i i‖ = D := by
    rw [Complex.norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    have hre := Complex.conj_eq_iff_re.mp (hA.isHermitian.apply i i)
    calc
      ‖A i i‖ = ‖((A i i).re : ℂ)‖ := congrArg (fun z : ℂ => ‖z‖) hre.symm
      _ = (A i i).re := Complex.norm_of_nonneg (diag_re_nonneg A hA i)
  have hbound (b : F) (hb : b ≠ 0) : ‖∏ x, A x (x+b)‖ ≤ A.permanent.re - D := by
    have hne : Equiv.addRight b ≠ 1 := by
      intro h
      have hh := Equiv.congr_fun h 0
      change 0 + b = 0 at hh
      exact hb (by simpa using hh)
    have hm := nonidentity_monomial_bound A hA hs (Equiv.addRight b) hne
    change D + ‖∏ x, A x (x+b)‖ ≤ A.permanent.re at hm
    linarith only [hm]
  have hsum : (∑ b ∈ Finset.univ.erase (0 : F), (1 / 4 : ℝ) * ‖∏ x, A x (x+b)‖) ≤
      A.permanent.re - D := by
    calc
      _ ≤ ∑ _b ∈ Finset.univ.erase (0 : F), (1 / 4 : ℝ) * (A.permanent.re - D) := by
        apply Finset.sum_le_sum
        intro b hb
        exact mul_le_mul_of_nonneg_left (hbound b (Finset.mem_erase.mp hb).1) (by norm_num)
      _ = _ := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), ZMod.card]
  rw [standardMatrixFunction_eq_translations]
  calc
    _ ≤ ‖∏ x, A x x‖ +
        ‖∑ b ∈ Finset.univ.erase (0 : F), (-(1/4) : ℂ) * ∏ x, A x (x+b)‖ := norm_add_le _ _
    _ ≤ D + ∑ b ∈ Finset.univ.erase (0 : F), (1 / 4 : ℝ) * ‖∏ x, A x (x+b)‖ := by
      rw [hdiag]
      apply add_le_add_left
      refine (norm_sum_le _ _).trans_eq ?_
      simp [norm_mul, norm_div]
    _ ≤ _ := by linarith only [hsum]

/-- Coordinates on functions modulo constants, using the value at zero as reference. -/
abbrev NonzeroPoint := {x : F // x ≠ 0}

private def zeroExtend (v : NonzeroPoint → ℂ) (x : F) : ℂ :=
  if hx : x=0 then 0 else v ⟨x,hx⟩

private lemma zeroExtend_add (v w : NonzeroPoint → ℂ) (x : F) :
    zeroExtend (v+w) x = zeroExtend v x + zeroExtend w x := by
  by_cases hx : x=0 <;> simp [zeroExtend,hx]

private lemma zeroExtend_smul (c : ℂ) (v : NonzeroPoint → ℂ) (x : F) :
    zeroExtend (c • v) x = c • zeroExtend v x := by
  by_cases hx : x=0 <;> simp [zeroExtend,hx]

private def standardAction (g : G) : Module.End ℂ (NonzeroPoint → ℂ) where
  toFun v i := zeroExtend v (g.val.symm i) - zeroExtend v (g.val.symm 0)
  map_add' v w := by
    funext i
    simp only [zeroExtend_add, Pi.add_apply]
    abel
  map_smul' c v := by
    funext i
    simp only [zeroExtend_smul, RingHom.id_apply, Pi.smul_apply, smul_sub]

private lemma zeroExtend_action (g : G) (v : NonzeroPoint → ℂ) (x : F) :
    zeroExtend (standardAction g v) x = zeroExtend v (g.val.symm x) - zeroExtend v (g.val.symm 0) := by
  by_cases hx : x=0
  · subst x
    simp [zeroExtend]
  · rw [zeroExtend, dif_neg hx]
    rfl

private def standardRepresentation : Representation ℂ G (NonzeroPoint → ℂ) where
  toFun := standardAction
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    change zeroExtend v i.val - zeroExtend v 0 = v i
    simp [zeroExtend,i.property]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext i
    change zeroExtend v (h.val.symm (g.val.symm i)) - zeroExtend v (h.val.symm (g.val.symm 0)) =
      zeroExtend (standardAction h v) (g.val.symm i) - zeroExtend (standardAction h v) (g.val.symm 0)
    rw [zeroExtend_action,zeroExtend_action]
    abel

/-- The four-dimensional quotient of the five-point permutation representation by constants. -/
noncomputable def standardFDRep : FDRep ℂ G := FDRep.of standardRepresentation

theorem standardFDRep_dim : Module.finrank ℂ standardFDRep = 4 := by
  change Module.finrank ℂ (NonzeroPoint → ℂ) = 4
  rw [Module.finrank_fintype_fun_eq_card]
  decide

private lemma zeroExtend_single (j : NonzeroPoint) (x : F) :
    zeroExtend (Pi.single j (1 : ℂ)) x = if x=j.val then 1 else 0 := by
  by_cases hx : x=0
  · subst x
    simp [zeroExtend,Ne.symm j.property]
  · by_cases h : x=j.val
    · subst x
      simp [zeroExtend,j.property]
    · have hne : (⟨x,hx⟩ : NonzeroPoint) ≠ j := fun he => h (congrArg Subtype.val he)
      simp [zeroExtend,hx,h,Pi.single_apply,hne,hne.symm]

/-- Trace of the standard representation computed in its four-coordinate basis. -/
theorem standardFDRep_char (g : G) :
    standardFDRep.character g = ((Finset.univ.filter (fun x : F => g.val x = x)).card : ℂ) - 1 := by
  change LinearMap.trace ℂ (NonzeroPoint → ℂ) (standardAction g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ NonzeroPoint)]
  have hentry (j : NonzeroPoint) :
      LinearMap.toMatrix (Pi.basisFun ℂ NonzeroPoint) (Pi.basisFun ℂ NonzeroPoint) (standardAction g) j j =
        (if j.val=g.val j then (1:ℂ) else 0) - (if 0=g.val j then 1 else 0) := by
    simp only [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
    change zeroExtend (Pi.single j 1) (g.val.symm j) - zeroExtend (Pi.single j 1) (g.val.symm 0) = _
    simp only [zeroExtend_single,Equiv.symm_apply_eq]
  simp only [Matrix.trace,Matrix.diag,hentry]
  have hcount : ∀ a b : F, a≠0 →
      (∑ j : NonzeroPoint, ((if j.val=a*j.val+b then (1:ℤ) else 0) -
        (if 0=a*j.val+b then 1 else 0))) =
      ((Finset.univ.filter (fun x : F => a*x+b=x)).card:ℤ)-1 := by decide
  obtain ⟨a,b,ha,hg⟩ := g.property
  simp only [hg]
  have h := congrArg (fun z : ℤ => (z : ℂ)) (hcount a b ha)
  simpa only [Int.cast_sum,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_natCast] using h

/-- The generalized matrix function for the actual four-dimensional representation. -/
theorem standardFDRep_dominance (A : Matrix F F ℂ) (hA : A.PosSemidef) (hs : PrincipalSplitBound A) :
    ‖normalizedCharacterSum (affineLineGroup F).subtype standardFDRep A‖ ≤ A.permanent.re := by
  have hfun : normalizedCharacterSum (affineLineGroup F).subtype standardFDRep A = standardMatrixFunction A := by
    unfold normalizedCharacterSum standardMatrixFunction
    apply Finset.sum_congr rfl
    intro g _
    rw [FDRep.char_one,standardFDRep_dim,standardFDRep_char]
    rfl
  rw [hfun]
  exact standardMatrixFunction_dominance A hA hs

/-- The unnormalized character takes the values 4, -1, and 0 on the three affine cases. -/
theorem standardFDRep_char_parameters (a : Fˣ) (b : F) :
    standardFDRep.character (affineParameters (a,b)) =
      if a=1 then (if b=0 then (4 : ℂ) else -1) else 0 := by
  have h : standardFDRep.character (affineParameters (a,b)) =
      4 * standardCoefficient (affineParameters (a,b)) := by
    rw [standardFDRep_char,standardCoefficient]
    ring
  rw [h,standardCoefficient_parameters]
  split_ifs <;> norm_num

/-- The character inner product numerator is the group order, giving norm squared one. -/
theorem standardFDRep_char_norm_square_sum :
    (∑ g : G, ‖standardFDRep.character g‖ ^ 2) = (20 : ℝ) := by
  classical
  rw [← Equiv.sum_comp affineParameters (fun g : G => ‖standardFDRep.character g‖ ^ 2)]
  rw [Fintype.sum_prod_type]
  simp_rw [standardFDRep_char_parameters]
  rw [Finset.sum_eq_single (1 : Fˣ)]
  · simp only [eq_self,if_true]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    have htail : (∑ b ∈ Finset.univ.erase (0 : F), ‖if b=0 then (4:ℂ) else -1‖ ^ 2) = 4 := by
      calc
        _ = ∑ _b ∈ Finset.univ.erase (0 : F), (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro b hb
          simp [show b ≠ 0 from (Finset.mem_erase.mp hb).1]
        _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), ZMod.card]
    rw [htail]
    norm_num
  · intro a _ ha
    simp [ha]
  · simp

end PDMatchingF20

#print axioms PDMatchingF20.group_card
#print axioms PDMatchingF20.standardCoefficient_parameters
#print axioms PDMatchingF20.standardMatrixFunction_eq_translations
#print axioms PDMatchingF20.standardMatrixFunction_dominance

#print axioms PDMatchingF20.standardFDRep_dim
#print axioms PDMatchingF20.standardFDRep_char
#print axioms PDMatchingF20.standardFDRep_dominance

#print axioms PDMatchingF20.standardFDRep_char_norm_square_sum

