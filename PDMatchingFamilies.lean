import PDMatchingGroup
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Matching-sum bounds for affine and projective permutation groups

The ground field may be any finite field. On its projective line, the point
at infinity is represented by the additional element of `Option K`.
-/

namespace UniversalMatching

section Arithmetic

private lemma affine_growth (k : ℕ) (hk : 10 ≤ k) : (3 * k + 1) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (3 * (k + 1) + 1) ^ 2 ≤ 2 * (3 * k + 1) ^ 2 := by
      nlinarith
    exact hstep.trans (by simpa only [pow_succ 2, Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

private lemma projective_growth (k : ℕ) (hk : 18 ≤ k) : (3 * k + 2) ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hstep : (3 * (18 + s + 1) + 2) ^ 3 ≤ 2 * (3 * (18 + s) + 2) ^ 3 := by
      nlinarith only [Nat.zero_le s, Nat.zero_le (s^2), Nat.zero_le (s^3)]
    exact hstep.trans (by simpa only [pow_succ 2, Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

end Arithmetic

section Affine

variable (K : Type*) [Field K]

/-- The permutation group of all maps `x ↦ a*x+b` with nonzero slope. -/
def affineLineGroup : Subgroup (Equiv.Perm K) where
  carrier := {g | ∃ a b : K, a ≠ 0 ∧ ∀ x, g x = a * x + b}
  one_mem' := ⟨1, 0, one_ne_zero, fun _ => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, b, ha, hf⟩ ⟨c, d, hc, hg⟩
    refine ⟨a * c, a * d + b, mul_ne_zero ha hc, fun x => ?_⟩
    change f (g x) = _
    rw [hf, hg]
    ring
  inv_mem' := by
    rintro g ⟨a, b, ha, hg⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun x => ?_⟩
    change g.symm x = _
    have hx : x = a * g.symm x + b := (g.apply_symm_apply x).symm.trans (hg _)
    calc
      g.symm x = a⁻¹ * ((a * g.symm x + b) - b) := by simp [← mul_assoc, ha]
      _ = a⁻¹ * x + -(a⁻¹ * b) := by rw [← hx]; ring


/-- The affine permutation belonging to a prescribed slope and intercept. -/
def affineLinePerm (a b : K) (ha : a ≠ 0) : Equiv.Perm K where
  toFun x := a*x+b
  invFun y := (y-b)/a
  left_inv x := by field_simp [ha]
  right_inv x := by field_simp [ha]

lemma affineLinePerm_mem (a b : K) (ha : a ≠ 0) :
    affineLinePerm K a b ha ∈ affineLineGroup K :=
  ⟨a,b,ha,fun _ => rfl⟩

variable [Fintype K] [DecidableEq K]
noncomputable instance : Fintype (affineLineGroup K) := Fintype.ofFinite _

omit [DecidableEq K] in
lemma affineLineGroup_card_le : Fintype.card (affineLineGroup K) ≤ (Fintype.card K) ^ 2 := by
  let ev : affineLineGroup K → K × K := fun g => (g.val 0, g.val 1)
  have hinj : Function.Injective ev := by
    intro g h hgh
    obtain ⟨a, b, _, hg⟩ := g.property
    obtain ⟨c, d, _, hh⟩ := h.property
    have hzero : g.val 0 = h.val 0 := congrArg Prod.fst hgh
    have hone : g.val 1 = h.val 1 := congrArg Prod.snd hgh
    have hbd : b = d := by simpa only [hg, hh, mul_zero, zero_add] using hzero
    have hac : a = c := by
      apply add_right_cancel (b := d)
      simpa only [hg, hh, mul_one, hbd] using hone
    apply Subtype.ext
    ext x
    rw [hg, hh, hac, hbd]
  simpa [pow_two] using Fintype.card_le_of_injective ev hinj

lemma affineLineGroup_support (g : affineLineGroup K) (hne : g ≠ 1) :
    Fintype.card K ≤ g.val.support.card + 1 := by
  obtain ⟨a, b, _, hg⟩ := g.property
  have hfix : g.val.supportᶜ.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hfx : g.val x = x := Equiv.Perm.not_mem_support.mp (Finset.mem_compl.mp hx)
    have hfy : g.val y = y := Equiv.Perm.not_mem_support.mp (Finset.mem_compl.mp hy)
    rw [hg] at hfx hfy
    have hprod : (a - 1) * (x - y) = 0 := by linear_combination hfx - hfy
    rcases mul_eq_zero.mp hprod with ha | hxy
    · have ha1 := sub_eq_zero.mp ha
      have hb : b = 0 := by simpa [ha1] using hfx
      exfalso
      apply hne
      apply Subtype.ext
      ext z
      simp [hg, ha1, hb]
    · exact sub_eq_zero.mp hxy
  have hcard := Finset.card_add_card_compl g.val.support
  omega

/-- For every finite field of size at least 29, the actual affine action
satisfies the matching-sum criterion. -/
theorem affineLine_reciprocalSum (hq : 29 ≤ Fintype.card K) :
    reciprocalSum (affineLineGroup K).subtype ≤ 1 := by
  let k := (Fintype.card K + 1) / 3
  have hk : 10 ≤ k := by dsimp [k]; omega
  have hqk : Fintype.card K ≤ 3 * k + 1 := by dsimp [k]; omega
  apply reciprocalSum_le_one_of_support (affineLineGroup K).subtype (k := k) (by omega)
  · exact (affineLineGroup_card_le K).trans
      ((Nat.pow_le_pow_left hqk 2).trans (affine_growth k hk))
  · intro g hne
    change 3 * (k - 1) < g.val.support.card
    have h := affineLineGroup_support K g hne
    dsimp [k]
    omega

end Affine


section Projective

variable {K : Type*} [Field K]

/-- Homogeneous coordinates on the projective line. -/
private def num : Option K → K
  | none => 1
  | some x => x

private def den : Option K → K
  | none => 0
  | some _ => 1

private lemma projective_ext {x y : Option K}
    (h : num x * den y = den x * num y) : x = y := by
  cases x <;> cases y <;> simp_all [num, den]

/-- The permutation realization of PGL(2,K). A representative nonsingular
matrix acts on normalized homogeneous coordinates up to a nonzero scalar. -/
def projectiveLineGroup (K : Type*) [Field K] : Subgroup (Equiv.Perm (Option K)) where
  carrier := {g | ∃ a b c d : K, a*d-b*c ≠ 0 ∧ ∀ x, ∃ s : K, s ≠ 0 ∧
    a*num x+b*den x = s*num (g x) ∧ c*num x+d*den x = s*den (g x)}
  one_mem' := ⟨1, 0, 0, 1, by simp, fun _ => ⟨1, one_ne_zero, by simp, by simp⟩⟩
  mul_mem' := by
    rintro f g ⟨a,b,c,d, hdet, hf⟩ ⟨e,h,i,j, hdet', hg⟩
    refine ⟨a*e+b*i, a*h+b*j, c*e+d*i, c*h+d*j, ?_, fun x => ?_⟩
    · convert mul_ne_zero hdet hdet' using 1
      ring
    · obtain ⟨t,ht,hxn,hxd⟩ := hg x
      obtain ⟨s,hs,hyn,hyd⟩ := hf (g x)
      refine ⟨t*s, mul_ne_zero ht hs, ?_, ?_⟩
      · change _ = t*s*num (f (g x))
        linear_combination a*hxn + b*hxd + t*hyn
      · change _ = t*s*den (f (g x))
        linear_combination c*hxn + d*hxd + t*hyd
  inv_mem' := by
    rintro f ⟨a,b,c,d,hdet,hf⟩
    refine ⟨d,-b,-c,a, ?_, fun y => ?_⟩
    · convert hdet using 1
      ring
    · obtain ⟨s,hs,hn,hd⟩ := hf (f.symm y)
      rw [f.apply_symm_apply] at hn hd
      refine ⟨(a*d-b*c)/s, div_ne_zero hdet hs, ?_, ?_⟩
      · change _ = (a*d-b*c)/s * num (f.symm y)
        field_simp [hs]
        linear_combination b*hd - d*hn
      · change _ = (a*d-b*c)/s * den (f.symm y)
        field_simp [hs]
        linear_combination c*hn - a*hd


private noncomputable def normalizePair (u v : K) : Option K := by
  classical
  exact if v = 0 then none else some (u / v)

private lemma normalizePair_spec (u v : K) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ u = s * num (normalizePair u v) ∧ v = s * den (normalizePair u v) := by
  by_cases hv : v = 0
  · refine ⟨u, huv.resolve_right (not_not_intro hv), ?_, ?_⟩ <;> simp [normalizePair, hv, num, den]
  · refine ⟨v, hv, ?_, ?_⟩
    · simp only [normalizePair, if_neg hv, num]
      field_simp
    · simp [normalizePair, hv, den]

private noncomputable def fractionalMap (a b c d : K) (x : Option K) : Option K :=
  normalizePair (a*num x+b*den x) (c*num x+d*den x)

private lemma fractionalMap_spec (a b c d : K) (hdet : a*d-b*c ≠ 0) (x : Option K) :
    ∃ s : K, s ≠ 0 ∧ a*num x+b*den x = s*num (fractionalMap a b c d x) ∧
      c*num x+d*den x = s*den (fractionalMap a b c d x) := by
  apply normalizePair_spec
  by_contra! h
  have hn : (a*d-b*c)*num x = 0 := by linear_combination d*h.1 - b*h.2
  have hd : (a*d-b*c)*den x = 0 := by linear_combination a*h.2 - c*h.1
  have hn0 := (mul_eq_zero.mp hn).resolve_left hdet
  have hd0 := (mul_eq_zero.mp hd).resolve_left hdet
  cases x <;> simp_all [num, den]

private lemma fractionalMap_leftInverse (a b c d : K) (hdet : a*d-b*c ≠ 0) :
    Function.LeftInverse (fractionalMap d (-b) (-c) a) (fractionalMap a b c d) := by
  intro x
  let y := fractionalMap a b c d x
  let z := fractionalMap d (-b) (-c) a y
  have hdet' : d*a-(-b)*(-c) ≠ 0 := by
    convert hdet using 1
    ring
  obtain ⟨s,hs,hxn,hxd⟩ := fractionalMap_spec a b c d hdet x
  obtain ⟨t,ht,hyn,hyd⟩ := fractionalMap_spec d (-b) (-c) a hdet' y
  change _ = s * num y at hxn
  change _ = s * den y at hxd
  change _ = t * num z at hyn
  change _ = t * den z at hyd
  have hn : (a*d-b*c)*num x = s*t*num z := by
    linear_combination d*hxn - b*hxd + s*hyn
  have hd : (a*d-b*c)*den x = s*t*den z := by
    linear_combination a*hxd - c*hxn + s*hyd
  have hc : (s*t)*(num z*den x - den z*num x) = 0 := by
    linear_combination num x*hd - den x*hn
  exact projective_ext (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (mul_ne_zero hs ht)))

/-- The permutation induced on the line by any nonsingular 2 × 2 matrix.
Its inverse is represented by the adjugate. -/
noncomputable def fractionalLinearPerm (a b c d : K) (hdet : a*d-b*c ≠ 0) :
    Equiv.Perm (Option K) where
  toFun := fractionalMap a b c d
  invFun := fractionalMap d (-b) (-c) a
  left_inv := fractionalMap_leftInverse a b c d hdet
  right_inv := by
    have hdet' : d*a-(-b)*(-c) ≠ 0 := by
      convert hdet using 1
      ring
    simpa only [neg_neg] using fractionalMap_leftInverse d (-b) (-c) a hdet'

/-- This subgroup contains exactly the permutations induced by nonsingular matrices. -/
theorem mem_projectiveLineGroup_iff (g : Equiv.Perm (Option K)) :
    g ∈ projectiveLineGroup K ↔
      ∃ (a b c d : K) (hdet : a*d-b*c ≠ 0), g = fractionalLinearPerm a b c d hdet := by
  constructor
  · rintro ⟨a,b,c,d,hdet,hg⟩
    refine ⟨a,b,c,d,hdet,?_⟩
    apply Equiv.ext
    intro x
    let y := fractionalMap a b c d x
    obtain ⟨s,hs,hn,hd⟩ := hg x
    obtain ⟨t,_,hn',hd'⟩ := fractionalMap_spec a b c d hdet x
    have hn'' : s*num (g x) = t*num y := hn.symm.trans hn'
    have hd'' : s*den (g x) = t*den y := hd.symm.trans hd'
    have hc : s*(num (g x)*den y - den (g x)*num y)=0 := by
      linear_combination den y*hn'' - num y*hd''
    exact projective_ext (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hs))
  · rintro ⟨a,b,c,d,hdet,rfl⟩
    exact ⟨a,b,c,d,hdet,fractionalMap_spec a b c d hdet⟩


private def projectiveQuad (a b c : K) : Option K → K
  | none => a
  | some x => a*x^2+b*x+c

private lemma affine_two_roots {a b x y : K} (hxy : x ≠ y)
    (hx : a*x+b=0) (hy : a*y+b=0) : a=0 ∧ b=0 := by
  have hp : a*(x-y)=0 := by linear_combination hx - hy
  have ha : a=0 := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hxy)
  exact ⟨ha, by simpa [ha] using hx⟩

private lemma finite_three_roots {a b c x y z : K} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0)
    (hz : a*z^2+b*z+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  have h₁ : (x-y)*(a*(x+y)+b)=0 := by linear_combination hx - hy
  have h₂ : (x-z)*(a*(x+z)+b)=0 := by linear_combination hx - hz
  have hl₁ := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hxy)
  have hl₂ := (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hxz)
  have hprod : a*(y-z)=0 := by linear_combination hl₁ - hl₂
  have ha : a=0 := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hyz)
  have hb : b=0 := by simpa [ha] using hl₁
  exact ⟨ha, hb, by simpa [ha, hb] using hx⟩

private lemma infinite_and_two_roots {a b c x y : K} (ha : a=0) (hxy : x≠y)
    (hx : projectiveQuad a b c (some x) = 0) (hy : projectiveQuad a b c (some y) = 0) :
    a=0 ∧ b=0 ∧ c=0 :=
  ⟨ha, affine_two_roots hxy (by simpa [projectiveQuad, ha] using hx)
    (by simpa [projectiveQuad, ha] using hy)⟩

private lemma projective_three_roots {a b c : K} {x y z : Option K}
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : projectiveQuad a b c x = 0) (hy : projectiveQuad a b c y = 0)
    (hz : projectiveQuad a b c z = 0) : a=0 ∧ b=0 ∧ c=0 := by
  cases x with
  | none =>
    cases y with
    | none => exact (hxy rfl).elim
    | some y =>
      cases z with
      | none => exact (hxz rfl).elim
      | some z => exact infinite_and_two_roots hx (fun h => hyz (congrArg some h)) hy hz
  | some x =>
    cases y with
    | none =>
      cases z with
      | none => exact (hyz rfl).elim
      | some z => exact infinite_and_two_roots hy (fun h => hxz (congrArg some h)) hx hz
    | some y =>
      cases z with
      | none => exact infinite_and_two_roots hz (fun h => hxy (congrArg some h)) hx hy
      | some z =>
        exact finite_three_roots (fun h => hxy (congrArg some h)) (fun h => hxz (congrArg some h))
          (fun h => hyz (congrArg some h)) hx hy hz

lemma projective_eq_one_of_three_fixed (g : projectiveLineGroup K) {x y z : Option K}
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : g.val x=x) (hy : g.val y=y) (hz : g.val z=z) : g=1 := by
  obtain ⟨a,b,c,d,_,hg⟩ := g.property
  have hroot : ∀ w : Option K, g.val w=w → projectiveQuad c (d-a) (-b) w=0 := by
    intro w hw
    obtain ⟨s,_,hn,hd⟩ := hg w
    rw [hw] at hn hd
    cases w with
    | none => simpa [projectiveQuad, num, den] using hd
    | some u =>
      simp only [num, den, mul_one] at hn hd
      change c*u^2+(d-a)*u+(-b)=0
      linear_combination u*hd - hn
  obtain ⟨hc,hda,hb⟩ := projective_three_roots hxy hxz hyz (hroot x hx) (hroot y hy) (hroot z hz)
  have hda' : d = a := sub_eq_zero.mp hda
  have hb' : b = 0 := neg_eq_zero.mp hb
  apply Subtype.ext
  apply Equiv.ext
  intro w
  obtain ⟨s,hs,hn,hd⟩ := hg w
  rw [hc, hda'] at hd
  rw [hb'] at hn
  have hprod : s*(num (g.val w)*den w - den (g.val w)*num w)=0 := by
    linear_combination num w*hd - den w*hn
  exact projective_ext (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hs))

variable [Fintype K] [DecidableEq K]
noncomputable instance : Fintype (projectiveLineGroup K) := Fintype.ofFinite _

omit [DecidableEq K] in
lemma projectiveLineGroup_card_le :
    Fintype.card (projectiveLineGroup K) ≤ (Fintype.card K + 1)^3 := by
  let ev : projectiveLineGroup K → Option K × Option K × Option K :=
    fun g => (g.val none, g.val (some 0), g.val (some 1))
  have hinj : Function.Injective ev := by
    intro f g heq
    have hInfinity : f.val none = g.val none := congrArg Prod.fst heq
    have h0 : f.val (some 0) = g.val (some 0) := congrArg (fun u => u.2.1) heq
    have h1 : f.val (some 1) = g.val (some 1) := congrArg (fun u => u.2.2) heq
    have hfix {w : Option K} (hw : f.val w = g.val w) : (g⁻¹*f).val w = w := by
      change g.val.symm (f.val w) = w
      rw [hw, g.val.symm_apply_apply]
    have hid := projective_eq_one_of_three_fixed (g⁻¹*f) (x := none) (y := some 0)
      (z := some 1) (by simp) (by simp) (by simp) (hfix hInfinity) (hfix h0) (hfix h1)
    calc
      f = g * (g⁻¹*f) := by simp
      _ = g := by rw [hid, mul_one]
  simpa [pow_succ, mul_assoc] using Fintype.card_le_of_injective ev hinj

lemma projectiveLineGroup_support (g : projectiveLineGroup K) (hne : g ≠ 1) :
    Fintype.card (Option K) ≤ g.val.support.card + 2 := by
  have hfix : g.val.supportᶜ.card ≤ 2 := by
    by_contra! hlt
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hlt
    apply hne
    exact projective_eq_one_of_three_fixed _ hxy hxz hyz
      (Equiv.Perm.not_mem_support.mp (Finset.mem_compl.mp hx))
      (Equiv.Perm.not_mem_support.mp (Finset.mem_compl.mp hy))
      (Equiv.Perm.not_mem_support.mp (Finset.mem_compl.mp hz))
  have hcard := Finset.card_add_card_compl g.val.support
  omega

/-- For any finite field of size at least 53 the projective line action
satisfies the matching-sum criterion. -/
theorem projectiveLine_reciprocalSum (hq : 53 ≤ Fintype.card K) :
    reciprocalSum (projectiveLineGroup K).subtype ≤ 1 := by
  let k := (Fintype.card K + 1) / 3
  have hk : 18 ≤ k := by dsimp [k]; omega
  have hqk : Fintype.card K + 1 ≤ 3 * k + 2 := by dsimp [k]; omega
  apply reciprocalSum_le_one_of_support (projectiveLineGroup K).subtype (k := k) (by omega)
  · exact projectiveLineGroup_card_le.trans
      ((Nat.pow_le_pow_left hqk 3).trans (projective_growth k hk))
  · intro g hne
    change 3 * (k - 1) < g.val.support.card
    have h := projectiveLineGroup_support g hne
    rw [Fintype.card_option] at h
    dsimp [k]
    omega

end Projective


section Boundaries

/-- Rational matching weight of a histogram of pairs (matching size, multiplicity). -/
def histogramWeight : List (ℕ × ℕ) → ℚ
  | [] => 0
  | (m, n) :: rows => (n : ℚ) / (2 ^ m - 1) + histogramWeight rows

/-- Rational certificates for the enumerated affine histograms at 23, 25, 27,
and the failing predecessor 19. -/
theorem affine_boundary_arithmetic :
    histogramWeight [(10,230),(11,275)] < 1 ∧
    histogramWeight [(8,50),(10,24),(12,525)] < 1 ∧
    histogramWeight [(9,26),(12,324),(13,351)] < 1 ∧
    1 < histogramWeight [(6,38),(8,114),(9,189)] := by
  norm_num [histogramWeight]

/-- Rational certificates for the enumerated projective histograms at
37, 41, 43, 47, 49, and the failing predecessor 32. -/
theorem projective_boundary_arithmetic :
    histogramWeight [(12,1406),(16,4218),(18,32337),(19,12654)] < 1 ∧
    histogramWeight [(14,1640),(16,3444),(18,4920),(20,41655),(21,17220)] < 1 ∧
    histogramWeight [(14,1892),(18,5676),(20,20382),(21,21714),(22,29799)] < 1 ∧
    histogramWeight [(16,2162),(22,24816),(23,28152),(24,48645)] < 1 ∧
    histogramWeight [(16,2450),(20,4704),(21,2400),(24,78645),(25,29400)] < 1 ∧
    1 < histogramWeight [(11,992),(15,20800),(16,10943)] := by
  norm_num [histogramWeight]

end Boundaries

end UniversalMatching





