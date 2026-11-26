import PDMatchingFamilies
import PDMatchingWeights
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # Strengthened matching thresholds on the affine line, projective line, and polygon -/

open Equiv

namespace UniversalMatching


/-- Restricting the action along an injective group homomorphism can only decrease
the strengthened reciprocal sum. -/
theorem blockReciprocalSum_comp_le {α G H : Type*} [Fintype α] [DecidableEq α]
    [Group G] [Fintype G] [DecidableEq G] [Group H] [Fintype H] [DecidableEq H]
    (ρ : G →* Equiv.Perm α) (ι : H →* G) (hinj : Function.Injective ι) :
    blockReciprocalSum (ρ.comp ι) ≤ blockReciprocalSum ρ := by
  let f : H ↪ G := ⟨ι, hinj⟩
  let s := Finset.univ.erase (1 : H)
  let w (g : G) : ℝ := 1 / ((blockMultiplier (ρ g) : ℝ) - 1)
  have hsub : s.map f ⊆ Finset.univ.erase (1 : G) := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hg
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1
      (hinj (h.trans (map_one ι).symm)), Finset.mem_univ _⟩
  calc
    blockReciprocalSum (ρ.comp ι) = ∑ g ∈ s.map f, w g := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑ g ∈ Finset.univ.erase (1 : G), w g := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro g _ _
      exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast one_le_blockMultiplier (ρ g)))
    _ = blockReciprocalSum ρ := rfl


theorem affine_squared_order_bound {q : ℕ} (hq : 19 ≤ q) : (q^2)^2 ≤ 2^(q-1) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    have hstep : ((19+s+1)^2)^2 ≤ 2*((19+s)^2)^2 := by
      nlinarith only [Nat.zero_le s, Nat.zero_le (s^2), Nat.zero_le (s^3), Nat.zero_le (s^4)]
    rw [show 19+s+1-1=(19+s-1)+1 by omega, pow_succ 2]
    exact hstep.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

theorem projective_squared_order_bound {q : ℕ} (hq : 31 ≤ q) : ((q+1)^3)^2 ≤ 2^(q-1) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    have hstep : (((31+s+1)+1)^3)^2 ≤ 2*(((31+s)+1)^3)^2 := by
      nlinarith only [Nat.zero_le s, Nat.zero_le (s^2), Nat.zero_le (s^3), Nat.zero_le (s^4),
        Nat.zero_le (s^5), Nat.zero_le (s^6)]
    rw [show 31+s+1-1=(31+s-1)+1 by omega, pow_succ 2]
    exact hstep.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

section Fields

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- The strengthened sum bound for every affine line over a finite field of size at least 19. -/
theorem affineLine_blockReciprocalSum (hq : 19 ≤ Fintype.card K) :
    blockReciprocalSum (affineLineGroup K).subtype ≤ 1 := by
  apply blockReciprocalSum_le_of_squared_order
  intro g hg
  have hs := affineLineGroup_support K g hg
  have hh : Fintype.card K - 1 ≤ g.val.support.card := by omega
  exact (Nat.pow_le_pow_left (affineLineGroup_card_le K) 2).trans
    ((affine_squared_order_bound hq).trans (Nat.pow_le_pow_right (by decide) hh))

/-- The strengthened sum bound for PGL(2,K) on the line, for every finite field of size at least 31. -/
theorem projectiveLine_blockReciprocalSum (hq : 31 ≤ Fintype.card K) :
    blockReciprocalSum (projectiveLineGroup K).subtype ≤ 1 := by
  apply blockReciprocalSum_le_of_squared_order
  intro g hg
  have hs := projectiveLineGroup_support g hg
  rw [Fintype.card_option] at hs
  have hh : Fintype.card K - 1 ≤ g.val.support.card := by omega
  exact (Nat.pow_le_pow_left (projectiveLineGroup_card_le (K := K)) 2).trans
    ((projective_squared_order_bound hq).trans (Nat.pow_le_pow_right (by decide) hh))

end Fields

section Polygon

private def polygonPerm (n : ℕ) : DihedralGroup n → Perm (ZMod n)
  | .r a => {
      toFun := fun x => x+a
      invFun := fun x => x-a
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp }
  | .sr a => {
      toFun := fun x => -x-a
      invFun := fun x => -x-a
      left_inv := fun _ => by ring
      right_inv := fun _ => by ring }

/-- Standard dihedral action on the vertices of the regular polygon.
The `sr a` convention in Mathlib is reflection after rotation. -/
def polygonAction (n : ℕ) : DihedralGroup n →* Perm (ZMod n) where
  toFun := polygonPerm n
  map_one' := by
    apply Equiv.ext
    intro x
    change x+0=x
    simp
  map_mul' := by
    rintro (a|a) (b|b) <;> apply Equiv.ext <;> intro x <;>
      simp [Equiv.Perm.mul_apply, polygonPerm] <;> ring

private lemma value_if_doubled {n : ℕ} [NeZero n] {x b : ZMod n} (hx : x+x=b) :
    (if x.val + x.val < n then x.val+x.val else x.val+x.val-n) = b.val := by
  have h := congrArg ZMod.val hx
  rw [ZMod.val_add] at h
  have hl := x.val_lt
  by_cases hc : x.val+x.val<n
  · simpa only [if_pos hc, Nat.mod_eq_of_lt hc] using h
  · rw [if_neg hc]
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ x.val+x.val),
        Nat.mod_eq_of_lt (by omega : x.val+x.val-n<n)] at h
    exact h

/-- Every nonidentity standard dihedral permutation fixes at most two vertices. -/
theorem polygonAction_support {n : ℕ} [NeZero n] (g : DihedralGroup n) (hg : g ≠ 1) :
    n ≤ ((polygonAction n) g).support.card + 2 := by
  cases g with
  | r a =>
    have ha : a ≠ 0 := fun h => hg (h ▸ DihedralGroup.r_zero)
    have hall : ((polygonAction n) (.r a)).support = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      apply Equiv.Perm.mem_support.mpr
      change x+a ≠ x
      simpa using ha
    rw [hall, Finset.card_univ, ZMod.card]
    omega
  | sr a =>
    let σ := polygonAction n (.sr a)
    let f : ↥(σ.supportᶜ : Finset (ZMod n)) → Bool := fun z => decide (z.val.val + z.val.val < n)
    have hf (z : ↥(σ.supportᶜ : Finset (ZMod n))) :
        (if z.val.val+z.val.val<n then z.val.val+z.val.val else z.val.val+z.val.val-n) = (-a).val := by
      apply value_if_doubled
      have h := Equiv.Perm.not_mem_support.mp (Finset.mem_compl.mp z.property)
      change -z.val-a=z.val at h
      linear_combination -h
    have hi : Function.Injective f := by
      intro x y hxy
      have hx := hf x
      have hy := hf y
      apply Subtype.ext
      apply ZMod.val_injective n
      by_cases cx : x.val.val+x.val.val<n <;> by_cases cy : y.val.val+y.val.val<n <;>
        simp [f,cx,cy] at hxy hx hy <;> omega
    have bound : σ.supportᶜ.card ≤ 2 := by
      simpa only [Fintype.card_coe, Fintype.card_bool] using Fintype.card_le_of_injective f hi
    have htotal := Finset.card_add_card_compl σ.support
    rw [ZMod.card] at htotal
    change n ≤ σ.support.card + 2
    omega

theorem dihedral_squared_order_bound {n : ℕ} (hn : 11 ≤ n) : (2*n)^2 ≤ 2^(n-2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
    have hstep : (2*(11+s+1))^2 ≤ 2*(2*(11+s))^2 := by
      nlinarith only [Nat.zero_le s, Nat.zero_le (s^2)]
    rw [show 11+s+1-2=(11+s-2)+1 by omega, pow_succ 2]
    exact hstep.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

theorem polygon_blockReciprocalSum_of_eleven_le {n : ℕ} [NeZero n] (hn : 11 ≤ n) :
    blockReciprocalSum (polygonAction n) ≤ 1 := by
  apply blockReciprocalSum_le_of_squared_order
  intro g hg
  have hs := polygonAction_support g hg
  rw [DihedralGroup.card]
  exact (dihedral_squared_order_bound hn).trans (Nat.pow_le_pow_right (by decide) (by omega))


private def splitPolygon (n : ℕ) : ZMod n ⊕ ZMod n ≃ DihedralGroup n where
  toFun
    | .inl a => .r a
    | .inr a => .sr a
  invFun
    | .r a => .inl a
    | .sr a => .inr a
  left_inv := by rintro (a|a) <;> rfl
  right_inv := by rintro (a|a) <;> rfl

private lemma factor_from_support {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {c s : ℕ} (hs : s ≤ σ.support.card) (hc : (c-1)^2 < 2^s) :
    c ≤ blockMultiplier σ := by
  by_contra! h
  have hsmall := Nat.pow_le_pow_left (show blockMultiplier σ ≤ c-1 by omega) 2
  have hbig := pow_support_le_multiplier_sq σ
  have hexp := Nat.pow_le_pow_right (by decide : 0<2) hs
  omega

private theorem polygon_class_bound {n : ℕ} [NeZero n] {r t : ℕ} (hr : 1<r) (ht : 1<t)
    (hrot : ∀ a : ZMod n, a≠0 → r ≤ blockMultiplier (polygonAction n (.r a)))
    (href : ∀ a : ZMod n, t ≤ blockMultiplier (polygonAction n (.sr a))) :
    blockReciprocalSum (polygonAction n) ≤ ((n-1 : ℕ) : ℝ)/((r : ℝ)-1) + (n : ℝ)/((t : ℝ)-1) := by
  let w := fun g : DihedralGroup n => (1 : ℝ) / ((blockMultiplier (polygonAction n g) : ℝ) - 1)
  have hw1 : w 1 = 0 := by simp [w]
  have hw0 : w (.r 0) = 0 := hw1
  have oneWeight (g : DihedralGroup n) {c : ℕ} (hc : 1<c)
      (hgc : c ≤ blockMultiplier (polygonAction n g)) :
      w g ≤ 1 / ((c : ℝ) - 1) := by
    exact one_div_le_one_div_of_le (sub_pos.mpr (by exact_mod_cast hc))
      (sub_le_sub_right (by exact_mod_cast hgc) 1)
  calc
    blockReciprocalSum (polygonAction n) = ∑ g, w g := Finset.sum_erase _ hw1
    _ = (∑ a : ZMod n, w (.r a)) + ∑ a : ZMod n, w (.sr a) := by
      rw [← (splitPolygon n).sum_comp w, Fintype.sum_sum_type]
      rfl
    _ = (∑ a ∈ Finset.univ.erase (0 : ZMod n), w (.r a)) + ∑ a : ZMod n, w (.sr a) := by
      rw [Finset.sum_erase (f := fun a : ZMod n => w (.r a)) _ hw0]
    _ ≤ (∑ _a ∈ Finset.univ.erase (0 : ZMod n), 1 / ((r : ℝ)-1)) +
        ∑ _a : ZMod n, 1 / ((t : ℝ)-1) :=
      add_le_add (Finset.sum_le_sum fun a ha => oneWeight _ hr (hrot a (Finset.mem_erase.mp ha).1))
        (Finset.sum_le_sum fun a _ => oneWeight _ ht (href a))
    _ = _ := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod n)), ZMod.card, div_eq_mul_inv]

private theorem polygon_nine : blockReciprocalSum (polygonAction 9) ≤ 1 := by
  have hrot : ∀ a : ZMod 9, a≠0 → 9 ≤ (polygonAction 9 (.r a)).support.card := by decide
  have href : ∀ a : ZMod 9, 8 ≤ (polygonAction 9 (.sr a)).support.card := by decide
  have h := polygon_class_bound (n := 9) (r := 23) (t := 16) (by decide) (by decide)
    (fun a ha => factor_from_support _ (hrot a ha) (by decide))
    (fun a => factor_from_support _ (href a) (by decide))
  exact h.trans (by norm_num)

private theorem polygon_ten : blockReciprocalSum (polygonAction 10) ≤ 1 := by
  have hrot : ∀ a : ZMod 10, a≠0 → 10 ≤ (polygonAction 10 (.r a)).support.card := by decide
  have href : ∀ a : ZMod 10, 8 ≤ (polygonAction 10 (.sr a)).support.card := by decide
  have h := polygon_class_bound (n := 10) (r := 32) (t := 16) (by decide) (by decide)
    (fun a ha => factor_from_support _ (hrot a ha) (by decide))
    (fun a => factor_from_support _ (href a) (by decide))
  exact h.trans (by norm_num)

/-- The strengthened reciprocal sum is at most one for the natural action
of every dihedral group on a polygon with at least nine vertices. -/
theorem polygon_blockReciprocalSum {n : ℕ} [NeZero n] (hn : 9 ≤ n) :
    blockReciprocalSum (polygonAction n) ≤ 1 := by
  by_cases hn9 : n = 9
  · subst n; exact polygon_nine
  by_cases hn10 : n = 10
  · subst n; exact polygon_ten
  exact polygon_blockReciprocalSum_of_eleven_le (by omega)

end Polygon

end UniversalMatching





