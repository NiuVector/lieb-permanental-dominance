import PDMatchingLiebBlocks
import PDMatchingTriangle

/-! # Three- and five-cycle principal permanent bounds -/

open Equiv
open scoped BigOperators ComplexOrder

namespace PDMatchingMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cyclicNext {n : ℕ} [NeZero n] (j : Fin n) : Fin n :=
  ⟨(j.val+1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Enumerate the support in directed cycle order, starting at a prescribed point. -/
lemma cycle_enumeration {n : ℕ} [NeZero n] (σ : Perm ι) (hσ : σ.IsCycle)
    (hlen : σ.support.card=n) {x : ι} (hx : x ∈ σ.support) :
    ∃ e : Fin n ≃ σ.support, (e 0 : ι) = x ∧ ∀ j, σ (e j) = (e (cyclicNext j) : ι) := by
  classical
  have hc : σ.IsCycleOn (σ.support : Set ι) := by
    rw [σ.coe_support_eq_set_support]
    exact hσ.isCycleOn
  let f : Fin n → σ.support := fun j => ⟨(σ ^ j.val) x, Perm.pow_apply_mem_support.mpr hx⟩
  have hi : Function.Injective f := by
    intro a b hab
    have hpow := congrArg Subtype.val hab
    have hmod : a.val % σ.support.card = b.val % σ.support.card := (hc.pow_apply_eq_pow_apply hx).mp hpow
    rw [hlen, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
    exact Fin.ext hmod
  have hcard : Fintype.card (Fin n) = Fintype.card σ.support := by rw [Fintype.card_fin, Fintype.card_coe, hlen]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hcard⟩),
    by simp [f], ?_⟩
  intro j
  change σ ((σ ^ j.val) x) = (σ ^ (cyclicNext j).val) x
  calc
    _ = (σ ^ (j.val+1)) x := by rw [pow_succ', Perm.mul_apply]
    _ = _ := (hc.pow_apply_eq_pow_apply hx).mpr (by
      change (j.val+1) % σ.support.card = ((j.val+1) % n) % σ.support.card
      rw [hlen, Nat.mod_mod])

lemma prod_edges_on_enumeration {n : ℕ} [NeZero n] (A : Matrix ι ι ℂ)
    (σ : Perm ι) (e : Fin n ≃ σ.support)
    (he : ∀ j, σ (e j) = (e (cyclicNext j) : ι)) :
    (∏ i ∈ σ.support, ‖A i (σ i)‖) =
      ∏ j : Fin n, ‖A (e j) (e (cyclicNext j))‖ := by
  rw [← Finset.prod_coe_sort σ.support (fun i => ‖A i (σ i)‖),
      ← e.prod_comp (fun a : σ.support => ‖A a (σ a)‖)]
  simp_rw [he]

omit [Fintype ι] in
lemma principalPermanent_enumeration (A : Matrix ι ι ℂ) (s : Finset ι)
    {n : ℕ} (e : Fin n ≃ s) :
    (A.submatrix (fun j => (e j : ι)) (fun j => (e j : ι))).permanent.re =
      principalPermanent A s :=
  congrArg Complex.re (permanent_submatrix_equiv e (A.submatrix ((↑) : s → ι) ((↑) : s → ι)))

/-- An actual three-cycle is controlled by its three-vertex principal permanent. -/
theorem principalPermanent_three_cycle (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hd : ∀ i, A i i=1) (σ : Perm ι) (hσ : σ.IsCycle) (hlen : σ.support.card=3) :
    1 + 4 * (∏ i ∈ σ.support, ‖A i (σ i)‖) ≤ principalPermanent A σ.support := by
  obtain ⟨x,hx⟩ := hσ.nonempty_support
  obtain ⟨e,_,he⟩ := cycle_enumeration σ hσ hlen hx
  let v : Fin 3 → ι := fun j => e j
  have ht := UniversalMatching.permanent_ge_one_add_four_triangle (hA.submatrix v) (fun i => hd (v i))
  rw [prod_edges_on_enumeration A σ e he, Fin.prod_univ_three, ← principalPermanent_enumeration A _ e]
  simpa only [norm_mul] using ht

/-- Ordered enumeration of three prescribed distinct vertices. -/
noncomputable def triplePointEquiv {u v w : ι} (huv : u≠v) (huw : u≠w) (hvw : v≠w) :
    Fin 3 ≃ ({u,v,w} : Finset ι) := by
  classical
  let s : Finset ι := {u,v,w}
  let f : Fin 3 → s := ![⟨u,by simp [s]⟩, ⟨v,by simp [s]⟩, ⟨w,by simp [s]⟩]
  have hi : Function.Injective f := by
    intro a b hab
    have he := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm huv, Ne.symm huw, Ne.symm hvw]
  have hcard : Fintype.card (Fin 3) = Fintype.card s := by
    rw [Fintype.card_fin, Fintype.card_coe]
    simp [s, huv, huw, hvw]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hcard⟩)

lemma principalPermanent_three_path (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hd : ∀ i, A i i=1) {u v w : ι} (huv : u≠v) (huw : u≠w) (hvw : v≠w) :
    1 + (3/2 : ℝ) * (‖A u v‖ * ‖A v w‖) ≤ principalPermanent A {u,v,w} := by
  let s : Finset ι := {u,v,w}
  let e := triplePointEquiv huv huw hvw
  let V : Fin 3 → ι := fun j => (e j : ι)
  have hp := UniversalMatching.permanent_ge_one_add_three_halves_path (hA.submatrix V)
    (fun j => hd (V j))
  rw [← principalPermanent_enumeration A s e]
  simpa only [norm_mul] using hp

lemma principalPermanent_three_path_sqrt (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hd : ∀ i, A i i=1) {u v w : ι} (huv : u≠v) (huw : u≠w) (hvw : v≠w) :
    1 + 2 * (‖A u v‖ * ‖A v w‖) * Real.sqrt (‖A u v‖ * ‖A v w‖) ≤ principalPermanent A {u,v,w} := by
  let s : Finset ι := {u,v,w}
  let e := triplePointEquiv huv huw hvw
  let V : Fin 3 → ι := fun j => (e j : ι)
  have hp := UniversalMatching.permanent_ge_one_add_two_path_sqrt (hA.submatrix V)
    (fun j => hd (V j))
  rw [← principalPermanent_enumeration A s e]
  simpa only [norm_mul] using hp

private lemma five_edge_bound {m a x y b : ℝ}
    (hm0 : 0 ≤ m) (ha0 : 0 ≤ a) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hm1 : m ≤ 1) (hb1 : b ≤ 1) (ha : a ≤ m) (hxy : x*y ≤ 1) :
    1+4*(m*a*x*y*b) ≤ (1+m^2)*(1+(3/2 : ℝ)*(x*y)) := by
  have hxy0 := mul_nonneg hx0 hy0
  have hm2 : m^2 ≤ 1 := pow_le_one₀ hm0 hm1
  have hab : a*b ≤ m := (mul_le_of_le_one_right ha0 hb1).trans ha
  have hprod := mul_le_mul_of_nonneg_left hab (mul_nonneg hm0 hxy0)
  have hX : m^2*(x*y) ≤ m^2 := mul_le_of_le_one_right (sq_nonneg m) hxy
  have hY : m^2*(x*y) ≤ x*y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm2 hxy0
  nlinarith only [hprod,hX,hY]

/-- On a five-cycle, use a maximum edge as the two-vertex block and the
three remaining consecutive vertices as the three-vertex block. -/
theorem principalPermanent_five_cycle (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hd : ∀ i, A i i=1) (hSplit : PrincipalSplitBound A)
    (σ : Perm ι) (hσ : σ.IsCycle) (hlen : σ.support.card=5) :
    1 + 4 * (∏ i ∈ σ.support, ‖A i (σ i)‖) ≤ principalPermanent A σ.support := by
  classical
  obtain ⟨x,hx,hmax⟩ := σ.support.exists_max_image (fun i => ‖A i (σ i)‖) hσ.nonempty_support
  obtain ⟨e,hstart,he⟩ := cycle_enumeration σ hσ hlen hx
  let v : Fin 5 → ι := fun j => e j
  have hi : Function.Injective v := Subtype.val_injective.comp e.injective
  let T : Finset ι := {v 2,v 3,v 4}
  let S : Finset ι := {v 0,v 1}
  have hdis : Disjoint S T := by
    simp [S,T, Finset.disjoint_left, hi.eq_iff]
  have hcover : S ∪ T = σ.support := by
    ext i
    constructor
    · intro h
      simp only [S,T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with (rfl | rfl) | rfl | rfl | rfl <;> exact (e _).property
    · intro h
      obtain ⟨j,hj⟩ := e.surjective ⟨i,h⟩
      have hv : v j=i := congrArg Subtype.val hj
      rw [← hv]
      fin_cases j <;> simp [S,T]
  have hpair : principalPermanent A S = 1 + ‖A (v 0) (v 1)‖^2 :=
    principalPermanent_pair A hA.isHermitian hd (fun h => by have := hi h; omega)
  have hpath : 1+(3/2 : ℝ)*(‖A (v 2) (v 3)‖ * ‖A (v 3) (v 4)‖) ≤ principalPermanent A T :=
    principalPermanent_three_path A hA hd
      (fun h => by have := hi h; omega) (fun h => by have := hi h; omega)
      (fun h => by have := hi h; omega)
  have ha : ‖A (v 1) (v 2)‖ ≤ ‖A (v 0) (v 1)‖ := by
    have h := hmax (e 1) (e 1).property
    rw [← hstart, he, he] at h
    exact h
  have hxy : ‖A (v 2) (v 3)‖ * ‖A (v 3) (v 4)‖ ≤ 1 :=
    (mul_le_mul (norm_entry_le_one A hA hd _ _) (norm_entry_le_one A hA hd _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hnumeric := five_edge_bound (norm_nonneg (A (v 0) (v 1))) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_entry_le_one A hA hd _ _)
    (norm_entry_le_one A hA hd (v 4) (v 0)) ha hxy
  have hblock := hSplit S T hdis
  rw [hcover, hpair] at hblock
  rw [prod_edges_on_enumeration A σ e he, Fin.prod_univ_five]
  exact hnumeric.trans ((mul_le_mul_of_nonneg_left hpath (by positivity)).trans
    hblock)

end PDMatchingMatrix


