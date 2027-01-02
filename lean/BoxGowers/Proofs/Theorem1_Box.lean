/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# BoxGowers.Proofs.Theorem1_Box — Universal Finite-Scale Box-Seminorm Bounds

This file proves Theorem 1(a) and Theorem 1(b) of the paper:
- `theorem1a_l2` (equation (4), `eq:boxL2`): finite-scale $L^2$ box-seminorm bound.
- `theorem1a_gowers` (equation (5), `eq:boxUk`): finite-scale Gowers $U^{s+1}$ box-seminorm bound.
- `theorem1b_haar_lift_exists`: unconditional free Haar lift on
  `X × ((Fin k → ℤ) → Matrix.unitaryGroup (Fin d) ℂ)` realizing the pointwise factorization (18).
- `theorem1b_cocycle_l2` (equation (6), `eq:boxL2cocycle`): one-ratio unitary cocycle $L^2$ bound.
- `theorem1b_cocycle_gowers_of_triangle` (equation (7), `eq:boxUkcocycle`): one-ratio unitary
  cocycle Gowers $U^{s+1}$ bound given Gowers nonnegativity and triangle inequality on
  `IsSupportedOnIcc N`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Filter Topology

namespace BoxGowers

/-! ### 1. Basic identities for `parityConj`, `cubeWeight`, `cubeDot`, `zpowMap`, `composeShifts` -/

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

private lemma finset_prod_le_one_of_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma parityConj_zero (z : ℂ) : parityConj 0 z = z := by
  simp [parityConj]

private lemma parityConj_one (z : ℂ) : parityConj 1 z = starRingEnd ℂ z := by
  simp [parityConj]

private lemma parityConj_succ (m : ℕ) (z : ℂ) :
    parityConj (m + 1) z = starRingEnd ℂ (parityConj m z) := by
  unfold parityConj
  by_cases hm : Even m
  · have hm1 : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
    simp [hm, hm1]
  · have hm1 : Even (m + 1) := by rwa [Nat.even_add_one]
    simp [hm, hm1]

private lemma parityConj_add (m n : ℕ) (z : ℂ) :
    parityConj (m + n) z = parityConj m (parityConj n z) := by
  induction m with
  | zero => simp [parityConj_zero]
  | succ m ih =>
    rw [Nat.succ_add, parityConj_succ, parityConj_succ, ih]

private lemma parityConj_conj (m : ℕ) (z : ℂ) :
    parityConj m (starRingEnd ℂ z) = starRingEnd ℂ (parityConj m z) := by
  rw [← parityConj_one, ← parityConj_add, add_comm, parityConj_add, parityConj_one]

private lemma parityConj_mul (m : ℕ) (z w : ℂ) :
    parityConj m (z * w) = parityConj m z * parityConj m w := by
  unfold parityConj
  split_ifs <;> simp

lemma parityConj_one_val (m : ℕ) : parityConj m 1 = 1 := by
  unfold parityConj
  split_ifs <;> simp

lemma parityConj_zero_val (m : ℕ) : parityConj m 0 = 0 := by
  unfold parityConj
  split_ifs <;> simp

lemma parityConj_prod {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → ℂ) :
    parityConj m (∏ i ∈ s, f i) = ∏ i ∈ s, parityConj m (f i) := by
  unfold parityConj
  split_ifs <;> simp [map_prod]

lemma norm_parityConj (m : ℕ) (z : ℂ) : ‖parityConj m z‖ = ‖z‖ := by
  unfold parityConj
  split_ifs <;> simp

private lemma measurable_parityConj (m : ℕ) : Measurable (parityConj m) := by
  unfold parityConj
  split_ifs
  · exact measurable_id
  · exact Complex.continuous_conj.measurable

lemma zpowMap_zero {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (x : X) :
    zpowMap T 0 x = x := by
  simp [zpowMap]

lemma zpowMap_one {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (x : X) :
    zpowMap T 1 x = T x := by
  simp [zpowMap]

lemma zpowMap_add {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (m n : ℤ) (x : X) :
    zpowMap T (m + n) x = zpowMap T m (zpowMap T n x) := by
  simp [zpowMap, zpow_add, Equiv.Perm.mul_apply]

lemma zpowMap_neg_cancel {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℤ) (x : X) :
    zpowMap T n (zpowMap T (-n) x) = x := by
  rw [← zpowMap_add, add_neg_cancel, zpowMap_zero]

lemma zpowMap_comm {X : Type*} [MeasurableSpace X] {T₁ T₂ : X ≃ᵐ X}
    (h : Commute T₁.toEquiv T₂.toEquiv) (m n : ℤ) (x : X) :
    zpowMap T₁ m (zpowMap T₂ n x) = zpowMap T₂ n (zpowMap T₁ m x) := by
  have hc : Commute (T₁.toEquiv ^ m) (T₂.toEquiv ^ n) := (h.zpow_left m).zpow_right n
  change ((T₁.toEquiv ^ m) * (T₂.toEquiv ^ n)) x = ((T₂.toEquiv ^ n) * (T₁.toEquiv ^ m)) x
  rw [hc.eq]

lemma zpowMap_symm_trans_eq {X : Type*} [MeasurableSpace X] {T₁ T₂ : X ≃ᵐ X}
    (h : Commute T₁.toEquiv T₂.toEquiv) (n : ℤ) (x : X) :
    zpowMap (T₁.symm.trans T₂) n x = zpowMap T₂ n (zpowMap T₁ (-n) x) := by
  have h1 : (T₁.symm.trans T₂).toEquiv = T₂.toEquiv * T₁.toEquiv⁻¹ := by
    ext y; rfl
  have hcomm : Commute T₂.toEquiv T₁.toEquiv⁻¹ := h.symm.inv_right
  change ((T₁.symm.trans T₂).toEquiv ^ n) x = ((T₂.toEquiv ^ n) * (T₁.toEquiv ^ (-n))) x
  rw [h1, hcomm.mul_zpow, inv_zpow', zpow_neg]

lemma measurable_zpowMap {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℤ) :
    Measurable (zpowMap T n) := by
  have hpow : ∀ k : ℕ, Measurable (fun x : X => (T.toEquiv ^ k) x) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply]
      exact measurable_id
    | succ k ih =>
      have : (fun x : X => (T.toEquiv ^ (k + 1)) x) = fun x => T ((T.toEquiv ^ k) x) := by
        ext x; simp [pow_succ', Equiv.Perm.mul_apply]
      rw [this]
      exact T.measurable.comp ih
  have hpow_inv : ∀ k : ℕ, Measurable (fun x : X => (T.symm.toEquiv ^ k) x) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply]
      exact measurable_id
    | succ k ih =>
      have : (fun x : X => (T.symm.toEquiv ^ (k + 1)) x) =
          fun x => T.symm ((T.symm.toEquiv ^ k) x) := by
        ext x; simp [pow_succ', Equiv.Perm.mul_apply]
      rw [this]
      exact T.symm.measurable.comp ih
  cases n with
  | ofNat k =>
    have : zpowMap T (Int.ofNat k) = fun x => (T.toEquiv ^ k) x := by
      ext x; simp [zpowMap]
    rw [this]
    exact hpow k
  | negSucc k =>
    have : zpowMap T (Int.negSucc k) = fun x => (T.symm.toEquiv ^ (k + 1)) x := by
      ext x
      simp [zpowMap, zpow_negSucc, ← inv_pow]
      rfl
    rw [this]
    exact hpow_inv (k + 1)

lemma measurePreserving_zpowMap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (n : ℤ) :
    MeasurePreserving (zpowMap T n) μ μ := by
  have hpow : ∀ k : ℕ, MeasurePreserving (fun x : X => (T.toEquiv ^ k) x) μ μ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply]
      exact MeasurePreserving.id μ
    | succ k ih =>
      have : (fun x : X => (T.toEquiv ^ (k + 1)) x) = fun x => T ((T.toEquiv ^ k) x) := by
        ext x; simp [pow_succ', Equiv.Perm.mul_apply]
      rw [this]
      exact hT.comp ih
  have hTinv : MeasurePreserving T.symm μ μ := hT.symm T
  have hpow_inv : ∀ k : ℕ, MeasurePreserving (fun x : X => (T.symm.toEquiv ^ k) x) μ μ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply]
      exact MeasurePreserving.id μ
    | succ k ih =>
      have : (fun x : X => (T.symm.toEquiv ^ (k + 1)) x) =
          fun x => T.symm ((T.symm.toEquiv ^ k) x) := by
        ext x; simp [pow_succ', Equiv.Perm.mul_apply]
      rw [this]
      exact hTinv.comp ih
  cases n with
  | ofNat k =>
    have : zpowMap T (Int.ofNat k) = fun x => (T.toEquiv ^ k) x := by
      ext x; simp [zpowMap]
    rw [this]
    exact hpow k
  | negSucc k =>
    have : zpowMap T (Int.negSucc k) = fun x => (T.symm.toEquiv ^ (k + 1)) x := by
      ext x
      simp [zpowMap, zpow_negSucc, ← inv_pow]
      rfl
    rw [this]
    exact hpow_inv (k + 1)

/-- Integer iterate `T^n` bundled as a `MeasurableEquiv` so `MeasurePreserving.integral_comp'` applies. -/
def zpowEquiv {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℤ) : X ≃ᵐ X where
  toEquiv := T.toEquiv ^ n
  measurable_toFun := measurable_zpowMap T n
  measurable_invFun := by
    have hinv : ((T.toEquiv ^ n).symm : X → X) = zpowMap T (-n) := by
      ext x; simp [zpowMap, zpow_neg]
    rw [hinv]
    exact measurable_zpowMap T (-n)

@[simp]
lemma zpowEquiv_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℤ) (x : X) :
    zpowEquiv T n x = zpowMap T n x := rfl

lemma measurePreserving_zpowEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (n : ℤ) :
    MeasurePreserving (zpowEquiv T n) μ μ :=
  measurePreserving_zpowMap hT n

lemma list_finRange_add (r₁ r₂ : ℕ) :
    List.finRange (r₁ + r₂) =
      (List.finRange r₁).map (Fin.castAdd r₂) ++ (List.finRange r₂).map (Fin.natAdd r₁) := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i h1 h2
    by_cases hi : i < r₁
    · rw [List.getElem_append_left (by simp [hi])]
      simp [List.getElem_finRange]
    · rw [List.getElem_append_right (by simp; omega)]
      ext
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
        Fin.val_natAdd, Fin.val_cast]
      omega

lemma composeShifts_zero {X : Type*} [MeasurableSpace X] {r : ℕ}
    (S : Fin r → X ≃ᵐ X) : composeShifts S 0 = 1 := by
  unfold composeShifts
  have h : ∀ l : List (Fin r), l.foldr (fun j acc => ((S j).toEquiv ^ (0 : ℤ)) * acc) 1 = 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => rw [List.foldr_cons, zpow_zero, one_mul, ih]
  exact h (List.finRange r)

lemma composeShifts_cons {X : Type*} [MeasurableSpace X] {r : ℕ}
    (S₀ : X ≃ᵐ X) (S' : Fin r → X ≃ᵐ X) (v₀ : ℤ) (v' : Fin r → ℤ) :
    composeShifts (Fin.cons S₀ S') (Fin.cons v₀ v') =
      (S₀.toEquiv ^ v₀) * composeShifts S' v' := by
  unfold composeShifts
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  simp

lemma composeShifts_append {X : Type*} [MeasurableSpace X] {r₁ r₂ : ℕ}
    (S₁ : Fin r₁ → X ≃ᵐ X) (S₂ : Fin r₂ → X ≃ᵐ X) (v₁ : Fin r₁ → ℤ) (v₂ : Fin r₂ → ℤ) :
    composeShifts (Fin.append S₁ S₂) (Fin.append v₁ v₂) =
      composeShifts S₁ v₁ * composeShifts S₂ v₂ := by
  unfold composeShifts
  rw [list_finRange_add, List.foldr_append, List.foldr_map, List.foldr_map]
  have hf1 : (fun j acc => ((Fin.append S₁ S₂ (Fin.castAdd r₂ j)).toEquiv ^
      Fin.append v₁ v₂ (Fin.castAdd r₂ j)) * acc) =
      (fun j acc => ((S₁ j).toEquiv ^ v₁ j) * acc) := by
    funext j acc; simp [Fin.append_left]
  have hf2 : (fun j acc => ((Fin.append S₁ S₂ (Fin.natAdd r₁ j)).toEquiv ^
      Fin.append v₁ v₂ (Fin.natAdd r₁ j)) * acc) =
      (fun j acc => ((S₂ j).toEquiv ^ v₂ j) * acc) := by
    funext j acc; simp [Fin.append_right]
  rw [hf1, hf2]
  have hfold : ∀ (l : List (Fin r₁)) (b : Equiv.Perm X),
      l.foldr (fun j acc => ((S₁ j).toEquiv ^ v₁ j) * acc) b =
      l.foldr (fun j acc => ((S₁ j).toEquiv ^ v₁ j) * acc) 1 * b := by
    intro l b
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons, ih, mul_assoc]
  exact hfold (List.finRange r₁) _

lemma composeShifts_const {X : Type*} [MeasurableSpace X] {r : ℕ}
    (T : X ≃ᵐ X) (v : Fin r → ℤ) :
    composeShifts (fun _ : Fin r => T) v = T.toEquiv ^ (∑ j : Fin r, v j) := by
  induction r with
  | zero =>
    simp [composeShifts]
  | succ r ih =>
    have hcons : v = Fin.cons (v 0) (fun j : Fin r => v j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    have hT : (fun _ : Fin (r + 1) => T) = Fin.cons T (fun _ : Fin r => T) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    conv_lhs => rw [hT, hcons, composeShifts_cons]
    rw [ih, ← zpow_add, Fin.sum_univ_succ]

lemma composeShifts_single {X : Type*} [MeasurableSpace X] {r : ℕ}
    (S : Fin r → X ≃ᵐ X) (q : Fin r) (n : ℤ) :
    composeShifts S (Pi.single q n) = (S q).toEquiv ^ n := by
  induction r with
  | zero => exact Fin.elim0 q
  | succ r ih =>
    have hS : S = Fin.cons (S 0) (fun j : Fin r => S j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    refine Fin.cases ?_ ?_ q
    · have hv : (Pi.single (0 : Fin (r + 1)) n : Fin (r + 1) → ℤ) =
          Fin.cons n (0 : Fin r → ℤ) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      conv_lhs => rw [hS, hv, composeShifts_cons]
      rw [composeShifts_zero, mul_one]
    · intro q'
      have hv : (Pi.single q'.succ n : Fin (r + 1) → ℤ) =
          Fin.cons (0 : ℤ) (Pi.single q' n : Fin r → ℤ) := by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro j'
          simp [Pi.single_apply]
      conv_lhs => rw [hS, hv, composeShifts_cons]
      rw [ih, zpow_zero, one_mul]

lemma commute_composeShifts {X : Type*} [MeasurableSpace X] {r : ℕ}
    {R : X ≃ᵐ X} {S : Fin r → X ≃ᵐ X} (hcomm : ∀ j, Commute R.toEquiv (S j).toEquiv)
    (v : Fin r → ℤ) : Commute R.toEquiv (composeShifts S v) := by
  induction r with
  | zero => simp [composeShifts]
  | succ r ih =>
    have hS : S = Fin.cons (S 0) (fun j : Fin r => S j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    have hv : v = Fin.cons (v 0) (fun j : Fin r => v j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    rw [hS, hv, composeShifts_cons]
    exact ((hcomm 0).zpow_right (v 0)).mul_right (ih (fun j => hcomm j.succ) _)

lemma composeShifts_add {X : Type*} [MeasurableSpace X] {r : ℕ}
    {S : Fin r → X ≃ᵐ X} (hcomm : ∀ i j, Commute (S i).toEquiv (S j).toEquiv)
    (u v : Fin r → ℤ) :
    composeShifts S (u + v) = composeShifts S u * composeShifts S v := by
  induction r with
  | zero => simp [composeShifts]
  | succ r ih =>
    have hS : S = Fin.cons (S 0) (fun j : Fin r => S j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    have hu : u = Fin.cons (u 0) (fun j : Fin r => u j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    have hv : v = Fin.cons (v 0) (fun j : Fin r => v j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    have huv : u + v = Fin.cons (u 0 + v 0) (fun j : Fin r => u j.succ + v j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    conv_lhs => rw [hS, huv, composeShifts_cons]
    conv_rhs => rw [hS, hu, hv, composeShifts_cons, composeShifts_cons]
    rw [show (fun j : Fin r => u j.succ + v j.succ) =
        (fun j : Fin r => u j.succ) + (fun j : Fin r => v j.succ) from rfl]
    rw [ih (fun i j => hcomm i.succ j.succ), zpow_add]
    have hc : Commute ((S 0).toEquiv ^ v 0)
        (composeShifts (fun j : Fin r => S j.succ) (fun j => u j.succ)) :=
      (commute_composeShifts (fun j => hcomm 0 j.succ) _).zpow_left (v 0)
    rw [mul_assoc, ← mul_assoc ((S 0).toEquiv ^ v 0), hc.eq, mul_assoc, ← mul_assoc]

lemma measurable_composeShifts {X : Type*} [MeasurableSpace X] {r : ℕ}
    (S : Fin r → X ≃ᵐ X) (v : Fin r → ℤ) :
    Measurable (fun x : X => composeShifts S v x) := by
  induction r with
  | zero =>
    simp only [composeShifts, List.finRange_zero, List.foldr_nil, Equiv.Perm.one_apply]
    exact measurable_id
  | succ r ih =>
    have hS : S = Fin.cons (S 0) (fun j : Fin r => S j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    have hv : v = Fin.cons (v 0) (fun j : Fin r => v j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    have hfun : (fun x : X => composeShifts S v x) =
        fun x => zpowMap (S 0) (v 0) (composeShifts (fun j : Fin r => S j.succ) (fun j => v j.succ) x) := by
      ext x
      conv_lhs => rw [hS, hv, composeShifts_cons]
      rfl
    rw [hfun]
    exact (measurable_zpowMap (S 0) (v 0)).comp (ih _ _)

lemma measurable_mapMulDiff {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (h : ℤ) {f : X → ℂ} (hf : Measurable f) :
    Measurable (mapMulDiff T h f) :=
  hf.mul (Complex.continuous_conj.measurable.comp (hf.comp (measurable_zpowMap T h)))

lemma norm_mapMulDiff_le {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (h : ℤ) {f : X → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : X) :
    ‖mapMulDiff T h f x‖ ≤ 1 := by
  unfold mapMulDiff
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_one_of_nonneg (hf x) (norm_nonneg _) (hf _)

lemma measurable_iterMapMulDiff {X : Type*} [MeasurableSpace X] {r : ℕ}
    (S : Fin r → X ≃ᵐ X) (h : Fin r → ℤ) {f : X → ℂ} (hf : Measurable f) :
    Measurable (iterMapMulDiff S h f) := by
  unfold iterMapMulDiff
  refine Finset.measurable_prod _ (fun ε _ => ?_)
  exact (measurable_parityConj _).comp (hf.comp (measurable_composeShifts S _))

lemma norm_iterMapMulDiff_le {X : Type*} [MeasurableSpace X] {r : ℕ}
    (S : Fin r → X ≃ᵐ X) (h : Fin r → ℤ) {f : X → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : X) :
    ‖iterMapMulDiff S h f x‖ ≤ 1 := by
  unfold iterMapMulDiff
  rw [norm_prod]
  refine finset_prod_le_one_of_nonneg (fun ε _ => norm_nonneg _) (fun ε _ => ?_)
  rw [norm_parityConj]
  exact hf _

lemma cubeWeight_cons {r : ℕ} (b : Bool) (ε : Fin r → Bool) :
    cubeWeight (Fin.cons (α := fun _ => Bool) b ε) = (if b then 1 else 0) + cubeWeight ε := by
  unfold cubeWeight
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  cases b <;> simp

lemma cubeWeight_append {r₁ r₂ : ℕ} (ε₁ : Fin r₁ → Bool) (ε₂ : Fin r₂ → Bool) :
    cubeWeight (Fin.append ε₁ ε₂) = cubeWeight ε₁ + cubeWeight ε₂ := by
  unfold cubeWeight
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [finSumFinEquiv_apply_left, Fin.append_left]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [finSumFinEquiv_apply_right, Fin.append_right]

lemma iterMapMulDiff_fin1 {X : Type*} [MeasurableSpace X]
    (S : Fin 1 → X ≃ᵐ X) (h : Fin 1 → ℤ) (f : X → ℂ) (x : X) :
    iterMapMulDiff S h f x = mapMulDiff (S 0) (h 0) f x := by
  unfold iterMapMulDiff mapMulDiff
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Equiv.prod_comp e]
  simp only [Fintype.prod_bool]
  have hfalse : cubeWeight (e false) = 0 := by
    unfold cubeWeight; simp [e]
  have htrue : cubeWeight (e true) = 1 := by
    unfold cubeWeight
    have : (Finset.univ.filter fun j : Fin 1 => e true j = true) = {0} := by
      ext j; fin_cases j; simp [e]
    rw [this]; simp
  have hs_false : composeShifts S (fun j => if e false j then h j else 0) = 1 := by
    have : (fun j : Fin 1 => if e false j then h j else 0) = 0 := by
      ext j; simp [e]
    rw [this, composeShifts_zero]
  have hs_true : composeShifts S (fun j => if e true j then h j else 0) = (S 0).toEquiv ^ h 0 := by
    have : (fun j : Fin 1 => if e true j then h j else 0) = Pi.single 0 (h 0) := by
      ext j; fin_cases j; simp [e]
    rw [this, composeShifts_single]
  rw [hfalse, htrue, hs_false, hs_true, parityConj_zero, parityConj_one]
  simp [zpowMap, mul_comm]

lemma iterMapMulDiff_cons {X : Type*} [MeasurableSpace X] {r : ℕ}
    (S₀ : X ≃ᵐ X) (S' : Fin r → X ≃ᵐ X) (h₀ : ℤ) (h' : Fin r → ℤ) (f : X → ℂ) (x : X) :
    iterMapMulDiff (Fin.cons S₀ S') (Fin.cons h₀ h') f x =
      iterMapMulDiff S' h' (mapMulDiff S₀ h₀ f) x := by
  unfold iterMapMulDiff
  let e : Bool × (Fin r → Bool) ≃ (Fin (r + 1) → Bool) :=
    { toFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
      invFun := fun ε => (ε 0, fun j => ε j.succ)
      left_inv := fun ⟨b, ε'⟩ => by ext <;> simp
      right_inv := fun ε => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Fintype.prod_bool]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun ε' _ => ?_)
  have hv_false : (fun j : Fin (r + 1) =>
      if Fin.cons (α := fun _ => Bool) false ε' j then Fin.cons (α := fun _ => ℤ) h₀ h' j else 0) =
      Fin.cons (α := fun _ => ℤ) 0 (fun j : Fin r => if ε' j then h' j else 0) := by
    ext j; refine Fin.cases ?_ ?_ j <;> simp
  have hv_true : (fun j : Fin (r + 1) =>
      if Fin.cons (α := fun _ => Bool) true ε' j then Fin.cons (α := fun _ => ℤ) h₀ h' j else 0) =
      Fin.cons (α := fun _ => ℤ) h₀ (fun j : Fin r => if ε' j then h' j else 0) := by
    ext j; refine Fin.cases ?_ ?_ j <;> simp
  simp only [e, Equiv.coe_fn_mk]
  rw [hv_false, hv_true, composeShifts_cons, composeShifts_cons, zpow_zero, one_mul]
  rw [cubeWeight_cons, cubeWeight_cons]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_comm 1]
  rw [parityConj_succ, mapMulDiff, parityConj_mul, parityConj_conj, mul_comm]
  rfl

lemma iterMapMulDiff_append {X : Type*} [MeasurableSpace X] {r₁ r₂ : ℕ}
    (S₁ : Fin r₁ → X ≃ᵐ X) (S₂ : Fin r₂ → X ≃ᵐ X)
    (h₁ : Fin r₁ → ℤ) (h₂ : Fin r₂ → ℤ) (f : X → ℂ) (x : X) :
    iterMapMulDiff (Fin.append S₁ S₂) (Fin.append h₁ h₂) f x =
      iterMapMulDiff S₂ h₂ (iterMapMulDiff S₁ h₁ f) x := by
  unfold iterMapMulDiff
  let e : (Fin r₁ → Bool) × (Fin r₂ → Bool) ≃ (Fin (r₁ + r₂) → Bool) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun ε => (fun i => ε (Fin.castAdd r₂ i), fun j => ε (Fin.natAdd r₁ j))
      left_inv := fun ⟨ε₁, ε₂⟩ => by
        ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun ε => by
        ext j
        refine Fin.addCases ?_ ?_ j <;> simp [Fin.append_left, Fin.append_right] }
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl (fun ε₂ _ => ?_)
  rw [parityConj_prod]
  refine Finset.prod_congr rfl (fun ε₁ _ => ?_)
  simp only [e, Equiv.coe_fn_mk]
  have hv : (fun j : Fin (r₁ + r₂) =>
      if Fin.append ε₁ ε₂ j then Fin.append h₁ h₂ j else 0) =
      Fin.append (fun i => if ε₁ i then h₁ i else 0) (fun j => if ε₂ j then h₂ j else 0) := by
    ext j
    refine Fin.addCases ?_ ?_ j <;> simp [Fin.append_left, Fin.append_right]
  rw [hv, composeShifts_append, cubeWeight_append, add_comm (cubeWeight ε₁), parityConj_add]
  rfl

/-! ### 2. Step-down system for induction in Theorem 1(a) -/

/-- Index `l'` in `Fin (k + 1)` such that `(l.succAbove 0).succAbove l' = l`. -/
def stepDownSlot {k : ℕ} (l : Fin (k + 2)) : Fin (k + 1) :=
  if h : l = 0 then 0 else l.pred h

lemma succAbove_zero_succAbove_stepDownSlot {k : ℕ} (l : Fin (k + 2)) :
    (l.succAbove 0).succAbove (stepDownSlot l) = l := by
  by_cases hl : l = 0
  · subst hl
    ext
    simp [stepDownSlot, Fin.succAbove]
  · ext
    have h0 : (l.succAbove 0 : Fin (k + 2)) = 0 := by
      ext
      simp only [Fin.succAbove, Fin.castSucc_zero, Fin.val_zero]
      have hpos : (0 : Fin (k + 2)) < l := Fin.pos_of_ne_zero hl
      simp [hpos]
    rw [h0]
    simp [stepDownSlot, hl]

lemma succAbove_zero_succAbove_stepDownSlot_succAbove {k : ℕ} (l : Fin (k + 2)) (q : Fin k) :
    (l.succAbove 0).succAbove ((stepDownSlot l).succAbove q) = l.succAbove q.succ := by
  by_cases hl : l = 0
  · subst hl
    ext
    simp [stepDownSlot, Fin.succAbove]
  · have h0 : (l.succAbove 0 : Fin (k + 2)) = 0 := by
      ext
      simp only [Fin.succAbove, Fin.castSucc_zero, Fin.val_zero]
      have hpos : (0 : Fin (k + 2)) < l := Fin.pos_of_ne_zero hl
      simp [hpos]
    rw [h0, Fin.succAbove_zero]
    ext
    simp only [stepDownSlot, hl, ↓reduceDIte, Fin.val_succ, Fin.succAbove]
    by_cases h1 : q.castSucc < l.pred hl
    · have h2 : q.castSucc.succ < l := by
        have h1' : q.val < l.val - 1 := by simpa [Fin.lt_def, Fin.val_pred] using h1
        change q.val + 1 < l.val
        omega
      simp [h1, h2]
    · have h2 : ¬ q.castSucc.succ < l := by
        have h1' : ¬ q.val < l.val - 1 := by simpa [Fin.lt_def, Fin.val_pred] using h1
        change ¬ q.val + 1 < l.val
        omega
      simp [h1, h2]

/-- Eliminating slot `m₀ = l.succAbove 0` from `k + 2` commuting maps produces `k + 1`
commuting maps `R_r = T_{m₀.succAbove r} ∘ T_{m₀}^{-1}`. -/
def stepDownMPS {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : ℕ}
    (sys : CommutingMPS X μ (k + 2)) (l : Fin (k + 2)) : CommutingMPS X μ (k + 1) :=
  let m₀ := l.succAbove 0
  { T := fun r => (sys.T m₀).symm.trans (sys.T (m₀.succAbove r))
    mp := fun r => (sys.mp (m₀.succAbove r)).comp ((sys.mp m₀).symm (sys.T m₀))
    comm := fun r₁ r₂ => by
      have h1 : ((sys.T m₀).symm.trans (sys.T (m₀.succAbove r₁))).toEquiv =
          (sys.T (m₀.succAbove r₁)).toEquiv * (sys.T m₀).toEquiv⁻¹ := by ext x; rfl
      have h2 : ((sys.T m₀).symm.trans (sys.T (m₀.succAbove r₂))).toEquiv =
          (sys.T (m₀.succAbove r₂)).toEquiv * (sys.T m₀).toEquiv⁻¹ := by ext x; rfl
      rw [h1, h2]
      exact ((sys.comm _ _).mul_right ((sys.comm _ _).inv_right)).mul_left
        (((sys.comm _ _).inv_left).mul_right ((sys.comm m₀ m₀).inv_left.inv_right)) }

lemma slotDirections_stepDownMPS {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : ℕ}
    (sys : CommutingMPS X μ (k + 2)) (l : Fin (k + 2)) (r : Fin (k + 1)) :
    slotDirections (stepDownMPS sys l).T (stepDownSlot l) r =
      slotDirections sys.T l r.succ := by
  refine Fin.cases ?_ ?_ r
  · simp only [slotDirections, Fin.cons_zero, Fin.cons_succ, stepDownMPS]
    rw [succAbove_zero_succAbove_stepDownSlot]
  · intro q
    simp only [slotDirections, Fin.cons_succ, stepDownMPS]
    ext x
    change (sys.T ((l.succAbove 0).succAbove (stepDownSlot l)))
        ((sys.T (l.succAbove 0)).symm
          ((sys.T (l.succAbove 0))
            ((sys.T ((l.succAbove 0).succAbove ((stepDownSlot l).succAbove q))).symm x))) =
      (sys.T l) ((sys.T (l.succAbove q.succ)).symm x)
    rw [MeasurableEquiv.symm_apply_apply,
      succAbove_zero_succAbove_stepDownSlot,
      succAbove_zero_succAbove_stepDownSlot_succAbove]

/-! ### 3. Elementary finite Cauchy-Schwarz and Jensen bounds -/

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) a
  simpa using h

lemma pow_sum_le_card_mul_sum_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℕ} (hp : 1 ≤ p) :
    (∑ i ∈ s, a i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, (a i) ^ p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := s) (f := a) hp1 ha
  have hsub : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  simpa only [Real.rpow_natCast, hsub] using h

lemma sq_integral_norm_le_integral_norm_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℂ} (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) :
    (∫ x, ‖g x‖ ∂μ) ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rcases hg_bdd with ⟨C, hC⟩
  set M : ℝ := max C 0
  have hM : ∀ x, ‖g x‖ ≤ M := fun x => le_trans (hC x) (le_max_left _ _)
  have hg_int1 : Integrable (fun x => ‖g x‖) μ :=
    Integrable.of_bound hg_meas.norm.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM x)
  have hg_int2 : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    Integrable.of_bound (hg_meas.norm.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2)
  set c : ℝ := ∫ x, ‖g x‖ ∂μ
  have hnn : 0 ≤ ∫ x, (‖g x‖ - c) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg _)
  have hexpand : (fun x => (‖g x‖ - c) ^ 2) = fun x => (‖g x‖ ^ 2 - (2 * c) * ‖g x‖) + c ^ 2 := by
    ext x; ring
  have hint_sub : Integrable (fun x => ‖g x‖ ^ 2 - (2 * c) * ‖g x‖) μ :=
    hg_int2.sub (hg_int1.const_mul (2 * c))
  rw [hexpand, integral_add hint_sub (integrable_const (c ^ 2)),
    integral_sub hg_int2 (hg_int1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnn
  change 0 ≤ (∫ x, ‖g x‖ ^ 2 ∂μ) - (2 * c) * c + c ^ 2 at hnn
  linarith

lemma card_Ioo_neg_self (N : ℕ) (hN : 1 ≤ N) :
    (Finset.Ioo (-(N : ℤ)) (N : ℤ)).card = 2 * N - 1 := by
  rw [Int.card_Ioo]
  omega

lemma card_Ioo_neg_self_le (N : ℕ) :
    ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ≤ 2 * (N : ℝ) := by
  by_cases hN : 1 ≤ N
  · rw [card_Ioo_neg_self N hN]
    have : (2 * N - 1 : ℕ) ≤ 2 * N := Nat.sub_le _ _
    exact_mod_cast this
  · have hN0 : N = 0 := by omega
    subst hN0
    simp

lemma sum_Icc_Icc_eq_sum_Ioo_Icc {N : ℕ} {w : ℤ → ℂ} (hw : IsSupportedOnIcc N w)
    (F : ℤ → ℤ → ℂ) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∑ n' ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      w n * starRingEnd ℂ (w n') * F n n' =
    ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      seqMulDiff u w n * F n (n + u) := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [Finset.mem_Icc] at hn
  have hreidx : ∑ n' ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * starRingEnd ℂ (w n') * F n n' =
      ∑ u ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).image (fun n' => n' - n),
        seqMulDiff u w n * F n (n + u) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl (fun n' _ => ?_)
      simp [seqMulDiff, add_sub_cancel]
    · intro a _ b _ hab
      dsimp only at hab
      omega
  rw [hreidx]
  refine Finset.sum_subset ?_ ?_
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨n', hn', rfl⟩
    rw [Finset.mem_Icc] at hn'
    rw [Finset.mem_Ioo]
    omega
  · intro u _ hu_not
    have hnot : ¬ (1 ≤ n + u ∧ n + u ≤ (N : ℤ)) := by
      intro hmem
      apply hu_not
      exact Finset.mem_image.mpr ⟨n + u, Finset.mem_Icc.mpr hmem, by ring⟩
    simp [seqMulDiff, hw (n + u) hnot]

/-! ### 4. Proof of Theorem 1(a) -/

/-- Auxiliary `ℤ`-indexed multiple ergodic average used in the induction for Theorem 1(a). -/
noncomputable def multAvgZ (w : ℤ → ℂ) (g : ℤ → ℂ) (N : ℕ) : ℂ :=
  if N = 0 then 0
  else ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * g n

lemma multAvg_eq_multAvgZ (w : ℕ → ℂ) (g : ℤ → ℂ) (N : ℕ) :
    multAvg w g N = multAvgZ (fun n : ℤ => if 1 ≤ n ∧ n ≤ (N : ℤ) then w n.toNat else 0) g N := by
  unfold multAvg multAvgZ
  split_ifs with hN
  · rfl
  · congr 1
    refine Finset.sum_nbij' (fun n : ℕ => (n : ℤ)) (fun n : ℤ => n.toNat) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    · intro n _; simp
    · intro n hn
      rw [Finset.mem_Icc] at hn
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have hcond : (1 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (N : ℤ) := by omega
      simp [hcond]

lemma measurable_prodSeq_at {X : Type*} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X) {f : Fin k → X → ℂ} (hf_meas : ∀ m, Measurable (f m)) (n : ℤ) :
    Measurable (fun x : X => prodSeq T f x n) := by
  unfold prodSeq
  split_ifs
  · exact Finset.measurable_prod _ (fun m _ => (hf_meas m).comp (measurable_zpowMap (T m) n))
  · exact measurable_const

lemma norm_prodSeq_le {X : Type*} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X) {f : Fin k → X → ℂ} (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1) (x : X) (n : ℤ) :
    ‖prodSeq T f x n‖ ≤ 1 := by
  unfold prodSeq
  split_ifs
  · rw [norm_prod]
    exact finset_prod_le_one_of_nonneg (fun m _ => norm_nonneg _) (fun m _ => hf_bdd m _)
  · simp

lemma measurable_multAvgZ_prodSeq {X : Type*} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X) {f : Fin k → X → ℂ} (hf_meas : ∀ m, Measurable (f m))
    (w : ℤ → ℂ) (N : ℕ) :
    Measurable (fun x : X => multAvgZ w (prodSeq T f x) N) := by
  unfold multAvgZ
  split_ifs
  · exact measurable_const
  · refine measurable_const.mul (Finset.measurable_sum _ (fun n _ => ?_))
    exact measurable_const.mul (measurable_prodSeq_at T hf_meas n)

lemma norm_multAvgZ_prodSeq_le {X : Type*} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X) {f : Fin k → X → ℂ} (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {w : ℤ → ℂ} (hw_bdd : ∀ n, ‖w n‖ ≤ 1) (N : ℕ) (x : X) :
    ‖multAvgZ w (prodSeq T f x) N‖ ≤ 1 := by
  unfold multAvgZ
  split_ifs with hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * prodSeq T f x n‖
        ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖w n * prodSeq T f x n‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (1 / (N : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
          gcongr with n _
          rw [norm_mul]
          exact mul_le_one_of_nonneg (hw_bdd n) (norm_nonneg _) (norm_prodSeq_le T hf_bdd x n)
      _ = (1 / (N : ℝ)) * (N : ℝ) := by
          simp [Int.card_Icc]
      _ = 1 := one_div_mul_cancel (ne_of_gt hNpos)

lemma Bconst_one : Bconst 1 = 1 := by
  norm_num [Bconst]

lemma Bconst_succ_eq (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) ^ (2 ^ k - 1) * Bconst k = Bconst (k + 1) := by
  unfold Bconst
  rw [← pow_add]
  congr 1
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have h2 : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · have hm1 : 1 ≤ m := by omega
        have := ih hm1
        rw [pow_succ]
        omega
  rw [pow_succ]
  omega

/-- Induction core for Theorem 1(a), equation (4), with `ℤ`-supported weight `w`. -/
lemma theorem1a_l2_aux :
    ∀ (k : ℕ)
      {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
      (sys : CommutingMPS X μ (k + 1)) (l : Fin (k + 1))
      (f : Fin (k + 1) → X → ℂ),
      (∀ m, Measurable (f m)) →
      (∀ m x, ‖f m x‖ ≤ 1) →
      ∀ {N : ℕ}, 1 ≤ N →
      ∀ (w : ℤ → ℂ), IsSupportedOnIcc N w → (∀ n, ‖w n‖ ≤ 1) →
      (∫ x, ‖multAvgZ w (prodSeq sys.T f x) N‖ ^ 2 ∂μ) ^ (2 ^ k) ≤
        (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
          ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖
  | 0, X, _, μ, _, sys, l, f, hf_meas, hf_bdd, N, hN, w, hw_supp, hw_bdd => by
    have hl : l = 0 := by ext; omega
    subst hl
    have hN0 : N ≠ 0 := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsq_eq : ∀ x : X,
        ((‖multAvgZ w (prodSeq sys.T f x) N‖ ^ 2 : ℝ) : ℂ) =
          multAvgZ w (prodSeq sys.T f x) N * starRingEnd ℂ (multAvgZ w (prodSeq sys.T f x) N) := by
      intro x
      rw [Complex.mul_conj', Complex.ofReal_pow]
    have h_int_complex :
        ((∫ x, ‖multAvgZ w (prodSeq sys.T f x) N‖ ^ 2 ∂μ : ℝ) : ℂ) =
          ((1 : ℂ) / (N : ℂ)) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff u w n) *
              ∫ x, mapMulDiff (sys.T 0) u (f 0) x ∂μ := by
      rw [← integral_complex_ofReal]
      simp_rw [hsq_eq]
      have hexp : ∀ x : X,
          multAvgZ w (prodSeq sys.T f x) N * starRingEnd ℂ (multAvgZ w (prodSeq sys.T f x) N) =
            ((1 : ℂ) / ((N : ℂ) ^ 2)) *
              ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  seqMulDiff u w n * mapMulDiff (sys.T 0) u (f 0) (zpowMap (sys.T 0) n x) := by
        intro x
        simp only [multAvgZ, hN0, ↓reduceIte, map_mul, map_div₀, map_one, map_natCast, map_sum]
        have hmul : ((1 : ℂ) / (N : ℂ)) * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * prodSeq sys.T f x n) *
            (((1 : ℂ) / (N : ℂ)) * ∑ n' ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              starRingEnd ℂ (w n') * starRingEnd ℂ (prodSeq sys.T f x n')) =
            ((1 : ℂ) / (N : ℂ) ^ 2) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∑ n' ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                w n * starRingEnd ℂ (w n') * (prodSeq sys.T f x n * starRingEnd ℂ (prodSeq sys.T f x n')) := by
          rw [mul_mul_mul_comm, Finset.sum_mul_sum]
          have hsq : ((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ)) = (1 : ℂ) / (N : ℂ) ^ 2 := by ring
          rw [hsq]
          congr 1
          refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun n' _ => by ring))
        rw [hmul, sum_Icc_Icc_eq_sum_Ioo_Icc hw_supp]
        congr 1
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun n hn => ?_))
        rw [Finset.mem_Icc] at hn
        by_cases hnu : 1 ≤ n + u ∧ n + u ≤ (N : ℤ)
        · congr 1
          simp only [prodSeq, hn.1, hnu.1, ↓reduceIte, mapMulDiff, Fin.prod_univ_succ,
            Finset.univ_eq_empty, Finset.prod_empty, mul_one]
          rw [← zpowMap_add, add_comm u n]
        · have hzero : seqMulDiff u w n = 0 := by
            simp [seqMulDiff, hw_supp (n + u) hnu]
          simp [hzero]
      simp_rw [hexp]
      rw [integral_const_mul]
      have hterm_int : ∀ (u : ℤ) (n : ℤ),
          Integrable (fun x : X =>
            seqMulDiff u w n * mapMulDiff (sys.T 0) u (f 0) (zpowMap (sys.T 0) n x)) μ := by
        intro u n
        refine Integrable.of_bound
          ((measurable_const.mul ((measurable_mapMulDiff (sys.T 0) u (hf_meas 0)).comp
            (measurable_zpowMap (sys.T 0) n))).aestronglyMeasurable) 1
          (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        refine mul_le_one_of_nonneg ?_ (norm_nonneg _) (norm_mapMulDiff_le (sys.T 0) u (hf_bdd 0) _)
        rw [seqMulDiff, norm_mul, Complex.norm_conj]
        exact mul_le_one_of_nonneg (hw_bdd n) (norm_nonneg _) (hw_bdd _)
      rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun n _ => hterm_int u n))]
      have hinner : ∀ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∫ x, (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            seqMulDiff u w n * mapMulDiff (sys.T 0) u (f 0) (zpowMap (sys.T 0) n x)) ∂μ =
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff u w n) *
            ∫ x, mapMulDiff (sys.T 0) u (f 0) x ∂μ := by
        intro u _
        rw [integral_finsetSum _ (fun n _ => hterm_int u n)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [integral_const_mul]
        congr 1
        exact (measurePreserving_zpowEquiv (sys.mp 0) n).integral_comp'
          (g := mapMulDiff (sys.T 0) u (f 0))
      rw [Finset.sum_congr rfl hinner]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      ring
    have hnorm : ∫ x, ‖multAvgZ w (prodSeq sys.T f x) N‖ ^ 2 ∂μ =
        ‖((∫ x, ‖multAvgZ w (prodSeq sys.T f x) N‖ ^ 2 ∂μ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    rw [pow_zero, pow_one, Bconst_one, pow_one]
    rw [hnorm, h_int_complex, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum_bound :
        ‖∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff u w n) *
            ∫ x, mapMulDiff (sys.T 0) u (f 0) x ∂μ‖ ≤
        ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ‖∫ x, mapMulDiff (sys.T 0) u (f 0) x ∂μ‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u _ => ?_)
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      calc (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff u w n‖
          ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖seqMulDiff u w n‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (1 / (N : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
            gcongr with n _
            rw [seqMulDiff, norm_mul, Complex.norm_conj]
            exact mul_le_one_of_nonneg (hw_bdd n) (norm_nonneg _) (hw_bdd _)
        _ = 1 := by
            simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one, one_div]
            have hcard : ((N + 1 - 1 : ℤ).toNat : ℝ) = (N : ℝ) := by simp
            rw [hcard, inv_mul_cancel₀ (ne_of_gt hNpos)]
    refine le_trans (mul_le_mul_of_nonneg_left hsum_bound (by positivity)) ?_
    have hreindex :
        ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ‖∫ x, mapMulDiff (sys.T 0) u (f 0) x ∂μ‖ =
        ∑ u : Fin 1 → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ x, iterMapMulDiff (slotDirections sys.T 0) (fun r => (u r).1) (f 0) x ∂μ‖ := by
      rw [← Finset.sum_attach (Finset.Ioo (-(N : ℤ)) (N : ℤ))]
      let e : Finset.Ioo (-(N : ℤ)) (N : ℤ) ≃ (Fin 1 → Finset.Ioo (-(N : ℤ)) (N : ℤ)) :=
        (Equiv.funUnique (Fin 1) (Finset.Ioo (-(N : ℤ)) (N : ℤ))).symm
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      rw [iterMapMulDiff_fin1]
      rfl
    rw [hreindex]
  | k + 1, X, _, μ, _, sys, l, f, hf_meas, hf_bdd, N, hN, w, hw_supp, hw_bdd => by
    have hN0 : N ≠ 0 := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    let m₀ : Fin (k + 2) := l.succAbove 0
    let Rsys : CommutingMPS X μ (k + 1) := stepDownMPS sys l
    let l' : Fin (k + 1) := stepDownSlot l
    let g : ℤ → Fin (k + 1) → X → ℂ := fun u r =>
      mapMulDiff (sys.T (m₀.succAbove r)) u (f (m₀.succAbove r))
    have hg_meas : ∀ u r, Measurable (g u r) := fun u r =>
      measurable_mapMulDiff _ u (hf_meas _)
    have hg_bdd : ∀ u r x, ‖g u r x‖ ≤ 1 := fun u r x =>
      norm_mapMulDiff_le _ u (hf_bdd _) x
    let B : ℤ → X → ℂ := fun u x => multAvgZ (seqMulDiff u w) (prodSeq Rsys.T (g u) x) N
    have hB_meas : ∀ u, Measurable (B u) := fun u =>
      measurable_multAvgZ_prodSeq Rsys.T (hg_meas u) (seqMulDiff u w) N
    have hB_bdd : ∀ u x, ‖B u x‖ ≤ 1 := fun u x =>
      norm_multAvgZ_prodSeq_le Rsys.T (hg_bdd u)
        (fun n => by
          rw [seqMulDiff, norm_mul, Complex.norm_conj]
          exact mul_le_one_of_nonneg (hw_bdd n) (norm_nonneg _) (hw_bdd _)) N x
    -- Step 1: Expand L^2 norm squared via change of variables x ↦ (T m₀)^{-n} x
    have hsq_eq : ∀ x : X,
        ((‖multAvgZ w (prodSeq sys.T f x) N‖ ^ 2 : ℝ) : ℂ) =
          multAvgZ w (prodSeq sys.T f x) N * starRingEnd ℂ (multAvgZ w (prodSeq sys.T f x) N) := by
      intro x; rw [Complex.mul_conj', Complex.ofReal_pow]
    have h_int_complex :
        ((∫ x, ‖multAvgZ w (prodSeq sys.T f x) N‖ ^ 2 ∂μ : ℝ) : ℂ) =
          ((1 : ℂ) / (N : ℂ)) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ∫ x, mapMulDiff (sys.T m₀) u (f m₀) x * B u x ∂μ := by
      rw [← integral_complex_ofReal]
      simp_rw [hsq_eq]
      have hexp : ∀ x : X,
          multAvgZ w (prodSeq sys.T f x) N * starRingEnd ℂ (multAvgZ w (prodSeq sys.T f x) N) =
            ((1 : ℂ) / ((N : ℂ) ^ 2)) *
              ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  seqMulDiff u w n *
                    (mapMulDiff (sys.T m₀) u (f m₀) (zpowMap (sys.T m₀) n x) *
                      ∏ r : Fin (k + 1), g u r (zpowMap (sys.T (m₀.succAbove r)) n x)) := by
        intro x
        simp only [multAvgZ, hN0, ↓reduceIte, map_mul, map_div₀, map_one, map_natCast, map_sum]
        have hmul : ((1 : ℂ) / (N : ℂ)) * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * prodSeq sys.T f x n) *
            (((1 : ℂ) / (N : ℂ)) * ∑ n' ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              starRingEnd ℂ (w n') * starRingEnd ℂ (prodSeq sys.T f x n')) =
            ((1 : ℂ) / (N : ℂ) ^ 2) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∑ n' ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                w n * starRingEnd ℂ (w n') * (prodSeq sys.T f x n * starRingEnd ℂ (prodSeq sys.T f x n')) := by
          rw [mul_mul_mul_comm, Finset.sum_mul_sum]
          have hsq : ((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ)) = (1 : ℂ) / (N : ℂ) ^ 2 := by ring
          rw [hsq]
          congr 1
          refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun n' _ => by ring))
        rw [hmul, sum_Icc_Icc_eq_sum_Ioo_Icc hw_supp]
        congr 1
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun n hn => ?_))
        rw [Finset.mem_Icc] at hn
        by_cases hnu : 1 ≤ n + u ∧ n + u ≤ (N : ℤ)
        · congr 1
          simp only [prodSeq, hn.1, hnu.1, ↓reduceIte, map_prod, ← Finset.prod_mul_distrib]
          rw [Fin.prod_univ_succAbove _ m₀]
          congr 1
          · simp only [mapMulDiff]
            rw [← zpowMap_add, add_comm u n]
          · refine Finset.prod_congr rfl (fun r _ => ?_)
            simp only [g, mapMulDiff]
            rw [← zpowMap_add, add_comm u n]
        · have hzero : seqMulDiff u w n = 0 := by
            simp [seqMulDiff, hw_supp (n + u) hnu]
          simp [hzero]
      simp_rw [hexp]
      rw [integral_const_mul]
      have hterm_int : ∀ (u n : ℤ),
          Integrable (fun x : X =>
            seqMulDiff u w n *
              (mapMulDiff (sys.T m₀) u (f m₀) (zpowMap (sys.T m₀) n x) *
                ∏ r : Fin (k + 1), g u r (zpowMap (sys.T (m₀.succAbove r)) n x))) μ := by
        intro u n
        refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
        · refine (measurable_const.mul ?_).aestronglyMeasurable
          exact ((measurable_mapMulDiff _ u (hf_meas m₀)).comp (measurable_zpowMap _ n)).mul
            (Finset.measurable_prod _ (fun r _ => (hg_meas u r).comp (measurable_zpowMap _ n)))
        · rw [norm_mul, norm_mul, norm_prod]
          refine mul_le_one_of_nonneg ?_ (by positivity) ?_
          · rw [seqMulDiff, norm_mul, Complex.norm_conj]
            exact mul_le_one_of_nonneg (hw_bdd n) (norm_nonneg _) (hw_bdd _)
          · exact mul_le_one_of_nonneg (norm_mapMulDiff_le _ u (hf_bdd m₀) _)
              (Finset.prod_nonneg fun r _ => norm_nonneg _)
              (finset_prod_le_one_of_nonneg (fun r _ => norm_nonneg _) (fun r _ => hg_bdd u r _))
      rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun n _ => hterm_int u n))]
      have hinner : ∀ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ((1 : ℂ) / (N : ℂ)) *
            ∫ x, (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              seqMulDiff u w n *
                (mapMulDiff (sys.T m₀) u (f m₀) (zpowMap (sys.T m₀) n x) *
                  ∏ r : Fin (k + 1), g u r (zpowMap (sys.T (m₀.succAbove r)) n x))) ∂μ =
          ∫ x, mapMulDiff (sys.T m₀) u (f m₀) x * B u x ∂μ := by
        intro u _
        rw [integral_finsetSum _ (fun n _ => hterm_int u n)]
        have hcov : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∫ x, seqMulDiff u w n *
              (mapMulDiff (sys.T m₀) u (f m₀) (zpowMap (sys.T m₀) n x) *
                ∏ r : Fin (k + 1), g u r (zpowMap (sys.T (m₀.succAbove r)) n x)) ∂μ =
            ∫ x, mapMulDiff (sys.T m₀) u (f m₀) x *
              (seqMulDiff u w n * prodSeq Rsys.T (g u) x n) ∂μ := by
          intro n hn
          rw [Finset.mem_Icc] at hn
          have hmp := measurePreserving_zpowEquiv (sys.mp m₀) (-n)
          rw [← hmp.integral_comp']
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          simp only [zpowEquiv_apply]
          rw [zpowMap_neg_cancel]
          simp only [prodSeq, hn.1, ↓reduceIte]
          have hprod : ∏ r : Fin (k + 1), g u r (zpowMap (sys.T (m₀.succAbove r)) n (zpowMap (sys.T m₀) (-n) x)) =
              ∏ r : Fin (k + 1), g u r (zpowMap (Rsys.T r) n x) := by
            refine Finset.prod_congr rfl (fun r _ => ?_)
            congr 1
            exact (zpowMap_symm_trans_eq (sys.comm m₀ (m₀.succAbove r)) n x).symm
          rw [hprod]
          ring
        rw [Finset.sum_congr rfl hcov]
        have hterm2_int : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            Integrable (fun x : X =>
              mapMulDiff (sys.T m₀) u (f m₀) x *
                (seqMulDiff u w n * prodSeq Rsys.T (g u) x n)) μ := by
          intro n _
          refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
          · exact ((measurable_mapMulDiff _ u (hf_meas m₀)).mul
              (measurable_const.mul (measurable_prodSeq_at Rsys.T (hg_meas u) n))).aestronglyMeasurable
          · rw [norm_mul, norm_mul]
            refine mul_le_one_of_nonneg (norm_mapMulDiff_le _ u (hf_bdd m₀) _) (by positivity) ?_
            refine mul_le_one_of_nonneg ?_ (norm_nonneg _) (norm_prodSeq_le Rsys.T (hg_bdd u) x n)
            rw [seqMulDiff, norm_mul, Complex.norm_conj]
            exact mul_le_one_of_nonneg (hw_bdd n) (norm_nonneg _) (hw_bdd _)
        rw [← integral_finsetSum _ hterm2_int, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [B, multAvgZ, hN0, ↓reduceIte, ← Finset.mul_sum]
        ring
      have hdiv : ((1 : ℂ) / (N : ℂ) ^ 2) = ((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ)) := by ring
      rw [hdiv, mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl hinner
    -- Step 2: Bound L^2 norm squared by average of L^1 norms of B(u)
    set I_lhs : ℝ := ∫ x, ‖multAvgZ w (prodSeq sys.T f x) N‖ ^ 2 ∂μ
    have hI_lhs_nn : 0 ≤ I_lhs := integral_nonneg (fun x => sq_nonneg _)
    have hstep1 : I_lhs ≤ (1 / (N : ℝ)) *
        ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ∫ x, ‖B u x‖ ∂μ := by
      have hnorm : I_lhs = ‖((I_lhs : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI_lhs_nn]
      rw [hnorm, h_int_complex, norm_mul, norm_div, norm_one, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u _ => ?_)
      refine le_trans (norm_integral_le_integral_norm _) ?_
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) ?_ ?_
      · exact Integrable.of_bound (hB_meas u).norm.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hB_bdd u x)
      · exact Filter.Eventually.of_forall fun x => by
          dsimp only
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_mapMulDiff_le _ u (hf_bdd m₀) x)
    -- Step 3: Cauchy-Schwarz in (u, x)
    set I_u : ℤ → ℝ := fun u => ∫ x, ‖B u x‖ ^ 2 ∂μ
    have hIu_nn : ∀ u, 0 ≤ I_u u := fun u => integral_nonneg (fun x => sq_nonneg _)
    have hstep2 : I_lhs ^ 2 ≤ 4 * ((1 / (2 * (N : ℝ))) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), I_u u) := by
      have h1 : I_lhs ^ 2 ≤ ((1 / (N : ℝ)) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ∫ x, ‖B u x‖ ∂μ) ^ 2 :=
        pow_le_pow_left₀ hI_lhs_nn hstep1 2
      have h2 : (∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ∫ x, ‖B u x‖ ∂μ) ^ 2 ≤
          ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) *
            ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (∫ x, ‖B u x‖ ∂μ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq _ _
      have h3 : ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (∫ x, ‖B u x‖ ∂μ) ^ 2 ≤
          ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), I_u u :=
        Finset.sum_le_sum fun u _ => sq_integral_norm_le_integral_norm_sq (hB_meas u) ⟨1, hB_bdd u⟩
      have h4 : ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ≤ 2 * (N : ℝ) :=
        card_Ioo_neg_self_le N
      calc I_lhs ^ 2
          ≤ (1 / (N : ℝ)) ^ 2 * (∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ∫ x, ‖B u x‖ ∂μ) ^ 2 := by
            simpa [mul_pow] using h1
        _ ≤ (1 / (N : ℝ)) ^ 2 * (((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) *
              ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (∫ x, ‖B u x‖ ∂μ) ^ 2) := by
            gcongr
        _ ≤ (1 / (N : ℝ)) ^ 2 * ((2 * (N : ℝ)) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), I_u u) := by
            gcongr
        _ = 4 * ((1 / (2 * (N : ℝ))) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), I_u u) := by
            field_simp; ring
    -- Step 4: Raise to power 2^k and apply Jensen
    have hpow_eq : I_lhs ^ (2 ^ (k + 1)) = (I_lhs ^ 2) ^ (2 ^ k) := by
      rw [← pow_mul, mul_comm, pow_succ]
    have hstep3 : I_lhs ^ (2 ^ (k + 1)) ≤
        ((2 : ℝ) ^ (2 ^ (k + 1) - 1) / (N : ℝ)) *
          ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_u u) ^ (2 ^ k) := by
      rw [hpow_eq]
      have hp1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hpne : 2 ^ k ≠ 0 := by omega
      have hjensen :
          ((1 / (2 * (N : ℝ))) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), I_u u) ^ (2 ^ k) ≤
            (1 / (2 * (N : ℝ))) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_u u) ^ (2 ^ k) := by
        rw [mul_pow]
        have hps := pow_sum_le_card_mul_sum_pow (Finset.Ioo (-(N : ℤ)) (N : ℤ)) I_u
          (fun u _ => hIu_nn u) hp1
        have hcard : ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ^ (2 ^ k - 1) ≤
            (2 * (N : ℝ)) ^ (2 ^ k - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (card_Ioo_neg_self_le N) _
        calc (1 / (2 * (N : ℝ))) ^ (2 ^ k) * (∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), I_u u) ^ (2 ^ k)
            ≤ (1 / (2 * (N : ℝ))) ^ (2 ^ k) *
                (((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ^ (2 ^ k - 1) *
                  ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_u u) ^ (2 ^ k)) := by
              gcongr
          _ ≤ (1 / (2 * (N : ℝ))) ^ (2 ^ k) *
                ((2 * (N : ℝ)) ^ (2 ^ k - 1) *
                  ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_u u) ^ (2 ^ k)) := by
              gcongr
          _ = (1 / (2 * (N : ℝ))) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_u u) ^ (2 ^ k) := by
              rw [← mul_assoc]
              congr 1
              have h2Nne : (2 * (N : ℝ)) ≠ 0 := by positivity
              rw [one_div, inv_pow, ← pow_sub_one_mul hpne (2 * (N : ℝ)), mul_inv,
                mul_comm ((2 * (N : ℝ)) ^ (2 ^ k - 1))⁻¹, mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero _ h2Nne), mul_one]
      calc (I_lhs ^ 2) ^ (2 ^ k)
          ≤ (4 * ((1 / (2 * (N : ℝ))) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), I_u u)) ^ (2 ^ k) :=
            pow_le_pow_left₀ (sq_nonneg _) hstep2 _
        _ = (4 : ℝ) ^ (2 ^ k) * ((1 / (2 * (N : ℝ))) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), I_u u) ^ (2 ^ k) :=
            mul_pow _ _ _
        _ ≤ (4 : ℝ) ^ (2 ^ k) * ((1 / (2 * (N : ℝ))) * ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_u u) ^ (2 ^ k)) := by
            gcongr
        _ = ((2 : ℝ) ^ (2 ^ (k + 1) - 1) / (N : ℝ)) *
              ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_u u) ^ (2 ^ k) := by
            rw [← mul_assoc]
            congr 1
            have h4 : (4 : ℝ) ^ (2 ^ k) = (2 : ℝ) ^ (2 ^ (k + 1)) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_succ]
            have hpow2 : (2 : ℝ) ^ (2 ^ (k + 1)) = (2 : ℝ) ^ (2 ^ (k + 1) - 1) * 2 := by
              have hge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
              rw [← pow_succ, Nat.sub_add_cancel hge]
            rw [h4, hpow2]
            ring
    -- Step 5: Apply induction hypothesis to each I_u u
    have hIH : ∀ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (I_u u) ^ (2 ^ k) ≤
          (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
            ∑ u' : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ‖∫ x, iterMapMulDiff (slotDirections sys.T l)
                (Fin.cons u (fun r => (u' r).1)) (f l) x ∂μ‖ := by
      intro u _
      have hw'_supp : IsSupportedOnIcc N (seqMulDiff u w) := by
        intro n hn
        simp [seqMulDiff, hw_supp n hn]
      have hw'_bdd : ∀ n, ‖seqMulDiff u w n‖ ≤ 1 := by
        intro n
        rw [seqMulDiff, norm_mul, Complex.norm_conj]
        exact mul_le_one_of_nonneg (hw_bdd n) (norm_nonneg _) (hw_bdd _)
      have hrec := theorem1a_l2_aux k Rsys l' (g u) (hg_meas u) (hg_bdd u) hN
        (seqMulDiff u w) hw'_supp hw'_bdd
      refine le_trans hrec (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl (fun u' _ => ?_)
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hgl' : g u l' = mapMulDiff (slotDirections sys.T l 0) u (f l) := by
        simp only [g, l', m₀, slotDirections, Fin.cons_zero]
        rw [succAbove_zero_succAbove_stepDownSlot]
      have hS' : slotDirections Rsys.T l' = fun r : Fin (k + 1) => slotDirections sys.T l r.succ := by
        ext r x
        exact congrArg (fun e : X ≃ᵐ X => e x) (slotDirections_stepDownMPS sys l r)
      have hScons : slotDirections sys.T l =
          Fin.cons (slotDirections sys.T l 0) (fun r : Fin (k + 1) => slotDirections sys.T l r.succ) := by
        ext r x; refine Fin.cases ?_ ?_ r <;> simp
      rw [hgl', hS']
      conv_rhs => rw [hScons]
      exact (iterMapMulDiff_cons _ _ _ _ (f l) x).symm
    -- Step 6: Combine and reindex Fin.cons
    refine le_trans hstep3 ?_
    calc ((2 : ℝ) ^ (2 ^ (k + 1) - 1) / (N : ℝ)) *
            ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_u u) ^ (2 ^ k)
        ≤ ((2 : ℝ) ^ (2 ^ (k + 1) - 1) / (N : ℝ)) *
            ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ((Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
                ∑ u' : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ‖∫ x, iterMapMulDiff (slotDirections sys.T l)
                    (Fin.cons u (fun r => (u' r).1)) (f l) x ∂μ‖) := by
          gcongr with u hu
          exact hIH u hu
      _ = (Bconst (k + 2) / (N : ℝ) ^ (k + 2)) *
            ∑ u : Fin (k + 2) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖ := by
          rw [← Finset.mul_sum, ← mul_assoc]
          have hconst : ((2 : ℝ) ^ (2 ^ (k + 1) - 1) / (N : ℝ)) *
              (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) = Bconst (k + 2) / (N : ℝ) ^ (k + 2) := by
            rw [div_mul_div_comm, Bconst_succ_eq (k + 1) (by omega)]
            congr 1
            ring
          rw [hconst]
          congr 1
          rw [← Finset.sum_attach (Finset.Ioo (-(N : ℤ)) (N : ℤ)), ← Finset.univ_eq_attach,
            ← Fintype.sum_prod_type']
          let e : Finset.Ioo (-(N : ℤ)) (N : ℤ) × (Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) ≃
              (Fin (k + 2) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun v => (v 0, fun r => v r.succ)
              left_inv := fun ⟨a, b⟩ => by ext <;> simp
              right_inv := fun v => by ext r; refine Fin.cases ?_ ?_ r <;> simp }
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          have hv : (fun r : Fin (k + 2) => (e p r).1) = Fin.cons p.1.1 (fun r => (p.2 r).1) := by
            ext r; refine Fin.cases ?_ ?_ r <;> simp [e]
          rw [hv]

/-- **Theorem 1(a), equation (4) (`eq:boxL2`)**:
Universal finite-scale $L^2$ box-seminorm bound for commuting measure-preserving maps. -/
theorem theorem1a_l2
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (sys : CommutingMPS X μ (k + 1)) (l : Fin (k + 1))
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    (∫ x, ‖multAvg w (prodSeq sys.T f x) N‖ ^ 2 ∂μ) ^ (2 ^ k) ≤
      (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
        ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖ := by
  let w' : ℤ → ℂ := fun n => if 1 ≤ n ∧ n ≤ (N : ℤ) then w n.toNat else 0
  have hw'_supp : IsSupportedOnIcc N w' := fun n hn => by simp [w', hn]
  have hw'_bdd : ∀ n, ‖w' n‖ ≤ 1 := fun n => by
    unfold w'
    split_ifs
    · exact hw _
    · simp
  simpa only [multAvg_eq_multAvgZ] using
    theorem1a_l2_aux k sys l f hf_meas hf_bdd hN w' hw'_supp hw'_bdd

/-- Indicator weight `W_{N,h}(n) = ∏_{ε ∈ {0,1}^{s+1}} 1_{[1,N]}(n + ε·h)` from Theorem 1(a). -/
def gowersCubeWeight {s : ℕ} (N : ℕ) (h : Fin (s + 1) → ℤ) (n : ℤ) : ℂ :=
  if ∀ ε : Fin (s + 1) → Bool, 1 ≤ n + cubeDot ε h ∧ n + cubeDot ε h ≤ (N : ℤ) then 1 else 0

lemma isSupportedOnIcc_gowersCubeWeight {s : ℕ} (N : ℕ) (h : Fin (s + 1) → ℤ) :
    IsSupportedOnIcc N (gowersCubeWeight N h) := by
  intro n hn
  unfold gowersCubeWeight
  have hnot : ¬ ∀ ε : Fin (s + 1) → Bool, 1 ≤ n + cubeDot ε h ∧ n + cubeDot ε h ≤ (N : ℤ) := by
    intro hall
    have h0 := hall (fun _ => false)
    have hdot : cubeDot (fun _ : Fin (s + 1) => false) h = 0 := by
      simp [cubeDot]
    rw [hdot, add_zero] at h0
    exact hn h0
  simp [hnot]

lemma norm_gowersCubeWeight_le {s : ℕ} (N : ℕ) (h : Fin (s + 1) → ℤ) (n : ℤ) :
    ‖gowersCubeWeight N h n‖ ≤ 1 := by
  unfold gowersCubeWeight
  split_ifs <;> simp

lemma gowersPow_truncSeq_prodSeq_eq {X : Type*} [MeasurableSpace X] {k s : ℕ}
    (T : Fin (k + 1) → X ≃ᵐ X) (f : Fin (k + 1) → X → ℂ)
    {N : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) (x : X) :
    gowersPow (s + 1) N (truncSeq N (prodSeq T f x)) =
      ((1 : ℂ) / (N : ℂ) ^ (s + 2)) *
        ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            gowersCubeWeight N (fun j => (h j).1) n *
              ∏ m : Fin (k + 1),
                iterMapMulDiff (fun _ : Fin (s + 1) => T m) (fun j => (h j).1) (f m)
                  (zpowMap (T m) n x) := by
  have hN0 : N ≠ 0 := by omega
  have hs0 : s + 1 ≠ 0 := by omega
  have hs1 : s + 1 ≠ 1 := by omega
  simp only [gowersPow, hN0, hs0, hs1, or_self, ↓reduceIte, gowersInner]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun n _ => ?_))
  by_cases hall : ∀ ε : Fin (s + 1) → Bool,
      1 ≤ n + cubeDot ε (fun j => (h j).1) ∧ n + cubeDot ε (fun j => (h j).1) ≤ (N : ℤ)
  · have hW : gowersCubeWeight N (fun j => (h j).1) n = 1 := by
      unfold gowersCubeWeight; simp [hall]
    rw [hW, one_mul]
    have hterm : ∀ ε : Fin (s + 1) → Bool,
        parityConj (cubeWeight ε) (truncSeq N (prodSeq T f x) (n + cubeDot ε (fun j => (h j).1))) =
        ∏ m : Fin (k + 1),
          parityConj (cubeWeight ε)
            (f m (composeShifts (fun _ : Fin (s + 1) => T m)
              (fun j => if ε j then (h j).1 else 0) (zpowMap (T m) n x))) := by
      intro ε
      have hε := hall ε
      simp only [truncSeq, hε, and_self, ↓reduceIte, prodSeq, parityConj_prod]
      refine Finset.prod_congr rfl (fun m _ => ?_)
      congr 2
      rw [composeShifts_const]
      change zpowMap (T m) (n + cubeDot ε (fun j => (h j).1)) x =
        zpowMap (T m) (cubeDot ε (fun j => (h j).1)) (zpowMap (T m) n x)
      rw [← zpowMap_add, add_comm]
    simp_rw [hterm]
    rw [Finset.prod_comm]
    rfl
  · have hW : gowersCubeWeight N (fun j => (h j).1) n = 0 := by
      unfold gowersCubeWeight; simp [hall]
    rw [hW, zero_mul]
    push Not at hall
    rcases hall with ⟨ε₀, hε₀⟩
    have hnot : ¬ (1 ≤ n + cubeDot ε₀ (fun j => (h j).1) ∧
        n + cubeDot ε₀ (fun j => (h j).1) ≤ (N : ℤ)) := by
      intro hmem; exact not_lt.mpr hmem.2 (hε₀ hmem.1)
    refine Finset.prod_eq_zero (Finset.mem_univ ε₀) ?_
    simp [truncSeq, hnot, parityConj_zero_val]

lemma integrable_gowersPow_truncSeq_prodSeq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {k s : ℕ}
    (T : Fin (k + 1) → X ≃ᵐ X) {f : Fin (k + 1) → X → ℂ}
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    Integrable (fun x : X => gowersPow (s + 1) N (truncSeq N (prodSeq T f x))) μ := by
  have hmeas : Measurable (fun x : X => gowersPow (s + 1) N (truncSeq N (prodSeq T f x))) := by
    simp_rw [gowersPow_truncSeq_prodSeq_eq T f hN hs]
    refine measurable_const.mul (Finset.measurable_sum _ fun h _ =>
      Finset.measurable_sum _ fun n _ => measurable_const.mul (Finset.measurable_prod _ fun m _ => ?_))
    exact (measurable_iterMapMulDiff _ _ (hf_meas m)).comp (measurable_zpowMap (T m) n)
  let C : ℝ := ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ^ (s + 1)
  refine Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => ?_)
  rw [gowersPow_truncSeq_prodSeq_eq T f hN hs x]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  calc (1 / (N : ℝ) ^ (s + 2)) * ‖∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            gowersCubeWeight N (fun j => (h j).1) n *
              ∏ m : Fin (k + 1),
                iterMapMulDiff (fun _ : Fin (s + 1) => T m) (fun j => (h j).1) (f m)
                  (zpowMap (T m) n x)‖
      ≤ (1 / (N : ℝ) ^ (s + 2)) * ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
        gcongr
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h _ =>
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_))
        rw [norm_mul, norm_prod]
        exact mul_le_one_of_nonneg (norm_gowersCubeWeight_le N _ n)
          (Finset.prod_nonneg fun m _ => norm_nonneg _)
          (finset_prod_le_one_of_nonneg (fun m _ => norm_nonneg _)
            (fun m _ => norm_iterMapMulDiff_le _ _ (hf_bdd m) _))
    _ = ((1 / (N : ℝ) ^ (s + 1)) * C) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, Int.card_Icc, nsmul_eq_mul, mul_one, Nat.cast_pow, C]
        have hcardN : ((N + 1 - 1 : ℤ).toNat : ℝ) = (N : ℝ) := by simp
        rw [hcardN, pow_succ]
        field_simp
    _ ≤ C := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (s + 1) := one_le_pow₀ (by exact_mod_cast hN)
        have h1 : (1 : ℝ) / (N : ℝ) ^ (s + 1) ≤ 1 := div_le_one_of_le₀ hN1 (by positivity)
        exact mul_le_of_le_one_left (by positivity) h1

/-- **Theorem 1(a), equation (5) (`eq:boxUk`)**:
Universal finite-scale Gowers $U^{s+1}$ box-seminorm bound for commuting measure-preserving maps. -/
theorem theorem1a_gowers
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (sys : CommutingMPS X μ (k + 1)) (l : Fin (k + 1))
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    (∫ x, (gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x))).re ∂μ) ^ (2 ^ k) ≤
      (Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
        ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ‖∫ x, iterMapMulDiff
              (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                (fun m : Fin k => slotDirections sys.T l m.succ))
              (Fin.append (fun j => (h j).1) (fun m => (u m).1))
              (f l) x ∂μ‖ := by
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hint : Integrable (fun x : X => gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x))) μ :=
    integrable_gowersPow_truncSeq_prodSeq sys.T hf_meas hf_bdd hN hs
  have hre : ∫ x, (gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x))).re ∂μ =
      (∫ x, gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x)) ∂μ).re :=
    integral_re hint
  cases k with
  | zero =>
    have hl : l = 0 := by ext; omega
    subst hl
    have hD : Dconst 1 s = 1 := by simp [Dconst]
    rw [pow_zero, pow_one, hD, hre]
    have h_int_eq :
        ∫ x, gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x)) ∂μ =
          ((1 : ℂ) / (N : ℂ) ^ (s + 1)) *
            ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                gowersCubeWeight N (fun j => (h j).1) n) *
              ∫ x, iterMapMulDiff (fun _ : Fin (s + 1) => sys.T 0) (fun j => (h j).1) (f 0) x ∂μ := by
      simp_rw [gowersPow_truncSeq_prodSeq_eq sys.T f hN hs]
      rw [integral_const_mul]
      have hterm_int : ∀ (h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) (n : ℤ),
          Integrable (fun x : X =>
            gowersCubeWeight N (fun j => (h j).1) n *
              ∏ m : Fin 1, iterMapMulDiff (fun _ : Fin (s + 1) => sys.T m) (fun j => (h j).1)
                (f m) (zpowMap (sys.T m) n x)) μ := by
        intro h n
        refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
        · exact (measurable_const.mul (Finset.measurable_prod _ fun m _ =>
            (measurable_iterMapMulDiff _ _ (hf_meas m)).comp (measurable_zpowMap (sys.T m) n))).aestronglyMeasurable
        · rw [norm_mul, norm_prod]
          exact mul_le_one_of_nonneg (norm_gowersCubeWeight_le N _ n)
            (Finset.prod_nonneg fun m _ => norm_nonneg _)
            (finset_prod_le_one_of_nonneg (fun m _ => norm_nonneg _)
              (fun m _ => norm_iterMapMulDiff_le _ _ (hf_bdd m) _))
      rw [integral_finsetSum _ (fun h _ => integrable_finsetSum _ (fun n _ => hterm_int h n))]
      have hinner : ∀ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∫ x, (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            gowersCubeWeight N (fun j => (h j).1) n *
              ∏ m : Fin 1, iterMapMulDiff (fun _ : Fin (s + 1) => sys.T m) (fun j => (h j).1)
                (f m) (zpowMap (sys.T m) n x)) ∂μ =
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), gowersCubeWeight N (fun j => (h j).1) n) *
            ∫ x, iterMapMulDiff (fun _ : Fin (s + 1) => sys.T 0) (fun j => (h j).1) (f 0) x ∂μ := by
        intro h
        rw [integral_finsetSum _ (fun n _ => hterm_int h n), Finset.sum_mul]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        simp only [Fin.prod_univ_one]
        rw [integral_const_mul]
        congr 1
        exact (measurePreserving_zpowEquiv (sys.mp 0) n).integral_comp'
          (g := iterMapMulDiff (fun _ : Fin (s + 1) => sys.T 0) (fun j => (h j).1) (f 0))
      rw [Finset.sum_congr rfl (fun h _ => hinner h)]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [pow_succ]
      ring
    refine le_trans (Complex.re_le_norm _) ?_
    rw [h_int_eq, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h _ => ?_)
    rw [Fintype.sum_unique, norm_mul]
    have hWle : ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        gowersCubeWeight N (fun j => (h j).1) n‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      calc (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), gowersCubeWeight N (fun j => (h j).1) n‖
          ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖gowersCubeWeight N (fun j => (h j).1) n‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (1 / (N : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
            gcongr with n _; exact norm_gowersCubeWeight_le N _ n
        _ = 1 := by
            simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one, one_div]
            have hcard : ((N + 1 - 1 : ℤ).toNat : ℝ) = (N : ℝ) := by simp
            rw [hcard, inv_mul_cancel₀ (ne_of_gt hNpos)]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hWle) (le_of_eq ?_)
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hS : (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T 0 0)
        (fun m : Fin 0 => slotDirections sys.T 0 m.succ)) =
        fun _ : Fin ((s + 1) + 0) => sys.T 0 := by
      ext j y
      have hj : j = Fin.castAdd 0 j := by ext; simp
      conv_lhs => rw [hj, Fin.append_left]
      simp [slotDirections]
    have hh : Fin.append (fun j : Fin (s + 1) => (h j).1)
        (fun m : Fin 0 => ((default : Fin 0 → Finset.Ioo (-(N : ℤ)) (N : ℤ)) m).1) =
        fun j : Fin ((s + 1) + 0) => (h j).1 := by
      ext j
      have hj : j = Fin.castAdd 0 j := by ext; simp
      conv_lhs => rw [hj, Fin.append_left]
    rw [hS, hh]
  | succ k =>
    let m₀ : Fin (k + 2) := l.succAbove 0
    let Rsys : CommutingMPS X μ (k + 1) := stepDownMPS sys l
    let l' : Fin (k + 1) := stepDownSlot l
    let g : (Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) → Fin (k + 1) → X → ℂ :=
      fun h r => iterMapMulDiff (fun _ : Fin (s + 1) => sys.T (m₀.succAbove r))
        (fun j => (h j).1) (f (m₀.succAbove r))
    have hg_meas : ∀ h r, Measurable (g h r) := fun h r =>
      measurable_iterMapMulDiff _ _ (hf_meas _)
    have hg_bdd : ∀ h r x, ‖g h r x‖ ≤ 1 := fun h r x =>
      norm_iterMapMulDiff_le _ _ (hf_bdd _) x
    let Bs : (Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) → X → ℂ :=
      fun h x => multAvgZ (gowersCubeWeight N (fun j => (h j).1)) (prodSeq Rsys.T (g h) x) N
    have hBs_meas : ∀ h, Measurable (Bs h) := fun h =>
      measurable_multAvgZ_prodSeq Rsys.T (hg_meas h) _ N
    have hBs_bdd : ∀ h x, ‖Bs h x‖ ≤ 1 := fun h x =>
      norm_multAvgZ_prodSeq_le Rsys.T (hg_bdd h) (norm_gowersCubeWeight_le N _) N x
    -- Step 1: Change of variables x ↦ (T m₀)^{-n} x inside the integral
    have h_int_eq :
        ∫ x, gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x)) ∂μ =
          ((1 : ℂ) / (N : ℂ) ^ (s + 1)) *
            ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ∫ x, iterMapMulDiff (fun _ : Fin (s + 1) => sys.T m₀) (fun j => (h j).1) (f m₀) x *
                Bs h x ∂μ := by
      simp_rw [gowersPow_truncSeq_prodSeq_eq sys.T f hN hs]
      rw [integral_const_mul]
      have hterm_int : ∀ (h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) (n : ℤ),
          Integrable (fun x : X =>
            gowersCubeWeight N (fun j => (h j).1) n *
              ∏ m : Fin (k + 2),
                iterMapMulDiff (fun _ : Fin (s + 1) => sys.T m) (fun j => (h j).1)
                  (f m) (zpowMap (sys.T m) n x)) μ := by
        intro h n
        refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
        · exact (measurable_const.mul (Finset.measurable_prod _ fun m _ =>
            (measurable_iterMapMulDiff _ _ (hf_meas m)).comp (measurable_zpowMap (sys.T m) n))).aestronglyMeasurable
        · rw [norm_mul, norm_prod]
          exact mul_le_one_of_nonneg (norm_gowersCubeWeight_le N _ n)
            (Finset.prod_nonneg fun m _ => norm_nonneg _)
            (finset_prod_le_one_of_nonneg (fun m _ => norm_nonneg _)
              (fun m _ => norm_iterMapMulDiff_le _ _ (hf_bdd m) _))
      rw [integral_finsetSum _ (fun h _ => integrable_finsetSum _ (fun n _ => hterm_int h n))]
      have hinner : ∀ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ((1 : ℂ) / (N : ℂ)) *
            ∫ x, (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              gowersCubeWeight N (fun j => (h j).1) n *
                ∏ m : Fin (k + 2),
                  iterMapMulDiff (fun _ : Fin (s + 1) => sys.T m) (fun j => (h j).1)
                    (f m) (zpowMap (sys.T m) n x)) ∂μ =
          ∫ x, iterMapMulDiff (fun _ : Fin (s + 1) => sys.T m₀) (fun j => (h j).1) (f m₀) x *
            Bs h x ∂μ := by
        intro h
        rw [integral_finsetSum _ (fun n _ => hterm_int h n)]
        have hcov : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∫ x, gowersCubeWeight N (fun j => (h j).1) n *
              ∏ m : Fin (k + 2),
                iterMapMulDiff (fun _ : Fin (s + 1) => sys.T m) (fun j => (h j).1)
                  (f m) (zpowMap (sys.T m) n x) ∂μ =
            ∫ x, iterMapMulDiff (fun _ : Fin (s + 1) => sys.T m₀) (fun j => (h j).1) (f m₀) x *
              (gowersCubeWeight N (fun j => (h j).1) n * prodSeq Rsys.T (g h) x n) ∂μ := by
          intro n hn
          rw [Finset.mem_Icc] at hn
          have hmp := measurePreserving_zpowEquiv (sys.mp m₀) (-n)
          rw [← hmp.integral_comp']
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          simp only [zpowEquiv_apply]
          rw [Fin.prod_univ_succAbove _ m₀, zpowMap_neg_cancel]
          simp only [prodSeq, hn.1, ↓reduceIte]
          have hprod : ∏ r : Fin (k + 1),
              iterMapMulDiff (fun _ : Fin (s + 1) => sys.T (m₀.succAbove r)) (fun j => (h j).1)
                (f (m₀.succAbove r)) (zpowMap (sys.T (m₀.succAbove r)) n (zpowMap (sys.T m₀) (-n) x)) =
              ∏ r : Fin (k + 1), g h r (zpowMap (Rsys.T r) n x) := by
            refine Finset.prod_congr rfl (fun r _ => ?_)
            simp only [g]
            congr 1
            exact (zpowMap_symm_trans_eq (sys.comm m₀ (m₀.succAbove r)) n x).symm
          rw [hprod]
          ring
        rw [Finset.sum_congr rfl hcov]
        have hterm2_int : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            Integrable (fun x : X =>
              iterMapMulDiff (fun _ : Fin (s + 1) => sys.T m₀) (fun j => (h j).1) (f m₀) x *
                (gowersCubeWeight N (fun j => (h j).1) n * prodSeq Rsys.T (g h) x n)) μ := by
          intro n _
          refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
          · exact ((measurable_iterMapMulDiff _ _ (hf_meas m₀)).mul
              (measurable_const.mul (measurable_prodSeq_at Rsys.T (hg_meas h) n))).aestronglyMeasurable
          · rw [norm_mul, norm_mul]
            exact mul_le_one_of_nonneg (norm_iterMapMulDiff_le _ _ (hf_bdd m₀) _) (by positivity)
              (mul_le_one_of_nonneg (norm_gowersCubeWeight_le N _ n) (norm_nonneg _)
                (norm_prodSeq_le Rsys.T (hg_bdd h) x n))
        rw [← integral_finsetSum _ hterm2_int, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Bs, multAvgZ, hN0, ↓reduceIte, ← Finset.mul_sum]
        ring
      have hdiv : ((1 : ℂ) / (N : ℂ) ^ (s + 2)) =
          ((1 : ℂ) / (N : ℂ) ^ (s + 1)) * ((1 : ℂ) / (N : ℂ)) := by
        rw [pow_succ]; ring
      rw [hdiv, mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun h _ => hinner h)
    -- Step 2: Bound |J_N| via triangle inequality
    set J_N : ℝ := ∫ x, (gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x))).re ∂μ
    have hJN_abs : |J_N| ≤ (1 / (N : ℝ) ^ (s + 1)) *
        ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), ∫ x, ‖Bs h x‖ ∂μ := by
      rw [show J_N = (∫ x, gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x)) ∂μ).re from hre]
      refine le_trans (Complex.abs_re_le_norm _) ?_
      rw [h_int_eq, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h _ => ?_)
      refine le_trans (norm_integral_le_integral_norm _) ?_
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) ?_ ?_
      · exact Integrable.of_bound (hBs_meas h).norm.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hBs_bdd h x)
      · exact Filter.Eventually.of_forall fun x => by
          dsimp only
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_iterMapMulDiff_le _ _ (hf_bdd m₀) x)
    -- Step 3: Cauchy-Schwarz in (h, x)
    set I_s : (Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) → ℝ := fun h => ∫ x, ‖Bs h x‖ ^ 2 ∂μ
    have hIs_nn : ∀ h, 0 ≤ I_s h := fun h => integral_nonneg (fun x => sq_nonneg _)
    have hcard_h : ((Finset.univ : Finset (Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ))).card : ℝ) ≤
        (2 * (N : ℝ)) ^ (s + 1) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (card_Ioo_neg_self_le N) (s + 1)
    have hstep2 : J_N ^ 2 ≤
        (4 : ℝ) ^ (s + 1) *
          ((1 / (2 * (N : ℝ)) ^ (s + 1)) *
            ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), I_s h) := by
      have h1 : J_N ^ 2 ≤
          ((1 / (N : ℝ) ^ (s + 1)) *
            ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), ∫ x, ‖Bs h x‖ ∂μ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hJN_abs 2
      have h2 := sq_sum_le_card_mul_sum_sq
        (Finset.univ : Finset (Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)))
        (fun h => ∫ x, ‖Bs h x‖ ∂μ)
      have h3 : ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), (∫ x, ‖Bs h x‖ ∂μ) ^ 2 ≤
          ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), I_s h :=
        Finset.sum_le_sum fun h _ => sq_integral_norm_le_integral_norm_sq (hBs_meas h) ⟨1, hBs_bdd h⟩
      calc J_N ^ 2
          ≤ (1 / (N : ℝ) ^ (s + 1)) ^ 2 *
              (∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), ∫ x, ‖Bs h x‖ ∂μ) ^ 2 := by
            simpa [mul_pow] using h1
        _ ≤ (1 / (N : ℝ) ^ (s + 1)) ^ 2 *
              (((Finset.univ : Finset (Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ))).card : ℝ) *
                ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), (∫ x, ‖Bs h x‖ ∂μ) ^ 2) := by
            gcongr
        _ ≤ (1 / (N : ℝ) ^ (s + 1)) ^ 2 *
              ((2 * (N : ℝ)) ^ (s + 1) *
                ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), I_s h) := by
            gcongr
        _ = (4 : ℝ) ^ (s + 1) *
              ((1 / (2 * (N : ℝ)) ^ (s + 1)) *
                ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), I_s h) := by
            have h4 : (4 : ℝ) ^ (s + 1) = (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ (s + 1) := by
              rw [← mul_pow]; norm_num
            rw [mul_pow, h4]
            have hNne : (N : ℝ) ^ (s + 1) ≠ 0 := by positivity
            have h2ne : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
            field_simp
    -- Step 4: Raise to power 2^k and apply Jensen
    have hpow_eq : J_N ^ (2 ^ (k + 1)) = (J_N ^ 2) ^ (2 ^ k) := by
      rw [← pow_mul, mul_comm, pow_succ]
    have hstep3 : J_N ^ (2 ^ (k + 1)) ≤
        ((2 : ℝ) ^ ((s + 1) * (2 ^ (k + 1) - 1)) / (N : ℝ) ^ (s + 1)) *
          ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_s h) ^ (2 ^ k) := by
      rw [hpow_eq]
      have hp1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hpne : 2 ^ k ≠ 0 := by omega
      have hjensen :
          ((1 / (2 * (N : ℝ)) ^ (s + 1)) *
            ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), I_s h) ^ (2 ^ k) ≤
          (1 / (2 * (N : ℝ)) ^ (s + 1)) *
            ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_s h) ^ (2 ^ k) := by
        rw [mul_pow]
        have hps := pow_sum_le_card_mul_sum_pow
          (Finset.univ : Finset (Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)))
          I_s (fun h _ => hIs_nn h) hp1
        have hcardpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_h (2 ^ k - 1)
        calc (1 / (2 * (N : ℝ)) ^ (s + 1)) ^ (2 ^ k) *
                (∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), I_s h) ^ (2 ^ k)
            ≤ (1 / (2 * (N : ℝ)) ^ (s + 1)) ^ (2 ^ k) *
                (((Finset.univ : Finset (Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ))).card : ℝ) ^ (2 ^ k - 1) *
                  ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_s h) ^ (2 ^ k)) := by
              gcongr
          _ ≤ (1 / (2 * (N : ℝ)) ^ (s + 1)) ^ (2 ^ k) *
                (((2 * (N : ℝ)) ^ (s + 1)) ^ (2 ^ k - 1) *
                  ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_s h) ^ (2 ^ k)) := by
              gcongr
          _ = (1 / (2 * (N : ℝ)) ^ (s + 1)) *
                ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_s h) ^ (2 ^ k) := by
              rw [← mul_assoc]
              congr 1
              set M : ℝ := (2 * (N : ℝ)) ^ (s + 1)
              have hMne : M ≠ 0 := by positivity
              rw [one_div, inv_pow, ← pow_sub_one_mul hpne M, mul_inv,
                mul_comm (M ^ (2 ^ k - 1))⁻¹, mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero _ hMne), mul_one]
      calc (J_N ^ 2) ^ (2 ^ k)
          ≤ ((4 : ℝ) ^ (s + 1) * ((1 / (2 * (N : ℝ)) ^ (s + 1)) *
              ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), I_s h)) ^ (2 ^ k) :=
            pow_le_pow_left₀ (sq_nonneg _) hstep2 _
        _ = ((4 : ℝ) ^ (s + 1)) ^ (2 ^ k) *
              ((1 / (2 * (N : ℝ)) ^ (s + 1)) *
                ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), I_s h) ^ (2 ^ k) :=
            mul_pow _ _ _
        _ ≤ ((4 : ℝ) ^ (s + 1)) ^ (2 ^ k) *
              ((1 / (2 * (N : ℝ)) ^ (s + 1)) *
                ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_s h) ^ (2 ^ k)) := by
            gcongr
        _ = ((2 : ℝ) ^ ((s + 1) * (2 ^ (k + 1) - 1)) / (N : ℝ) ^ (s + 1)) *
              ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_s h) ^ (2 ^ k) := by
            rw [← mul_assoc]
            congr 1
            have h4 : ((4 : ℝ) ^ (s + 1)) ^ (2 ^ k) = (2 : ℝ) ^ ((s + 1) * 2 ^ (k + 1)) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
              congr 1
              rw [pow_succ]; ring
            have h2split : (2 : ℝ) ^ ((s + 1) * 2 ^ (k + 1)) =
                (2 : ℝ) ^ ((s + 1) * (2 ^ (k + 1) - 1)) * (2 : ℝ) ^ (s + 1) := by
              rw [← pow_add]
              congr 1
              have hge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hge]
            rw [h4, h2split, mul_pow]
            have h2ne : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
            field_simp
    -- Step 5: Apply theorem1a_l2_aux to each I_s h
    have hIH : ∀ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (I_s h) ^ (2 ^ k) ≤
          (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
            ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ‖∫ x, iterMapMulDiff
                (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                  (fun m : Fin (k + 1) => slotDirections sys.T l m.succ))
                (Fin.append (fun j => (h j).1) (fun m => (u m).1))
                (f l) x ∂μ‖ := by
      intro h
      have hrec := theorem1a_l2_aux k Rsys l' (g h) (hg_meas h) (hg_bdd h) hN
        (gowersCubeWeight N (fun j => (h j).1))
        (isSupportedOnIcc_gowersCubeWeight N _)
        (norm_gowersCubeWeight_le N _)
      refine le_trans hrec (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl (fun u _ => ?_)
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hgl' : g h l' = iterMapMulDiff (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
          (fun j => (h j).1) (f l) := by
        simp only [g, l', m₀, slotDirections, Fin.cons_zero]
        rw [succAbove_zero_succAbove_stepDownSlot]
      have hS' : slotDirections Rsys.T l' = fun m : Fin (k + 1) => slotDirections sys.T l m.succ := by
        ext m y
        exact congrArg (fun e : X ≃ᵐ X => e y) (slotDirections_stepDownMPS sys l m)
      rw [hgl', hS']
      exact (iterMapMulDiff_append _ _ _ _ (f l) x).symm
    -- Step 6: Combine prefactors
    refine le_trans hstep3 ?_
    calc ((2 : ℝ) ^ ((s + 1) * (2 ^ (k + 1) - 1)) / (N : ℝ) ^ (s + 1)) *
            ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), (I_s h) ^ (2 ^ k)
        ≤ ((2 : ℝ) ^ ((s + 1) * (2 ^ (k + 1) - 1)) / (N : ℝ) ^ (s + 1)) *
            ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ((Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
                ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ‖∫ x, iterMapMulDiff
                    (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                      (fun m : Fin (k + 1) => slotDirections sys.T l m.succ))
                    (Fin.append (fun j => (h j).1) (fun m => (u m).1))
                    (f l) x ∂μ‖) := by
          gcongr with h _
          exact hIH h
      _ = (Dconst (k + 2) s / (N : ℝ) ^ (s + (k + 2))) *
            ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ‖∫ x, iterMapMulDiff
                  (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                    (fun m : Fin (k + 1) => slotDirections sys.T l m.succ))
                  (Fin.append (fun j => (h j).1) (fun m => (u m).1))
                  (f l) x ∂μ‖ := by
          rw [← Finset.mul_sum, ← mul_assoc]
          congr 1
          have hD : Dconst (k + 2) s =
              (2 : ℝ) ^ ((s + 1) * (2 ^ (k + 1) - 1)) * Bconst (k + 1) := by
            simp [Dconst]
          rw [hD, div_mul_div_comm, ← pow_add]
          congr 1
          ring_nf

/-! ### 5. Free Haar lift construction and Theorem 1(b) -/

/-- Fiber space `U(d)^{ℤ^k}` for the free Haar lift of Theorem 1(b). -/
abbrev HaarFiber (k d : ℕ) := (Fin k → ℤ) → Matrix.unitaryGroup (Fin d) ℂ

instance instSecondCountableTopologyMatrixComplex (d : ℕ) :
    SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
  inferInstanceAs <| SecondCountableTopology (Fin d → Fin d → ℂ)

instance instMeasurableMul₂UnitaryGroup (d : ℕ) :
    MeasurableMul₂ (Matrix.unitaryGroup (Fin d) ℂ) where
  measurable_mul := by
    refine Measurable.subtype_mk ?_
    rw [Matrix.measurable_iff]
    intro r s
    have hmul : (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        ((p.1 : Matrix (Fin d) (Fin d) ℂ) * (p.2 : Matrix (Fin d) (Fin d) ℂ)) r s) =
        fun p => ∑ t : Fin d, p.1.1 r t * p.2.1 t s := by
      funext p
      exact Matrix.mul_apply (M := p.1.1) (N := p.2.1)
    change Measurable (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
      ((p.1 : Matrix (Fin d) (Fin d) ℂ) * (p.2 : Matrix (Fin d) (Fin d) ℂ)) r s)
    rw [hmul]
    refine Finset.measurable_sum _ (fun t _ => ?_)
    exact ((Matrix.measurable_apply.comp measurable_subtypeVal).comp measurable_fst).mul
      ((Matrix.measurable_apply.comp measurable_subtypeVal).comp measurable_snd)

instance instMeasurableInvUnitaryGroup (d : ℕ) :
    MeasurableInv (Matrix.unitaryGroup (Fin d) ℂ) where
  measurable_inv := by
    refine Measurable.subtype_mk ?_
    rw [Matrix.measurable_iff]
    intro r s
    change Measurable (fun U : Matrix.unitaryGroup (Fin d) ℂ => starRingEnd ℂ (U.1 s r))
    exact Complex.continuous_conj.measurable.comp
      (Matrix.measurable_apply.comp measurable_subtypeVal)

/-- Normalized Haar probability measure on the compact unitary group `U(d)`. -/
noncomputable def unitaryHaarMeasure (d : ℕ) : Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ))

instance instIsProbabilityMeasureUnitaryHaar (d : ℕ) :
    IsProbabilityMeasure (unitaryHaarMeasure d) where
  measure_univ := by
    unfold unitaryHaarMeasure
    have htop : (Set.univ : Set (Matrix.unitaryGroup (Fin d) ℂ)) =
        (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ)) :=
      (TopologicalSpace.PositiveCompacts.coe_top).symm
    rw [htop]
    exact Measure.haarMeasure_self

instance instIsMulLeftInvariantUnitaryHaar (d : ℕ) :
    Measure.IsMulLeftInvariant (unitaryHaarMeasure d) :=
  Measure.isMulLeftInvariant_haarMeasure _

/-- Product Haar probability measure `m_{U(d)}^{\otimes ℤ^k}` on `HaarFiber k d`. -/
noncomputable def haarFiberMeasure (k d : ℕ) : Measure (HaarFiber k d) :=
  Measure.infinitePi (fun _ : Fin k → ℤ => unitaryHaarMeasure d)

instance instIsProbabilityMeasureHaarFiber (k d : ℕ) :
    IsProbabilityMeasure (haarFiberMeasure k d) := by
  unfold haarFiberMeasure
  infer_instance

/-- Lift probability measure `μ̃ = μ × m_{U(d)}^{\otimes ℤ^k}` on `X × HaarFiber k d`. -/
noncomputable def haarLiftMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (k d : ℕ) : Measure (X × HaarFiber k d) :=
  μ.prod (haarFiberMeasure k d)

instance instIsProbabilityMeasureHaarLift {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (k d : ℕ) :
    IsProbabilityMeasure (haarLiftMeasure μ k d) := by
  unfold haarLiftMeasure
  infer_instance

/-- Every entry of a unitary matrix has norm at most `1`. -/
lemma norm_unitary_entry_le_one {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (a b : Fin d) :
    ‖U.1 a b‖ ≤ 1 := by
  have h1 : (star U.1 * U.1) b b = 1 := by
    rw [Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.one_apply_eq]
  have hsum : ∑ a' : Fin d, ‖U.1 a' b‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h1
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.one_re, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    have : starRingEnd ℂ (U.1 a' b) * U.1 a' b = ((‖U.1 a' b‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    change (‖U.1 a' b‖ ^ 2 : ℝ) = (starRingEnd ℂ (U.1 a' b) * U.1 a' b).re
    rw [this, Complex.ofReal_re]
  have hle : ‖U.1 a b‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun a' => ‖U.1 a' b‖ ^ 2)
      (fun a' _ => sq_nonneg _) (Finset.mem_univ a)
  nlinarith [norm_nonneg (U.1 a b)]

/-- Coordinate shift `ω ↦ (h ↦ ω (h + v))` as a measurable automorphism of `HaarFiber k d`. -/
noncomputable def haarFiberShift (k d : ℕ) (v : Fin k → ℤ) : HaarFiber k d ≃ᵐ HaarFiber k d where
  toFun ω h := ω (h + v)
  invFun ω h := ω (h - v)
  left_inv ω := by ext h; simp
  right_inv ω := by ext h; simp
  measurable_toFun := Measurable.of_eval (fun h => measurable_pi_apply (h + v))
  measurable_invFun := Measurable.of_eval (fun h => measurable_pi_apply (h - v))

lemma measurePreserving_haarFiberShift (k d : ℕ) (v : Fin k → ℤ) :
    MeasurePreserving (haarFiberShift k d v) (haarFiberMeasure k d) (haarFiberMeasure k d) := by
  refine ⟨(haarFiberShift k d v).measurable, ?_⟩
  let e : (Fin k → ℤ) ≃ (Fin k → ℤ) := (Equiv.addRight v).symm
  have heq : (haarFiberShift k d v : HaarFiber k d → HaarFiber k d) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin k → ℤ => Matrix.unitaryGroup (Fin d) ℂ) e := by
    funext ω h
    have h1 : MeasurableEquiv.piCongrLeft (fun _ : Fin k → ℤ => Matrix.unitaryGroup (Fin d) ℂ) e ω h =
        ω (e.symm h) := by
      have h2 := MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin k → ℤ => Matrix.unitaryGroup (Fin d) ℂ) e ω (e.symm h)
      simpa using h2
    rw [h1]
    rfl
  rw [heq]
  exact Measure.infinitePi_map_piCongrLeft (μ := fun _ : Fin k → ℤ => unitaryHaarMeasure d) e

/-- Skew-product measure preservation: if `R` preserves `μ` and each fiber map `ψ x` preserves `ν`,
then `(x, ω) ↦ (R x, ψ x ω)` preserves `μ.prod ν`. -/
lemma measurePreserving_skewProd
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {ν : Measure Ω} [SigmaFinite μ] [SigmaFinite ν]
    {R : X → X} (hR : MeasurePreserving R μ μ)
    {ψ : X → Ω → Ω} (hΦ_meas : Measurable (fun p : X × Ω => (R p.1, ψ p.1 p.2)))
    (hψ_mp : ∀ x, MeasurePreserving (ψ x) ν ν) :
    MeasurePreserving (fun p : X × Ω => (R p.1, ψ p.1 p.2)) (μ.prod ν) (μ.prod ν) := by
  refine ⟨hΦ_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hΦ_meas hs, Measure.prod_apply (hΦ_meas hs), Measure.prod_apply hs]
  have hfiber : ∀ x : X,
      ν (Prod.mk x ⁻¹' ((fun p : X × Ω => (R p.1, ψ p.1 p.2)) ⁻¹' s)) =
      ν (Prod.mk (R x) ⁻¹' s) := by
    intro x
    have hpre : Prod.mk x ⁻¹' ((fun p : X × Ω => (R p.1, ψ p.1 p.2)) ⁻¹' s) =
        ψ x ⁻¹' (Prod.mk (R x) ⁻¹' s) := rfl
    rw [hpre]
    have hslice : MeasurableSet (Prod.mk (R x) ⁻¹' s) := measurable_prodMk_left hs
    rw [← Measure.map_apply (hψ_mp x).measurable hslice, (hψ_mp x).map_eq]
  simp_rw [hfiber]
  have hmeas_g : Measurable (fun y : X => ν (Prod.mk y ⁻¹' s)) :=
    measurable_measure_prodMk_left hs
  rw [← lintegral_map hmeas_g hR.measurable, hR.map_eq]

/-- Free-action group element `T^h = ∏_{q : Fin k} T_{i.succAbove q}^{h_q}` on `X`. -/
def baseLatticeAction {X : Type*} [MeasurableSpace X] {k : ℕ}
    (T : Fin (k + 1) → X ≃ᵐ X) (i : Fin (k + 1)) (h : Fin k → ℤ) : Equiv.Perm X :=
  composeShifts (fun q : Fin k => T (i.succAbove q)) h

/-- Lifted coordinate shift `T̃_{i.succAbove q}(x, ω) = (T_{i.succAbove q} x, h ↦ ω(h + e_q))`. -/
noncomputable def haarLiftShiftMap {X : Type*} [MeasurableSpace X] {k : ℕ}
    (T : Fin (k + 1) → X ≃ᵐ X) (i : Fin (k + 1)) (d : ℕ) (q : Fin k) :
    X × HaarFiber k d ≃ᵐ X × HaarFiber k d :=
  (T (i.succAbove q)).prodCongr (haarFiberShift k d (Pi.single q 1))

/-- Lifted cocycle skew transformation `S̃_R(x, ω) = (R x, h ↦ A(T^h x) * ω h)`. -/
noncomputable def haarLiftCocycleMap {X : Type*} [MeasurableSpace X] {k d : ℕ}
    (T : Fin (k + 1) → X ≃ᵐ X) (i j : Fin (k + 1))
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A) :
    X × HaarFiber k d ≃ᵐ X × HaarFiber k d :=
  let R : X ≃ᵐ X := (T j).symm.trans (T i)
  { toFun := fun p => (R p.1, fun h => A (baseLatticeAction T i h p.1) * p.2 h)
    invFun := fun p => (R.symm p.1, fun h => (A (baseLatticeAction T i h (R.symm p.1)))⁻¹ * p.2 h)
    left_inv := fun ⟨x, ω⟩ => Prod.ext (by simp [R]) (funext fun h => by simp [R])
    right_inv := fun ⟨x, ω⟩ => Prod.ext (by simp [R]) (funext fun h => by simp [R])
    measurable_toFun := by
      refine (R.measurable.comp measurable_fst).prodMk (Measurable.of_eval fun h => ?_)
      have h1 : Measurable (fun p : X × HaarFiber k d => A (baseLatticeAction T i h p.1)) :=
        hA.comp ((measurable_composeShifts (fun q : Fin k => T (i.succAbove q)) h).comp measurable_fst)
      have h2 : Measurable (fun p : X × HaarFiber k d => p.2 h) :=
        (measurable_pi_apply h).comp measurable_snd
      exact h1.mul h2
    measurable_invFun := by
      refine (R.symm.measurable.comp measurable_fst).prodMk (Measurable.of_eval fun h => ?_)
      have h1 : Measurable (fun p : X × HaarFiber k d =>
          (A (baseLatticeAction T i h (R.symm p.1)))⁻¹) :=
        (hA.comp ((measurable_composeShifts (fun q : Fin k => T (i.succAbove q)) h).comp
          (R.symm.measurable.comp measurable_fst))).inv
      have h2 : Measurable (fun p : X × HaarFiber k d => p.2 h) :=
        (measurable_pi_apply h).comp measurable_snd
      exact h1.mul h2 }

lemma measurePreserving_haarLiftCocycleMap
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (i j : Fin (k + 1))
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A) :
    MeasurePreserving (haarLiftCocycleMap sys.T i j A hA)
      (haarLiftMeasure μ k d) (haarLiftMeasure μ k d) := by
  let R : X ≃ᵐ X := (sys.T j).symm.trans (sys.T i)
  have hR : MeasurePreserving R μ μ := (sys.mp i).comp ((sys.mp j).symm (sys.T j))
  unfold haarLiftMeasure
  refine measurePreserving_skewProd (μ := μ) (ν := haarFiberMeasure k d) (R := R)
    (ψ := fun x ω h => A (baseLatticeAction sys.T i h x) * ω h)
    hR (show Measurable (fun p : X × HaarFiber k d =>
        (R p.1, fun h => A (baseLatticeAction sys.T i h p.1) * p.2 h)) from
      (haarLiftCocycleMap sys.T i j A hA).measurable) (fun x => ?_)
  refine ⟨Measurable.of_eval (fun h => measurable_const.mul (measurable_pi_apply h)), ?_⟩
  unfold haarFiberMeasure
  rw [Measure.infinitePi_map_pi (μ := fun _ : Fin k → ℤ => unitaryHaarMeasure d)
    (f := fun h u => A (baseLatticeAction sys.T i h x) * u)
    (fun h => measurable_const.mul measurable_id)]
  congr 1
  funext h
  exact (measurePreserving_mul_left (unitaryHaarMeasure d)
    (A (baseLatticeAction sys.T i h x))).map_eq

lemma haarLiftCocycleMap_comm_shift
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (i j : Fin (k + 1))
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A) (q : Fin k) :
    Commute (haarLiftCocycleMap sys.T i j A hA).toEquiv
      (haarLiftShiftMap sys.T i d q).toEquiv := by
  refine Equiv.Perm.ext fun ⟨x, ω⟩ => Prod.ext ?_ (funext fun h => ?_)
  · change ((sys.T j).symm.trans (sys.T i)) (sys.T (i.succAbove q) x) =
      sys.T (i.succAbove q) (((sys.T j).symm.trans (sys.T i)) x)
    have hR : ((sys.T j).symm.trans (sys.T i)).toEquiv =
        (sys.T i).toEquiv * (sys.T j).toEquiv⁻¹ := by ext y; rfl
    have hcomm : Commute ((sys.T j).symm.trans (sys.T i)).toEquiv (sys.T (i.succAbove q)).toEquiv := by
      rw [hR]
      exact (sys.comm i (i.succAbove q)).mul_left ((sys.comm j (i.succAbove q)).inv_left)
    exact congrArg (fun e : Equiv.Perm X => e x) hcomm.eq
  · change A (baseLatticeAction sys.T i h (sys.T (i.succAbove q) x)) * ω (h + Pi.single q 1) =
      A (baseLatticeAction sys.T i (h + Pi.single q 1) x) * ω (h + Pi.single q 1)
    congr 2
    unfold baseLatticeAction
    rw [composeShifts_add (fun r₁ r₂ => sys.comm (i.succAbove r₁) (i.succAbove r₂)),
      composeShifts_single, zpow_one]
    rfl

/-- Helper: unique `q : Fin k` such that `i.succAbove q = m` when `m ≠ i`. -/
noncomputable def succAboveInv {k : ℕ} (i m : Fin (k + 1)) (hm : m ≠ i) : Fin k :=
  Classical.choose (Fin.exists_succAbove_eq hm)

lemma succAbove_succAboveInv {k : ℕ} (i m : Fin (k + 1)) (hm : m ≠ i) :
    i.succAbove (succAboveInv i m hm) = m :=
  Classical.choose_spec (Fin.exists_succAbove_eq hm)

/-- The complete commuting measure-preserving system `(X̃, μ̃, T̃)` of Theorem 1(b). -/
noncomputable def haarLiftMPS
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (i j : Fin (k + 1)) (hij : i ≠ j)
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A) :
    CommutingMPS (X × HaarFiber k d) (haarLiftMeasure μ k d) (k + 1) where
  T m :=
    if hm : m = i then
      (haarLiftShiftMap sys.T i d (succAboveInv i j hij.symm)).trans
        (haarLiftCocycleMap sys.T i j A hA)
    else
      haarLiftShiftMap sys.T i d (succAboveInv i m hm)
  mp m := by
    split_ifs with hm
    · exact (measurePreserving_haarLiftCocycleMap sys i j A hA).comp
        ((sys.mp _).prod (measurePreserving_haarFiberShift k d _))
    · exact (sys.mp _).prod (measurePreserving_haarFiberShift k d _)
  comm m₁ m₂ := by
    have hshift_comm : ∀ q₁ q₂ : Fin k,
        Commute (haarLiftShiftMap sys.T i d q₁).toEquiv
          (haarLiftShiftMap sys.T i d q₂).toEquiv := by
      intro q₁ q₂
      refine Equiv.Perm.ext fun ⟨x, ω⟩ => Prod.ext ?_ (funext fun h => ?_)
      · exact congrArg (fun e : Equiv.Perm X => e x) (sys.comm _ _).eq
      · change ω (h + Pi.single q₁ 1 + Pi.single q₂ 1) = ω (h + Pi.single q₂ 1 + Pi.single q₁ 1)
        congr 1
        abel
    have htrans_toEquiv :
        ((haarLiftShiftMap sys.T i d (succAboveInv i j hij.symm)).trans
          (haarLiftCocycleMap sys.T i j A hA)).toEquiv =
        (haarLiftCocycleMap sys.T i j A hA).toEquiv *
          (haarLiftShiftMap sys.T i d (succAboveInv i j hij.symm)).toEquiv :=
      Equiv.Perm.ext fun _ => rfl
    split_ifs with h1 h2
    · exact Commute.refl _
    · rw [htrans_toEquiv]
      exact (haarLiftCocycleMap_comm_shift sys i j A hA _).mul_left (hshift_comm _ _)
    · rw [htrans_toEquiv]
      exact ((haarLiftCocycleMap_comm_shift sys i j A hA _).symm).mul_right (hshift_comm _ _)
    · exact hshift_comm _ _

lemma haarLiftMPS_fst
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (i j : Fin (k + 1)) (hij : i ≠ j)
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (m : Fin (k + 1)) (p : X × HaarFiber k d) :
    ((haarLiftMPS sys i j hij A hA).T m p).1 = sys.T m p.1 := by
  simp only [haarLiftMPS]
  split_ifs with hm
  · subst hm
    change (sys.T m) ((sys.T j).symm ((sys.T (m.succAbove (succAboveInv m j hij.symm))) p.1)) =
      sys.T m p.1
    rw [succAbove_succAboveInv, MeasurableEquiv.symm_apply_apply]
  · change (sys.T (i.succAbove (succAboveInv i m hm))) p.1 = sys.T m p.1
    rw [succAbove_succAboveInv]

lemma haarLiftMPS_symm_fst
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (i j : Fin (k + 1)) (hij : i ≠ j)
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (m : Fin (k + 1)) (p : X × HaarFiber k d) :
    (((haarLiftMPS sys i j hij A hA).T m).symm p).1 = (sys.T m).symm p.1 := by
  have h := haarLiftMPS_fst sys i j hij A hA m (((haarLiftMPS sys i j hij A hA).T m).symm p)
  rw [MeasurableEquiv.apply_symm_apply] at h
  calc (((haarLiftMPS sys i j hij A hA).T m).symm p).1
      = (sys.T m).symm (sys.T m (((haarLiftMPS sys i j hij A hA).T m).symm p).1) :=
        ((sys.T m).symm_apply_apply _).symm
    _ = (sys.T m).symm p.1 := by rw [← h]

lemma zpowMap_fst_of_fst
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {Tlift : X × Ω ≃ᵐ X × Ω} {T : X ≃ᵐ X}
    (hfst : ∀ p, (Tlift p).1 = T p.1)
    (hsymm : ∀ p, (Tlift.symm p).1 = T.symm p.1)
    (n : ℤ) (p : X × Ω) :
    (zpowMap Tlift n p).1 = zpowMap T n p.1 := by
  have hnat : ∀ k : ℕ, ∀ q, ((Tlift.toEquiv ^ k) q).1 = (T.toEquiv ^ k) q.1 := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      simp only [pow_succ', Equiv.Perm.mul_apply]
      change (Tlift ((Tlift.toEquiv ^ k) q)).1 = T ((T.toEquiv ^ k) q.1)
      rw [hfst, ih]
  have hnat_inv : ∀ k : ℕ, ∀ q, ((Tlift.symm.toEquiv ^ k) q).1 = (T.symm.toEquiv ^ k) q.1 := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      simp only [pow_succ', Equiv.Perm.mul_apply]
      change (Tlift.symm ((Tlift.symm.toEquiv ^ k) q)).1 = T.symm ((T.symm.toEquiv ^ k) q.1)
      rw [hsymm, ih]
  cases n with
  | ofNat k => exact hnat k p
  | negSucc k =>
    change ((Tlift.toEquiv ^ (k + 1))⁻¹ p).1 = ((T.toEquiv ^ (k + 1))⁻¹) p.1
    rw [← inv_pow, ← inv_pow]
    exact hnat_inv (k + 1) p

lemma composeShifts_fst_of_fst
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {r : ℕ}
    {Slift : Fin r → X × Ω ≃ᵐ X × Ω} {S : Fin r → X ≃ᵐ X}
    (hfst : ∀ j p, (Slift j p).1 = S j p.1)
    (hsymm : ∀ j p, ((Slift j).symm p).1 = (S j).symm p.1)
    (v : Fin r → ℤ) (p : X × Ω) :
    (composeShifts Slift v p).1 = composeShifts S v p.1 := by
  induction r with
  | zero => simp [composeShifts]
  | succ r ih =>
    have hSlift : Slift = Fin.cons (Slift 0) (fun j : Fin r => Slift j.succ) := by
      funext j; refine Fin.cases ?_ ?_ j <;> simp
    have hS : S = Fin.cons (S 0) (fun j : Fin r => S j.succ) := by
      ext j q; refine Fin.cases ?_ ?_ j <;> simp
    have hv : v = Fin.cons (v 0) (fun j : Fin r => v j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    rw [hSlift, hS, hv, composeShifts_cons, composeShifts_cons]
    simp only [Equiv.Perm.mul_apply]
    change (zpowMap (Slift 0) (v 0)
        (composeShifts (fun j : Fin r => Slift j.succ) (fun j => v j.succ) p)).1 =
      zpowMap (S 0) (v 0) (composeShifts (fun j : Fin r => S j.succ) (fun j => v j.succ) p.1)
    rw [zpowMap_fst_of_fst (hfst 0) (hsymm 0), ih (fun j => hfst j.succ) (fun j => hsymm j.succ)]

lemma zpowMap_haarLiftCocycleMap_nat
    {X : Type*} [MeasurableSpace X] {k d : ℕ}
    (T : Fin (k + 1) → X ≃ᵐ X) (i j : Fin (k + 1))
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (n : ℕ) (p : X × HaarFiber k d) :
    (zpowMap (haarLiftCocycleMap T i j A hA) (n : ℤ) p).1 =
      zpowMap ((T j).symm.trans (T i)) (n : ℤ) p.1 ∧
    (zpowMap (haarLiftCocycleMap T i j A hA) (n : ℤ) p).2 0 =
      cocycleIterate ((T j).symm.trans (T i)) A n p.1 * p.2 0 := by
  induction n with
  | zero =>
    simp [zpowMap_zero, cocycleIterate]
  | succ n ih =>
    have hsucc : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by omega
    have hstep : ∀ q : X × HaarFiber k d,
        haarLiftCocycleMap T i j A hA q =
          (((T j).symm.trans (T i)) q.1, fun h => A (baseLatticeAction T i h q.1) * q.2 h) :=
      fun _ => rfl
    rw [hsucc, zpowMap_add, zpowMap_one, zpowMap_add, zpowMap_one, hstep]
    constructor
    · dsimp only
      rw [ih.1]
    · dsimp only [cocycleIterate]
      rw [baseLatticeAction, composeShifts_zero, Equiv.Perm.one_apply, ih.1, ih.2, mul_assoc]

lemma zpowMap_haarLiftShiftMap_nat
    {X : Type*} [MeasurableSpace X] {k d : ℕ}
    (T : Fin (k + 1) → X ≃ᵐ X) (i : Fin (k + 1)) (q : Fin k)
    (n : ℕ) (p : X × HaarFiber k d) :
    zpowMap (haarLiftShiftMap T i d q) (n : ℤ) p =
      (zpowMap (T (i.succAbove q)) (n : ℤ) p.1,
        fun h => p.2 (h + (n : ℤ) • Pi.single q 1)) := by
  induction n with
  | zero =>
    ext
    · simp [zpowMap_zero]
    · simp [zpowMap_zero]
  | succ n ih =>
    have hsucc : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by omega
    rw [hsucc, zpowMap_add, zpowMap_one, zpowMap_add, zpowMap_one, ih]
    refine Prod.ext rfl (funext fun h => ?_)
    change p.2 (h + Pi.single q 1 + (n : ℤ) • Pi.single q 1) =
      p.2 (h + (1 + (n : ℤ)) • Pi.single q 1)
    rw [add_smul, one_smul]
    abel_nf

/-- Lifted functions `F̃_{m, c}` on `X × HaarFiber k d` from equation (18) (`eq:haarsplit`). -/
def haarLiftFun {X : Type*} {k d : ℕ} (i j : Fin (k + 1))
    (f : Fin (k + 1) → X → ℂ) (a b : Fin d) (c : Fin d) (m : Fin (k + 1))
    (p : X × HaarFiber k d) : ℂ :=
  if m = i then
    f i p.1 * (p.2 0).1 a c
  else if m = j then
    f j p.1 * starRingEnd ℂ ((p.2 0).1 b c)
  else
    f m p.1

lemma measurable_haarLiftFun {X : Type*} [MeasurableSpace X] {k d : ℕ}
    (i j : Fin (k + 1)) {f : Fin (k + 1) → X → ℂ} (hf_meas : ∀ m, Measurable (f m))
    (a b c : Fin d) (m : Fin (k + 1)) :
    Measurable (haarLiftFun i j f a b c m) := by
  have hentry : ∀ r₁ r₂ : Fin d, Measurable (fun p : X × HaarFiber k d => (p.2 0).1 r₁ r₂) := by
    intro r₁ r₂
    exact (Matrix.measurable_apply.comp measurable_subtypeVal).comp
      ((measurable_pi_apply (0 : Fin k → ℤ)).comp measurable_snd)
  unfold haarLiftFun
  split_ifs
  · exact ((hf_meas i).comp measurable_fst).mul (hentry a c)
  · exact ((hf_meas j).comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (hentry b c))
  · exact (hf_meas m).comp measurable_fst

lemma norm_haarLiftFun_le {X : Type*} [MeasurableSpace X] {k d : ℕ}
    (i j : Fin (k + 1)) {f : Fin (k + 1) → X → ℂ} (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    (a b c : Fin d) (m : Fin (k + 1)) (p : X × HaarFiber k d) :
    ‖haarLiftFun i j f a b c m p‖ ≤ 1 := by
  unfold haarLiftFun
  split_ifs
  · rw [norm_mul]
    exact mul_le_one_of_nonneg (hf_bdd i p.1) (norm_nonneg _) (norm_unitary_entry_le_one (p.2 0) a c)
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_one_of_nonneg (hf_bdd j p.1) (norm_nonneg _) (norm_unitary_entry_le_one (p.2 0) b c)
  · exact hf_bdd m p.1

/-- Pointwise factorization (18) (`eq:haarsplit`):
`g_x^{(A)}(n) = ∑_{c : Fin d} ∏_m F̃_{m, c}(T̃_m^n(x, ω))` for all `x, ω, n`. -/
lemma haarLift_pointwise_split
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (i j : Fin (k + 1)) (hij : i ≠ j)
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (a b : Fin d) (f : Fin (k + 1) → X → ℂ)
    (p : X × HaarFiber k d) (n : ℤ) :
    twistedProdSeq sys.T i j A a b f p.1 n =
      ∑ c : Fin d, prodSeq (haarLiftMPS sys i j hij A hA).T (haarLiftFun i j f a b c) p n := by
  unfold twistedProdSeq prodSeq
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte]
    set nNat : ℕ := n.toNat
    have hn_eq : (nNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    let Tlift := (haarLiftMPS sys i j hij A hA).T
    let R : X ≃ᵐ X := (sys.T j).symm.trans (sys.T i)
    let qj : Fin k := succAboveInv i j hij.symm
    let U : Matrix.unitaryGroup (Fin d) ℂ := cocycleIterate R A nNat (zpowMap (sys.T j) n p.1)
    let W : Matrix.unitaryGroup (Fin d) ℂ := p.2 (n • Pi.single qj 1)
    -- Compute (Tlift j ^ n p).2 0 = W
    have hTj : zpowMap (Tlift j) n p =
        (zpowMap (sys.T j) n p.1, fun h => p.2 (h + n • Pi.single qj 1)) := by
      have hTjeq : Tlift j = haarLiftShiftMap sys.T i d qj := by
        simp [Tlift, haarLiftMPS, hij.symm, qj]
      rw [hTjeq, ← hn_eq, zpowMap_haarLiftShiftMap_nat, succAbove_succAboveInv]
    have hTj0 : (zpowMap (Tlift j) n p).2 0 = W := by
      rw [hTj]; simp [W]
    -- Compute (Tlift i ^ n p).2 0 = U * W
    have hTi0 : (zpowMap (Tlift i) n p).2 0 = U * W := by
      have hTieq : Tlift i =
          (haarLiftShiftMap sys.T i d qj).trans (haarLiftCocycleMap sys.T i j A hA) := by
        simp [Tlift, haarLiftMPS, qj]
      have hcomm : Commute (haarLiftCocycleMap sys.T i j A hA).toEquiv
          (haarLiftShiftMap sys.T i d qj).toEquiv :=
        haarLiftCocycleMap_comm_shift sys i j A hA qj
      have hpow : zpowMap (Tlift i) n p =
          zpowMap (haarLiftCocycleMap sys.T i j A hA) n
            (zpowMap (haarLiftShiftMap sys.T i d qj) n p) := by
        rw [hTieq]
        have h1 : ((haarLiftShiftMap sys.T i d qj).trans
            (haarLiftCocycleMap sys.T i j A hA)).toEquiv =
            (haarLiftCocycleMap sys.T i j A hA).toEquiv *
              (haarLiftShiftMap sys.T i d qj).toEquiv :=
          Equiv.Perm.ext fun _ => rfl
        change (((haarLiftShiftMap sys.T i d qj).trans
            (haarLiftCocycleMap sys.T i j A hA)).toEquiv ^ n) p = _
        rw [h1, hcomm.mul_zpow]
        rfl
      rw [hpow, ← hn_eq, (zpowMap_haarLiftCocycleMap_nat sys.T i j A hA nNat _).2]
      rw [zpowMap_haarLiftShiftMap_nat, succAbove_succAboveInv]
      simp [U, W, R, hn_eq]
    -- Factor each product over m : Fin (k + 1)
    have hprod_c : ∀ c : Fin d,
        ∏ m : Fin (k + 1), haarLiftFun i j f a b c m (zpowMap (Tlift m) n p) =
          ((U * W).1 a c * starRingEnd ℂ (W.1 b c)) *
            ∏ m : Fin (k + 1), f m (zpowMap (sys.T m) n p.1) := by
      intro c
      have hsplit : ∀ m : Fin (k + 1),
          haarLiftFun i j f a b c m (zpowMap (Tlift m) n p) =
            (if m = i then (U * W).1 a c else if m = j then starRingEnd ℂ (W.1 b c) else 1) *
              f m (zpowMap (sys.T m) n p.1) := by
        intro m
        have hfst_m : (zpowMap (Tlift m) n p).1 = zpowMap (sys.T m) n p.1 :=
          zpowMap_fst_of_fst (haarLiftMPS_fst sys i j hij A hA m)
            (haarLiftMPS_symm_fst sys i j hij A hA m) n p
        unfold haarLiftFun
        split_ifs with hmi hmj
        · subst hmi
          rw [hfst_m, hTi0, mul_comm]
        · subst hmj
          rw [hfst_m, hTj0, mul_comm]
        · rw [hfst_m, one_mul]
      simp_rw [hsplit]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hjmem]
      simp only [hij.symm, ↓reduceIte]
      have hrest : ∏ m ∈ (Finset.univ.erase i).erase j,
          (if m = i then (U * W).1 a c else if m = j then starRingEnd ℂ (W.1 b c) else 1) = 1 := by
        refine Finset.prod_eq_one (fun m hm => ?_)
        rw [Finset.mem_erase, Finset.mem_erase] at hm
        simp [hm.1, hm.2.1]
      rw [hrest, mul_one]
    rw [Finset.sum_congr rfl (fun c _ => hprod_c c)]
    rw [← Finset.sum_mul]
    congr 1
    -- Unitary identity: U.1 a b = ∑ c, (U * W).1 a c * conj(W.1 b c)
    have hUW : (U * W).1 * star W.1 = U.1 := by
      change U.1 * W.1 * star W.1 = U.1
      rw [mul_assoc, Matrix.mem_unitaryGroup_iff.mp W.2, mul_one]
    have hab : U.1 a b = ((U * W).1 * star W.1) a b :=
      congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M a b) hUW.symm
    change U.1 a b = ∑ c : Fin d, (U * W).1 a c * starRingEnd ℂ (W.1 b c)
    rw [hab, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Matrix.star_apply]
    rfl
  · simp only [hn, ↓reduceIte, Finset.sum_const_zero]

/-- Box-seminorm integrals of `F̃_{l, c}` on `(X̃, μ̃)` agree identically with those of `f_l` on `(X, μ)`. -/
lemma haarLift_box_integral_eq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d r : ℕ} (sys : CommutingMPS X μ (k + 1)) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (a b c : Fin d) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    (idx : Fin r → Fin (k + 1)) (v : Fin r → ℤ) :
    ∫ p, iterMapMulDiff
      (fun t => slotDirections (haarLiftMPS sys i j hij A hA).T l (idx t))
      v (haarLiftFun i j f a b c l) p ∂(haarLiftMeasure μ k d) =
    ∫ x, iterMapMulDiff (fun t => slotDirections sys.T l (idx t)) v (f l) x ∂μ := by
  let Tlift := (haarLiftMPS sys i j hij A hA).T
  have hslot_fst : ∀ (q : Fin (k + 1)) (p : X × HaarFiber k d),
      (slotDirections Tlift l q p).1 = slotDirections sys.T l q p.1 := by
    intro q p
    refine Fin.cases ?_ ?_ q
    · exact haarLiftMPS_fst sys i j hij A hA l p
    · intro m
      simp only [slotDirections, Fin.cons_succ, MeasurableEquiv.trans_apply]
      rw [haarLiftMPS_fst, haarLiftMPS_symm_fst]
  have hslot_symm_fst : ∀ (q : Fin (k + 1)) (p : X × HaarFiber k d),
      ((slotDirections Tlift l q).symm p).1 = (slotDirections sys.T l q).symm p.1 := by
    intro q p
    refine Fin.cases ?_ ?_ q
    · exact haarLiftMPS_symm_fst sys i j hij A hA l p
    · intro m
      change (Tlift (l.succAbove m) ((Tlift l).symm p)).1 =
        (sys.T (l.succAbove m)) ((sys.T l).symm p.1)
      rw [haarLiftMPS_fst, haarLiftMPS_symm_fst]
  have hpt : ∀ p : X × HaarFiber k d,
      iterMapMulDiff (fun t => slotDirections Tlift l (idx t)) v (haarLiftFun i j f a b c l) p =
      iterMapMulDiff (fun t => slotDirections sys.T l (idx t)) v (f l) p.1 := by
    intro p
    unfold iterMapMulDiff
    refine Finset.prod_congr rfl (fun ε _ => ?_)
    have hFl : ∀ q : X × HaarFiber k d, haarLiftFun i j f a b c l q = f l q.1 := fun q => by
      simp [haarLiftFun, hil.symm, hjl.symm]
    rw [hFl, composeShifts_fst_of_fst (fun t => hslot_fst (idx t)) (fun t => hslot_symm_fst (idx t))]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hint : Integrable
      (fun p : X × HaarFiber k d =>
        iterMapMulDiff (fun t => slotDirections sys.T l (idx t)) v (f l) p.1)
      (haarLiftMeasure μ k d) :=
    Integrable.of_bound
      ((measurable_iterMapMulDiff _ v (hf_meas l)).comp measurable_fst).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => norm_iterMapMulDiff_le _ v (hf_bdd l) p.1)
  unfold haarLiftMeasure at hint ⊢
  rw [integral_prod _ hint]
  dsimp only
  simp only [integral_const, probReal_univ, one_smul]

/-- **Free Haar lift existence theorem (Theorem 1(b), eq. (18))**:
Constructs the lifted commuting system `(X × HaarFiber k d, haarLiftMeasure μ k d, T̃)` and
1-bounded measurable functions `F̃ c` satisfying the pointwise factorization (18) and preserving
all slot-`l` box-seminorm integrals. -/
theorem theorem1b_haar_lift_exists
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (a b : Fin d) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1) :
    ∃ (sysLift : CommutingMPS (X × HaarFiber k d) (haarLiftMeasure μ k d) (k + 1))
      (F : Fin d → Fin (k + 1) → X × HaarFiber k d → ℂ),
      (∀ c m, Measurable (F c m)) ∧
      (∀ c m p, ‖F c m p‖ ≤ 1) ∧
      (∀ p n, twistedProdSeq sys.T i j A a b f p.1 n =
        ∑ c : Fin d, prodSeq sysLift.T (F c) p n) ∧
      (∀ (c : Fin d) {r : ℕ} (idx : Fin r → Fin (k + 1)) (v : Fin r → ℤ),
        ∫ p, iterMapMulDiff (fun t => slotDirections sysLift.T l (idx t)) v (F c l) p
            ∂(haarLiftMeasure μ k d) =
          ∫ x, iterMapMulDiff (fun t => slotDirections sys.T l (idx t)) v (f l) x ∂μ) :=
  ⟨haarLiftMPS sys i j hij A hA, haarLiftFun i j f a b,
    fun c m => measurable_haarLiftFun i j hf_meas a b c m,
    fun c m p => norm_haarLiftFun_le i j hf_bdd a b c m p,
    fun p n => haarLift_pointwise_split sys i j hij A hA a b f p n,
    fun c _ idx v => haarLift_box_integral_eq sys l i j hij hil hjl A hA a b c f hf_meas hf_bdd idx v⟩

/-- **Theorem 1(b), equation (6) (`eq:boxL2cocycle`)**:
Unconditional one-ratio unitary cocycle $L^2$ box-seminorm bound. -/
theorem theorem1b_cocycle_l2
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (a b : Fin d) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    (∫ x, ‖multAvg w (twistedProdSeq sys.T i j A a b f x) N‖ ^ 2 ∂μ) ^ (2 ^ k) ≤
      ((d : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
        ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖ := by
  let sysLift := haarLiftMPS sys i j hij A hA
  let F := haarLiftFun i j f a b
  have hF_meas : ∀ c m, Measurable (F c m) := fun c m => measurable_haarLiftFun i j hf_meas a b c m
  have hF_bdd : ∀ c m p, ‖F c m p‖ ≤ 1 := fun c m p => norm_haarLiftFun_le i j hf_bdd a b c m p
  have hsplit_avg : ∀ p : X × HaarFiber k d,
      multAvg w (twistedProdSeq sys.T i j A a b f p.1) N =
        ∑ c : Fin d, multAvg w (prodSeq sysLift.T (F c) p) N := by
    intro p
    unfold multAvg
    split_ifs with hN0
    · simp
    · simp_rw [haarLift_pointwise_split sys i j hij A hA a b f p, Finset.mul_sum]
      rw [Finset.sum_comm]
  have havg_meas : ∀ c : Fin d, Measurable (fun p => multAvg w (prodSeq sysLift.T (F c) p) N) := by
    intro c
    simp_rw [multAvg_eq_multAvgZ]
    exact measurable_multAvgZ_prodSeq sysLift.T (hF_meas c) _ N
  have havg_bdd : ∀ c : Fin d, ∀ p, ‖multAvg w (prodSeq sysLift.T (F c) p) N‖ ≤ 1 := by
    intro c p
    rw [multAvg_eq_multAvgZ]
    exact norm_multAvgZ_prodSeq_le sysLift.T (hF_bdd c)
      (fun n => by split_ifs; exact hw _; simp) N p
  have havg_sq_int : ∀ c : Fin d,
      Integrable (fun p => ‖multAvg w (prodSeq sysLift.T (F c) p) N‖ ^ 2)
        (haarLiftMeasure μ k d) := fun c =>
    Integrable.of_bound ((havg_meas c).norm.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have := havg_bdd c p
        nlinarith [norm_nonneg (multAvg w (prodSeq sysLift.T (F c) p) N)])
  -- Lift the L^2 integral from μ to μ̃ = μ × ν
  have hlift_eq :
      ∫ x, ‖multAvg w (twistedProdSeq sys.T i j A a b f x) N‖ ^ 2 ∂μ =
        ∫ p, ‖multAvg w (twistedProdSeq sys.T i j A a b f p.1) N‖ ^ 2 ∂(haarLiftMeasure μ k d) := by
    have htw_int : Integrable
        (fun p : X × HaarFiber k d => ‖multAvg w (twistedProdSeq sys.T i j A a b f p.1) N‖ ^ 2)
        (haarLiftMeasure μ k d) := by
      simp_rw [hsplit_avg]
      refine Integrable.of_bound
        (((Finset.measurable_sum _ fun c _ => havg_meas c).norm.pow_const 2).aestronglyMeasurable)
        ((d : ℝ) ^ 2) (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsum_le : ‖∑ c : Fin d, multAvg w (prodSeq sysLift.T (F c) p) N‖ ≤ (d : ℝ) :=
        le_trans (norm_sum_le _ _)
          (le_trans (Finset.sum_le_sum fun c _ => havg_bdd c p) (by simp))
      exact pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    unfold haarLiftMeasure at htw_int ⊢
    rw [integral_prod _ htw_int]
    simp only [integral_const, probReal_univ, one_smul]
  set I_A : ℝ := ∫ x, ‖multAvg w (twistedProdSeq sys.T i j A a b f x) N‖ ^ 2 ∂μ
  set J_c : Fin d → ℝ := fun c =>
    ∫ p, ‖multAvg w (prodSeq sysLift.T (F c) p) N‖ ^ 2 ∂(haarLiftMeasure μ k d)
  have hIA_nn : 0 ≤ I_A := integral_nonneg fun x => sq_nonneg _
  have hJc_nn : ∀ c, 0 ≤ J_c c := fun c => integral_nonneg fun p => sq_nonneg _
  -- Pointwise Cauchy-Schwarz: ‖∑_c z_c‖^2 ≤ d * ∑_c ‖z_c‖^2
  have hstep1 : I_A ≤ (d : ℝ) * ∑ c : Fin d, J_c c := by
    rw [hlift_eq]
    simp_rw [hsplit_avg]
    rw [← integral_finsetSum _ (fun c _ => havg_sq_int c), ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => sq_nonneg _)
      ((integrable_finsetSum _ fun c _ => havg_sq_int c).const_mul (d : ℝ))
      (Filter.Eventually.of_forall fun p => ?_)
    have h1 := norm_sum_le (Finset.univ : Finset (Fin d))
      (fun c => multAvg w (prodSeq sysLift.T (F c) p) N)
    have h2 := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin d))
      (fun c => ‖multAvg w (prodSeq sysLift.T (F c) p) N‖)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
  -- Raise to power 2^k and apply Jensen + Theorem 1(a) on each summand
  set RHS : ℝ := (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
    ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
      ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖
  have hJc_bound : ∀ c : Fin d, (J_c c) ^ (2 ^ k) ≤ RHS := by
    intro c
    have h1a := theorem1a_l2 sysLift l (F c) (hF_meas c) (hF_bdd c) hN w hw
    refine le_trans h1a (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    congr 1
    exact haarLift_box_integral_eq sys l i j hij hil hjl A hA a b c f hf_meas hf_bdd id
      (fun r => (u r).1)
  have hp1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  calc I_A ^ (2 ^ k)
      ≤ ((d : ℝ) * ∑ c : Fin d, J_c c) ^ (2 ^ k) :=
        pow_le_pow_left₀ hIA_nn hstep1 _
    _ = (d : ℝ) ^ (2 ^ k) * (∑ c : Fin d, J_c c) ^ (2 ^ k) := mul_pow _ _ _
    _ ≤ (d : ℝ) ^ (2 ^ k) * ((d : ℝ) ^ (2 ^ k - 1) * ∑ c : Fin d, (J_c c) ^ (2 ^ k)) := by
        gcongr
        have hps := pow_sum_le_card_mul_sum_pow (Finset.univ : Finset (Fin d)) J_c
          (fun c _ => hJc_nn c) hp1
        simpa [Finset.card_univ, Fintype.card_fin] using hps
    _ ≤ (d : ℝ) ^ (2 ^ k) * ((d : ℝ) ^ (2 ^ k - 1) * ∑ _c : Fin d, RHS) := by
        gcongr with c _
        exact hJc_bound c
    _ = ((d : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
          ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, RHS]
        have hdpow : (d : ℝ) ^ (2 ^ k) * ((d : ℝ) ^ (2 ^ k - 1) * (d : ℝ)) =
            (d : ℝ) ^ (2 ^ (k + 1)) := by
          rw [← pow_succ, Nat.sub_add_cancel hp1, ← pow_add, ← two_mul,
            mul_comm 2, ← pow_succ]
        calc (d : ℝ) ^ (2 ^ k) * ((d : ℝ) ^ (2 ^ k - 1) * ((d : ℝ) *
              (Bconst (k + 1) / (N : ℝ) ^ (k + 1) *
                ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖)))
            = ((d : ℝ) ^ (2 ^ k) * ((d : ℝ) ^ (2 ^ k - 1) * (d : ℝ))) *
              (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
              ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖ := by
              ring
          _ = ((d : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
              ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖ := by
              rw [hdpow]; ring

/-- Helper: finite-sum triangle inequality for `gowersNorm` on `IsSupportedOnIcc N`. -/
lemma gowersNorm_finset_sum_le
    {ι : Type*} {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N)
    (h_tri : ∀ a b : ℤ → ℂ, IsSupportedOnIcc N a → IsSupportedOnIcc N b →
      gowersNorm r N (fun n => a n + b n) ≤ gowersNorm r N a + gowersNorm r N b)
    (S : Finset ι) (g : ι → ℤ → ℂ) (hg : ∀ c ∈ S, IsSupportedOnIcc N (g c)) :
    gowersNorm r N (fun n => ∑ c ∈ S, g c n) ≤ ∑ c ∈ S, gowersNorm r N (g c) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have h0 : gowersNorm r N (fun _ => 0) = 0 := by
      have hN0 : N ≠ 0 := by omega
      have hr0 : r ≠ 0 := by omega
      have hr1 : r ≠ 1 := by omega
      have hpow0 : gowersPow r N (fun _ => 0) = 0 := by
        simp only [gowersPow, hN0, hr0, hr1, or_self, ↓reduceIte, gowersInner]
        have hzero : ∏ ε : Fin r → Bool, parityConj (cubeWeight ε) (0 : ℂ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) (parityConj_zero_val _)
        simp only [hzero, Finset.sum_const_zero, mul_zero]
      simp only [gowersNorm, hN0, hr0, hr1, or_self, ↓reduceIte, hpow0, Complex.zero_re]
      exact Real.zero_rpow (by positivity)
    simpa using le_of_eq h0
  | @insert a S ha ih =>
    have hsupp_a : IsSupportedOnIcc N (g a) := hg a (Finset.mem_insert_self a S)
    have hsupp_S : IsSupportedOnIcc N (fun n => ∑ c ∈ S, g c n) := by
      intro n hn
      exact Finset.sum_eq_zero (fun c hc => hg c (Finset.mem_insert_of_mem hc) n hn)
    have hfun : (fun n => ∑ c ∈ insert a S, g c n) = fun n => g a n + ∑ c ∈ S, g c n := by
      ext n; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    refine le_trans (h_tri _ _ hsupp_a hsupp_S) ?_
    gcongr
    exact ih (fun c hc => hg c (Finset.mem_insert_of_mem hc))

/-- **Theorem 1(b), equation (7) (`eq:boxUkcocycle`)**:
One-ratio unitary cocycle Gowers $U^{s+1}$ box-seminorm bound, parameterized by Gowers
nonnegativity and triangle inequality on `IsSupportedOnIcc N` (supplied by Lemma 7(a)). -/
theorem theorem1b_cocycle_gowers_of_triangle
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (a b : Fin d) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s)
    (h_nonneg : ∀ g : ℤ → ℂ, IsSupportedOnIcc N g → 0 ≤ (gowersPow (s + 1) N g).re)
    (h_tri : ∀ g₁ g₂ : ℤ → ℂ, IsSupportedOnIcc N g₁ → IsSupportedOnIcc N g₂ →
      gowersNorm (s + 1) N (fun n => g₁ n + g₂ n) ≤
        gowersNorm (s + 1) N g₁ + gowersNorm (s + 1) N g₂) :
    (∫ x, (gowersPow (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f x))).re ∂μ) ^ (2 ^ k) ≤
      ((d : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
        ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ‖∫ x, iterMapMulDiff
              (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                (fun m : Fin k => slotDirections sys.T l m.succ))
              (Fin.append (fun j => (h j).1) (fun m => (u m).1))
              (f l) x ∂μ‖ := by
  have hN0 : N ≠ 0 := by omega
  have hs0 : s + 1 ≠ 0 := by omega
  have hs1 : s + 1 ≠ 1 := by omega
  let sysLift := haarLiftMPS sys i j hij A hA
  let F := haarLiftFun i j f a b
  have hF_meas : ∀ c m, Measurable (F c m) := fun c m => measurable_haarLiftFun i j hf_meas a b c m
  have hF_bdd : ∀ c m p, ‖F c m p‖ ≤ 1 := fun c m p => norm_haarLiftFun_le i j hf_bdd a b c m p
  have hsupp_trunc : ∀ g : ℤ → ℂ, IsSupportedOnIcc N (truncSeq N g) :=
    fun g n hn => by simp [truncSeq, hn]
  have hsplit_trunc : ∀ p : X × HaarFiber k d,
      truncSeq N (twistedProdSeq sys.T i j A a b f p.1) =
        fun n => ∑ c : Fin d, truncSeq N (prodSeq sysLift.T (F c) p) n := by
    intro p; ext n
    unfold truncSeq
    split_ifs with hn
    · exact haarLift_pointwise_split sys i j hij A hA a b f p n
    · simp
  have hpow_of_norm : ∀ g : ℤ → ℂ, IsSupportedOnIcc N g →
      (gowersPow (s + 1) N g).re = (gowersNorm (s + 1) N g) ^ (2 ^ (s + 1)) := by
    intro g hg
    have hnn := h_nonneg g hg
    simp only [gowersNorm, hN0, hs0, hs1, or_self, ↓reduceIte]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    have hpos : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div_mul_cancel hpos, Real.rpow_one]
  have hnorm_nn : ∀ g : ℤ → ℂ, IsSupportedOnIcc N g → 0 ≤ gowersNorm (s + 1) N g := by
    intro g hg
    simp only [gowersNorm, hN0, hs0, hs1, or_self, ↓reduceIte]
    exact Real.rpow_nonneg (h_nonneg g hg) _
  -- Pointwise inequality: (gowersPow (g_A)).re ≤ d^(2^(s+1)-1) * ∑_c (gowersPow (g_c)).re
  have hpt_ineq : ∀ p : X × HaarFiber k d,
      (gowersPow (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f p.1))).re ≤
        (d : ℝ) ^ (2 ^ (s + 1) - 1) *
          ∑ c : Fin d, (gowersPow (s + 1) N (truncSeq N (prodSeq sysLift.T (F c) p))).re := by
    intro p
    rw [hpow_of_norm _ (hsupp_trunc _)]
    have htri_sum :
        gowersNorm (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f p.1)) ≤
          ∑ c : Fin d, gowersNorm (s + 1) N (truncSeq N (prodSeq sysLift.T (F c) p)) := by
      rw [hsplit_trunc p]
      exact gowersNorm_finset_sum_le (by omega) hN h_tri Finset.univ _
        (fun c _ => hsupp_trunc _)
    have hpow_le := pow_le_pow_left₀ (hnorm_nn _ (hsupp_trunc _)) htri_sum (2 ^ (s + 1))
    have hps := pow_sum_le_card_mul_sum_pow (Finset.univ : Finset (Fin d))
      (fun c => gowersNorm (s + 1) N (truncSeq N (prodSeq sysLift.T (F c) p)))
      (fun c _ => hnorm_nn _ (hsupp_trunc _))
      (Nat.one_le_pow (s + 1) 2 (by omega))
    simp only [Finset.card_univ, Fintype.card_fin] at hps
    refine le_trans hpow_le (le_trans hps (le_of_eq ?_))
    congr 1
    refine Finset.sum_congr rfl (fun c _ => (hpow_of_norm _ (hsupp_trunc _)).symm)
  -- Integrability on the lifted space
  have hJc_int : ∀ c : Fin d,
      Integrable (fun p => (gowersPow (s + 1) N (truncSeq N (prodSeq sysLift.T (F c) p))).re)
        (haarLiftMeasure μ k d) := fun c =>
    (integrable_gowersPow_truncSeq_prodSeq sysLift.T (hF_meas c) (hF_bdd c) hN hs).re
  have hJA_int :
      Integrable (fun p : X × HaarFiber k d =>
          (gowersPow (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f p.1))).re)
        (haarLiftMeasure μ k d) := by
    have hmeas_tw : Measurable (fun p : X × HaarFiber k d =>
        gowersPow (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f p.1))) := by
      simp_rw [hsplit_trunc]
      simp only [gowersPow, hN0, hs0, hs1, or_self, ↓reduceIte, gowersInner]
      refine measurable_const.mul (Finset.measurable_sum _ fun n _ =>
        Finset.measurable_sum _ fun h _ => Finset.measurable_prod _ fun ε _ =>
          (measurable_parityConj _).comp (Finset.measurable_sum _ fun c _ => ?_))
      unfold truncSeq
      split_ifs
      · exact measurable_prodSeq_at sysLift.T (hF_meas c) _
      · exact measurable_const
    refine Integrable.mono'
      ((integrable_finsetSum Finset.univ fun c _ => hJc_int c).const_mul ((d : ℝ) ^ (2 ^ (s + 1) - 1)))
      (Complex.continuous_re.measurable.comp hmeas_tw).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h_nonneg _ (hsupp_trunc _))]
    exact hpt_ineq p
  have hlift_eq :
      ∫ x, (gowersPow (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f x))).re ∂μ =
        ∫ p, (gowersPow (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f p.1))).re
          ∂(haarLiftMeasure μ k d) := by
    unfold haarLiftMeasure at hJA_int ⊢
    rw [integral_prod _ hJA_int]
    simp only [integral_const, probReal_univ, one_smul]
  set J_A : ℝ := ∫ x, (gowersPow (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f x))).re ∂μ
  set J_c : Fin d → ℝ := fun c =>
    ∫ p, (gowersPow (s + 1) N (truncSeq N (prodSeq sysLift.T (F c) p))).re
      ∂(haarLiftMeasure μ k d)
  have hJA_nn : 0 ≤ J_A := integral_nonneg fun x => h_nonneg _ (hsupp_trunc _)
  have hJc_nn : ∀ c, 0 ≤ J_c c := fun c => integral_nonneg fun p => h_nonneg _ (hsupp_trunc _)
  have hstep1 : J_A ≤ (d : ℝ) ^ (2 ^ (s + 1) - 1) * ∑ c : Fin d, J_c c := by
    rw [show J_A = ∫ p, (gowersPow (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f p.1))).re
        ∂(haarLiftMeasure μ k d) from hlift_eq]
    rw [← integral_finsetSum _ (fun c _ => hJc_int c), ← integral_const_mul]
    exact integral_mono hJA_int
      ((integrable_finsetSum _ fun c _ => hJc_int c).const_mul _) hpt_ineq
  -- Apply Theorem 1(a) eq. (5) to each lifted summand
  set RHS : ℝ := (Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
    ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
      ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ‖∫ x, iterMapMulDiff
          (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
            (fun m : Fin k => slotDirections sys.T l m.succ))
          (Fin.append (fun j => (h j).1) (fun m => (u m).1))
          (f l) x ∂μ‖
  have hJc_bound : ∀ c : Fin d, (J_c c) ^ (2 ^ k) ≤ RHS := by
    intro c
    have h1a := theorem1a_gowers sysLift l (F c) (hF_meas c) (hF_bdd c) hN hs
    refine le_trans h1a (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun u _ => ?_))
    congr 1
    let idx : Fin ((s + 1) + k) → Fin (k + 1) :=
      Fin.append (fun _ : Fin (s + 1) => (0 : Fin (k + 1))) (fun m : Fin k => m.succ)
    have hS1 : Fin.append (fun _ : Fin (s + 1) => slotDirections sysLift.T l 0)
        (fun m : Fin k => slotDirections sysLift.T l m.succ) =
        fun t => slotDirections sysLift.T l (idx t) := by
      funext t
      refine Fin.addCases ?_ ?_ t <;> simp [idx, Fin.append_left, Fin.append_right]
    have hS2 : Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
        (fun m : Fin k => slotDirections sys.T l m.succ) =
        fun t => slotDirections sys.T l (idx t) := by
      funext t
      refine Fin.addCases ?_ ?_ t <;> simp [idx, Fin.append_left, Fin.append_right]
    rw [hS1, hS2]
    exact haarLift_box_integral_eq sys l i j hij hil hjl A hA a b c f hf_meas hf_bdd idx
      (Fin.append (fun j => (h j).1) (fun m => (u m).1))
  have hp1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hp2 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow (s + 1) 2 (by omega)
  calc J_A ^ (2 ^ k)
      ≤ ((d : ℝ) ^ (2 ^ (s + 1) - 1) * ∑ c : Fin d, J_c c) ^ (2 ^ k) :=
        pow_le_pow_left₀ hJA_nn hstep1 _
    _ = ((d : ℝ) ^ (2 ^ (s + 1) - 1)) ^ (2 ^ k) * (∑ c : Fin d, J_c c) ^ (2 ^ k) :=
        mul_pow _ _ _
    _ ≤ ((d : ℝ) ^ (2 ^ (s + 1) - 1)) ^ (2 ^ k) *
          ((d : ℝ) ^ (2 ^ k - 1) * ∑ c : Fin d, (J_c c) ^ (2 ^ k)) := by
        gcongr
        have hps := pow_sum_le_card_mul_sum_pow (Finset.univ : Finset (Fin d)) J_c
          (fun c _ => hJc_nn c) hp1
        simpa [Finset.card_univ, Fintype.card_fin] using hps
    _ ≤ ((d : ℝ) ^ (2 ^ (s + 1) - 1)) ^ (2 ^ k) *
          ((d : ℝ) ^ (2 ^ k - 1) * ∑ _c : Fin d, RHS) := by
        gcongr with c _
        exact hJc_bound c
    _ = ((d : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
          ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ‖∫ x, iterMapMulDiff
                (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                  (fun m : Fin k => slotDirections sys.T l m.succ))
                (Fin.append (fun j => (h j).1) (fun m => (u m).1))
                (f l) x ∂μ‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, RHS]
        have hdpow : ((d : ℝ) ^ (2 ^ (s + 1) - 1)) ^ (2 ^ k) * ((d : ℝ) ^ (2 ^ k - 1) * (d : ℝ)) =
            (d : ℝ) ^ (2 ^ (s + (k + 1))) := by
          rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hp1, ← pow_add]
          congr 1
          have hexp : (2 ^ (s + 1) - 1) * 2 ^ k + 2 ^ k = 2 ^ (s + 1) * 2 ^ k := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hp2]
          rw [hexp, ← pow_add]
          congr 1
          omega
        calc ((d : ℝ) ^ (2 ^ (s + 1) - 1)) ^ (2 ^ k) * ((d : ℝ) ^ (2 ^ k - 1) * ((d : ℝ) *
              (Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1)) *
                ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                    ‖∫ x, iterMapMulDiff
                      (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                        (fun m : Fin k => slotDirections sys.T l m.succ))
                      (Fin.append (fun j => (h j).1) (fun m => (u m).1))
                      (f l) x ∂μ‖)))
            = (((d : ℝ) ^ (2 ^ (s + 1) - 1)) ^ (2 ^ k) * ((d : ℝ) ^ (2 ^ k - 1) * (d : ℝ))) *
              (Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
              ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ‖∫ x, iterMapMulDiff
                    (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                      (fun m : Fin k => slotDirections sys.T l m.succ))
                    (Fin.append (fun j => (h j).1) (fun m => (u m).1))
                    (f l) x ∂μ‖ := by ring
          _ = ((d : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
              ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ‖∫ x, iterMapMulDiff
                    (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                      (fun m : Fin k => slotDirections sys.T l m.succ))
                    (Fin.append (fun j => (h j).1) (fun m => (u m).1))
                    (f l) x ∂μ‖ := by rw [hdpow]; ring

end BoxGowers
