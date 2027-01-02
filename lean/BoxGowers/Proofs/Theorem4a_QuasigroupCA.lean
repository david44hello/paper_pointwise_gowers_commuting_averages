/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.GroupTheory.OrderOfElement

/-!
# BoxGowers.Proofs.Theorem4a_QuasigroupCA

Complete, self-contained formalization of the three structural components of Theorem 4(a)
in the paper:

1. **Explicit non-associative order-5 loop (`order5LoopOp`)**:
   - `order5Loop_isQuasigroup`
   - `order5Loop_twoSidedIdentity`
   - `order5Loop_nonassoc`
   - `order5Loop_not_isotopic_any_group` (via the `2 × 2` Latin subsquare `{0, 1} × {0, 1}`)
2. **Bipermutive quasigroup cellular automaton `Φ = bipermutiveCA op`** on `(ℤ → A, m_A^{⊗ ℤ})`:
   - `bipermutiveCA_comm_shift` and `leftShift_measurePreserving`
   - `bipermutiveCA_measurePreserving`
   - `bipermutiveCA_exact`
   - Explicit invariant probability measure `natExtMeasure` and canonical `ℤ^2`-action
     `natExtAction` on `NaturalExtSpace (bipermutiveCA op)` with `bipermutiveCA_zero_Z2_entropy`
3. **General Natural Extension Filtration Builder** for Theorem 4(a):
   - Explicit `ℤ^k`-covariant `φ`-filtration `natExtFiltration` for `φ(n) = -∑ n_m a_m`
   - `negWeightedHom_isLTransverse`
   - `natExtFiltration_join` (`F_∞ = π⁻¹(B̃)`)
   - `natExtFiltration_tail_ae_eq` (`F_{-∞} = π⁻¹(π₀⁻¹(T(Φ)))` modulo null sets)
   - `natExtFiltration_condExp_tail_eq_zero` and `natExtFiltration_tail_trivial_of_exact`
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Filter

set_option warn.classDefReducibility false

namespace BoxGowers

/-- Canonical subspace measurable structure on `NaturalExtSpace Φ`. -/
instance instMeasurableSpaceNaturalExtSpace {X₀ : Type*} [MeasurableSpace X₀] (Φ : X₀ → X₀) :
    MeasurableSpace (NaturalExtSpace Φ) :=
  Subtype.instMeasurableSpace

lemma measurable_natExtVal {X₀ : Type*} [MeasurableSpace X₀] {Φ : X₀ → X₀} :
    Measurable (Subtype.val : NaturalExtSpace Φ → ℤ → X₀) :=
  measurable_subtypeVal

lemma measurable_natExtMk {Y X₀ : Type*} [MeasurableSpace Y] [MeasurableSpace X₀]
    {Φ : X₀ → X₀} {f : Y → ℤ → X₀} (h : ∀ y n, Φ (f y n) = f y (n + 1)) (hf : Measurable f) :
    Measurable (fun y => (⟨f y, h y⟩ : NaturalExtSpace Φ)) :=
  hf.subtype_mk

private lemma comap_measurableEquiv {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (e : α ≃ᵐ β) : MeasurableSpace.comap e mβ = mα := by
  apply le_antisymm e.measurable.comap_le
  have h1 : mα = MeasurableSpace.comap (e.symm ∘ e) mα := by
    have : (e.symm ∘ e) = id := funext e.symm_apply_apply
    rw [this, MeasurableSpace.comap_id]
  conv_lhs => rw [h1]
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono e.symm.measurable.comap_le

private lemma measurePreserving_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    MeasurePreserving (Prod.fst : α × β → α) (μ.prod ν) μ :=
  ⟨measurable_fst, by simp⟩

/-! ### Part 1: Explicit non-associative order-5 loop and non-isotopy to any group -/

/-- `order5LoopOp` is a finite quasigroup on `Fin 5`. -/
theorem order5Loop_isQuasigroup : IsQuasigroup order5LoopOp := by
  constructor <;> intro a
  · refine ⟨?_, ?_⟩
    · intro x y h
      fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [order5LoopOp] at h ⊢
    · intro b
      fin_cases a <;> fin_cases b <;> decide
  · refine ⟨?_, ?_⟩
    · intro x y h
      fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [order5LoopOp] at h ⊢
    · intro b
      fin_cases a <;> fin_cases b <;> decide

/-- `0` is a two-sided identity for `order5LoopOp`. -/
theorem order5Loop_twoSidedIdentity :
    (∀ x : Fin 5, order5LoopOp 0 x = x) ∧ (∀ x : Fin 5, order5LoopOp x 0 = x) := by
  constructor <;> intro x <;> fin_cases x <;> rfl

/-- `order5LoopOp` is non-associative: `(1 * 2) * 3 = 2 ≠ 1 = 1 * (2 * 3)`. -/
theorem order5Loop_nonassoc :
    order5LoopOp (order5LoopOp 1 2) 3 ≠ order5LoopOp 1 (order5LoopOp 2 3) := by
  decide

/-- `order5LoopOp` is not isotopic to any group `(G, *)`.

Proof via the `2 × 2` Latin subsquare `{0, 1} × {0, 1}`:
if `γ (x *₅ y) = α x * β y`, then letting `g := (α 1)⁻¹ * α 0`, we have
`g = β 1 * (β 0)⁻¹ = β 0 * (β 1)⁻¹`, hence `g ^ 2 = 1`.
Since `α : Fin 5 ≃ G`, `|G| = 5`, so `g ^ 5 = 1` by Lagrange's theorem, forcing `g = 1`
and `α 0 = α 1`, contradicting injectivity of `α`. -/
theorem order5Loop_not_isotopic_any_group {G : Type*} [Group G] :
    ¬ IsIsotopic order5LoopOp (fun x y : G => x * y) := by
  rintro ⟨α, β, γ, h⟩
  let _ : Fintype G := Fintype.ofEquiv (Fin 5) α
  have hcard : Fintype.card G = 5 := by
    rw [← Fintype.card_congr α]
    simp
  have h00 : γ 0 = α 0 * β 0 := by simpa [order5LoopOp] using h 0 0
  have h11 : γ 0 = α 1 * β 1 := by simpa [order5LoopOp] using h 1 1
  have h01 : γ 1 = α 0 * β 1 := by simpa [order5LoopOp] using h 0 1
  have h10 : γ 1 = α 1 * β 0 := by simpa [order5LoopOp] using h 1 0
  have hac : α 0 * β 0 = α 1 * β 1 := h00.symm.trans h11
  have had : α 0 * β 1 = α 1 * β 0 := h01.symm.trans h10
  have hg1 : (α 1)⁻¹ * α 0 = β 1 * (β 0)⁻¹ := by
    calc (α 1)⁻¹ * α 0 = (α 1)⁻¹ * (α 0 * β 0) * (β 0)⁻¹ := by group
      _ = (α 1)⁻¹ * (α 1 * β 1) * (β 0)⁻¹ := by rw [hac]
      _ = β 1 * (β 0)⁻¹ := by group
  have hg2 : (α 1)⁻¹ * α 0 = β 0 * (β 1)⁻¹ := by
    calc (α 1)⁻¹ * α 0 = (α 1)⁻¹ * (α 0 * β 1) * (β 1)⁻¹ := by group
      _ = (α 1)⁻¹ * (α 1 * β 0) * (β 1)⁻¹ := by rw [had]
      _ = β 0 * (β 1)⁻¹ := by group
  have hg_sq : ((α 1)⁻¹ * α 0) ^ 2 = 1 := by
    calc ((α 1)⁻¹ * α 0) ^ 2
        = ((α 1)⁻¹ * α 0) * ((α 1)⁻¹ * α 0) := sq _
      _ = (β 1 * (β 0)⁻¹) * (β 0 * (β 1)⁻¹) := congrArg₂ (· * ·) hg1 hg2
      _ = 1 := by group
  have hg_five : ((α 1)⁻¹ * α 0) ^ 5 = 1 := by
    simpa [hcard] using pow_card_eq_one (x := (α 1)⁻¹ * α 0)
  have hg_eq_one : (α 1)⁻¹ * α 0 = 1 := by
    have hpow : ((α 1)⁻¹ * α 0) ^ 5 = (((α 1)⁻¹ * α 0) ^ 2) ^ 2 * ((α 1)⁻¹ * α 0) := by
      rw [← pow_mul, ← pow_succ]
    rw [hg_five, hg_sq, one_pow, one_mul] at hpow
    exact hpow.symm
  have hab : α 0 = α 1 := by
    calc α 0 = α 1 * ((α 1)⁻¹ * α 0) := by group
      _ = α 1 := by rw [hg_eq_one, mul_one]
  exact (by decide : (0 : Fin 5) ≠ 1) (α.injective hab)

/-! ### Part 2: Bipermutive quasigroup CA on `(ℤ → A, m_A^{⊗ ℤ})` -/

/-- `bipermutiveCA op` commutes with the left shift `leftShift`. -/
theorem bipermutiveCA_comm_shift {A : Type*} (op : A → A → A) :
    bipermutiveCA op ∘ leftShift = leftShift ∘ bipermutiveCA op := by
  funext x n
  rfl

/-- Shift by `r : ℤ` as a measurable equivalence of `ℤ → A`. -/
def intShiftEquiv {A : Type*} [MeasurableSpace A] (r : ℤ) : (ℤ → A) ≃ᵐ (ℤ → A) where
  toFun x n := x (n + r)
  invFun x n := x (n - r)
  left_inv x := by funext n; simp
  right_inv x := by funext n; simp
  measurable_toFun := Measurable.of_eval fun n => measurable_pi_apply (n + r)
  measurable_invFun := Measurable.of_eval fun n => measurable_pi_apply (n - r)

lemma bipermutiveCA_iter_comm_shift {A : Type*} [MeasurableSpace A]
    (op : A → A → A) (m : ℕ) (r : ℤ) (x : ℤ → A) :
    (bipermutiveCA op)^[m] (intShiftEquiv r x) = intShiftEquiv r ((bipermutiveCA op)^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    have h1 : bipermutiveCA op (intShiftEquiv r x) = intShiftEquiv r (bipermutiveCA op x) := by
      funext n
      simp only [bipermutiveCA, intShiftEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      congr 2; omega
    rw [h1, ih]

/-- Forward cellular automaton evaluation `evalCA op w t j = (Φ^[t] w) j`. -/
def evalCA {A : Type*} (op : A → A → A) (w : ℤ → A) : ℕ → ℤ → A
  | 0, j => w j
  | t + 1, j => op (evalCA op w t j) (evalCA op w t (j + 1))

lemma evalCA_eq_natExt {A : Type*} (op : A → A → A) (x : NaturalExtSpace (bipermutiveCA op)) :
    ∀ (t : ℕ) (j : ℤ), evalCA op (x.1 0) t j = x.1 t j
  | 0, _ => rfl
  | t + 1, j => by
    simp only [evalCA, evalCA_eq_natExt op x t]
    have h := congr_fun (x.2 (t : ℤ)) j
    simpa [bipermutiveCA, Nat.cast_add, Nat.cast_one] using h

lemma evalCA_congr {A : Type*} (op : A → A → A) (w₁ w₂ : ℤ → A) :
    ∀ (t : ℕ) (j : ℤ), (∀ k : ℤ, j ≤ k → k ≤ j + t → w₁ k = w₂ k) →
      evalCA op w₁ t j = evalCA op w₂ t j
  | 0, j, h => h j le_rfl (by omega)
  | t + 1, j, h => by
    simp only [evalCA]
    congr 1
    · exact evalCA_congr op w₁ w₂ t j (fun k hk1 hk2 => h k hk1 (by omega))
    · exact evalCA_congr op w₁ w₂ t (j + 1) (fun k hk1 hk2 => h k (by omega) (by omega))

/-- Left translation bijection `x ↦ op a x` in a quasigroup. -/
noncomputable def leftDiv {A : Type*} (op : A → A → A) (hop : IsQuasigroup op) (a : A) : A ≃ A :=
  Equiv.ofBijective (fun x => op a x) (hop.1 a)

/-- Right translation bijection `y ↦ op y a` in a quasigroup. -/
noncomputable def rightDiv {A : Type*} (op : A → A → A) (hop : IsQuasigroup op) (a : A) : A ≃ A :=
  Equiv.ofBijective (fun y => op y a) (hop.2 a)

lemma op_leftDiv_symm {A : Type*} (op : A → A → A) (hop : IsQuasigroup op) (a b : A) :
    op a ((leftDiv op hop a).symm b) = b :=
  (leftDiv op hop a).apply_symm_apply b

lemma leftDiv_symm_op {A : Type*} (op : A → A → A) (hop : IsQuasigroup op) (a x : A) :
    (leftDiv op hop a).symm (op a x) = x :=
  (leftDiv op hop a).symm_apply_apply x

lemma op_rightDiv_symm {A : Type*} (op : A → A → A) (hop : IsQuasigroup op) (a b : A) :
    op ((rightDiv op hop a).symm b) a = b :=
  (rightDiv op hop a).apply_symm_apply b

lemma rightDiv_symm_op {A : Type*} (op : A → A → A) (hop : IsQuasigroup op) (a y : A) :
    (rightDiv op hop a).symm (op y a) = y :=
  (rightDiv op hop a).symm_apply_apply y

/-- Forward (non-negative index) solver for `op (x n) (x (n+1)) = y n` with `x 0 = a`. -/
noncomputable def solvePos {A : Type*} (op : A → A → A) (hop : IsQuasigroup op)
    (y : ℤ → A) (a : A) : ℕ → A
  | 0 => a
  | k + 1 => (leftDiv op hop (solvePos op hop y a k)).symm (y k)

/-- Backward (negative index) solver: `solveNeg k` gives `x (-(k + 1))`. -/
noncomputable def solveNeg {A : Type*} (op : A → A → A) (hop : IsQuasigroup op)
    (y : ℤ → A) (a : A) : ℕ → A
  | 0 => (rightDiv op hop a).symm (y (-1))
  | k + 1 => (rightDiv op hop (solveNeg op hop y a k)).symm (y (Int.negSucc (k + 1)))

/-- Unique preimage `x ∈ ℤ → A` satisfying `bipermutiveCA op x = y` and `x 0 = a`. -/
noncomputable def bipermutiveCASolve {A : Type*} (op : A → A → A) (hop : IsQuasigroup op)
    (y : ℤ → A) (a : A) : ℤ → A
  | Int.ofNat k => solvePos op hop y a k
  | Int.negSucc k => solveNeg op hop y a k

@[simp]
lemma bipermutiveCASolve_zero {A : Type*} (op : A → A → A) (hop : IsQuasigroup op)
    (y : ℤ → A) (a : A) :
    bipermutiveCASolve op hop y a 0 = a := rfl

lemma bipermutiveCA_solve {A : Type*} (op : A → A → A) (hop : IsQuasigroup op)
    (y : ℤ → A) (a : A) :
    bipermutiveCA op (bipermutiveCASolve op hop y a) = y := by
  funext n
  cases n with
  | ofNat k =>
    change op (solvePos op hop y a k) (solvePos op hop y a (k + 1)) = y (Int.ofNat k)
    simp only [solvePos]
    exact op_leftDiv_symm op hop _ _
  | negSucc k =>
    cases k with
    | zero =>
      change op (solveNeg op hop y a 0) (solvePos op hop y a 0) = y (-1)
      simp only [solveNeg, solvePos]
      exact op_rightDiv_symm op hop _ _
    | succ k =>
      have hsucc : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      change op (bipermutiveCASolve op hop y a (Int.negSucc (k + 1)))
        (bipermutiveCASolve op hop y a (Int.negSucc (k + 1) + 1)) = y (Int.negSucc (k + 1))
      rw [hsucc]
      change op (solveNeg op hop y a (k + 1)) (solveNeg op hop y a k) = y (Int.negSucc (k + 1))
      simp only [solveNeg]
      exact op_rightDiv_symm op hop _ _

lemma bipermutiveCASolve_ca {A : Type*} (op : A → A → A) (hop : IsQuasigroup op) (x : ℤ → A) :
    bipermutiveCASolve op hop (bipermutiveCA op x) (x 0) = x := by
  funext n
  cases n with
  | ofNat k =>
    change solvePos op hop (bipermutiveCA op x) (x 0) k = x k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [solvePos, ih, bipermutiveCA]
      have hcast : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
      rw [hcast]
      exact leftDiv_symm_op op hop (x k) (x (k + 1 : ℕ))
  | negSucc k =>
    change solveNeg op hop (bipermutiveCA op x) (x 0) k = x (Int.negSucc k)
    induction k with
    | zero =>
      simp only [solveNeg, bipermutiveCA]
      have h0 : (-1 : ℤ) + 1 = 0 := by omega
      rw [h0]
      exact rightDiv_symm_op op hop (x 0) (x (-1))
    | succ k ih =>
      simp only [solveNeg, ih, bipermutiveCA]
      have hsucc : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [hsucc]
      exact rightDiv_symm_op op hop (x (Int.negSucc k)) (x (Int.negSucc (k + 1)))

/-- Uniform probability measure `m_A = |A|⁻¹ • Measure.count` on a finite type `A`. -/
noncomputable def unifMeasure (A : Type*) [Fintype A] [MeasurableSpace A] : Measure A :=
  (Fintype.card A : ℝ≥0∞)⁻¹ • Measure.count

/-- Uniform Bernoulli product probability measure `m_A^{⊗ ℤ}` on `ℤ → A`. -/
noncomputable def bernoulliMeasure (A : Type*) [Fintype A] [MeasurableSpace A] :
    Measure (ℤ → A) :=
  Measure.infinitePi (fun _ : ℤ => unifMeasure A)

lemma unifMeasure_isProbabilityMeasure {A : Type*} [Fintype A] [MeasurableSpace A]
    (hA : Nonempty A) :
    IsProbabilityMeasure (unifMeasure A) := by
  constructor
  simp only [unifMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  have hne0 : (Fintype.card A : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA).ne'
  exact ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)

lemma unifMeasure_singleton {A : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (a : A) :
    unifMeasure A {a} = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  simp [unifMeasure]

lemma bernoulliMeasure_isProbabilityMeasure {A : Type*} [Fintype A] [MeasurableSpace A]
    (hA : Nonempty A) :
    IsProbabilityMeasure (bernoulliMeasure A) := by
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  unfold bernoulliMeasure
  infer_instance

private lemma count_preimage_equiv {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (e : α ≃ β) (S : Set β) :
    Measure.count (e ⁻¹' S) = Measure.count S := by
  rw [Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    simpa using ha
  · intro a₁ _ a₂ _ h
    exact e.injective h
  · intro b hb
    exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩

section BipermutiveCA

variable {A : Type*} [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

lemma measurable_bipermutiveCA (op : A → A → A) : Measurable (bipermutiveCA op) := by
  refine Measurable.of_eval fun n => ?_
  have hpair : Measurable (fun x : ℤ → A => (x n, x (n + 1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  exact (measurable_of_countable (fun p : A × A => op p.1 p.2)).comp hpair

lemma measurable_solvePos (op : A → A → A) (hop : IsQuasigroup op) (k : ℕ) :
    Measurable (fun p : (ℤ → A) × A => solvePos op hop p.1 p.2 k) := by
  induction k with
  | zero => exact measurable_snd
  | succ k ih =>
    have hpair : Measurable (fun p : (ℤ → A) × A => (solvePos op hop p.1 p.2 k, p.1 k)) :=
      ih.prodMk ((measurable_pi_apply (k : ℤ)).comp measurable_fst)
    exact (measurable_of_countable (fun q : A × A => (leftDiv op hop q.1).symm q.2)).comp hpair

lemma measurable_solveNeg (op : A → A → A) (hop : IsQuasigroup op) (k : ℕ) :
    Measurable (fun p : (ℤ → A) × A => solveNeg op hop p.1 p.2 k) := by
  induction k with
  | zero =>
    have hpair : Measurable (fun p : (ℤ → A) × A => (p.2, p.1 (-1))) :=
      measurable_snd.prodMk ((measurable_pi_apply (-1 : ℤ)).comp measurable_fst)
    exact (measurable_of_countable (fun q : A × A => (rightDiv op hop q.1).symm q.2)).comp hpair
  | succ k ih =>
    have hpair : Measurable (fun p : (ℤ → A) × A =>
        (solveNeg op hop p.1 p.2 k, p.1 (Int.negSucc (k + 1)))) :=
      ih.prodMk ((measurable_pi_apply (Int.negSucc (k + 1))).comp measurable_fst)
    exact (measurable_of_countable (fun q : A × A => (rightDiv op hop q.1).symm q.2)).comp hpair

lemma measurable_bipermutiveCASolve (op : A → A → A) (hop : IsQuasigroup op) :
    Measurable (fun p : (ℤ → A) × A => bipermutiveCASolve op hop p.1 p.2) := by
  refine Measurable.of_eval fun n => ?_
  cases n with
  | ofNat k => exact measurable_solvePos op hop k
  | negSucc k => exact measurable_solveNeg op hop k

/-- Measurable equivalence `x ↦ (Φ x, x 0)` from `ℤ → A` to `(ℤ → A) × A`. -/
noncomputable def bipermutiveCAEquiv (op : A → A → A) (hop : IsQuasigroup op) :
    (ℤ → A) ≃ᵐ (ℤ → A) × A where
  toFun x := (bipermutiveCA op x, x 0)
  invFun p := bipermutiveCASolve op hop p.1 p.2
  left_inv x := bipermutiveCASolve_ca op hop x
  right_inv p := Prod.ext (bipermutiveCA_solve op hop p.1 p.2) (bipermutiveCASolve_zero op hop p.1 p.2)
  measurable_toFun := (measurable_bipermutiveCA op).prodMk (measurable_pi_apply 0)
  measurable_invFun := measurable_bipermutiveCASolve op hop

lemma intShiftEquiv_measurePreserving (hA : Nonempty A) (r : ℤ) :
    MeasurePreserving (intShiftEquiv (A := A) r) (bernoulliMeasure A) (bernoulliMeasure A) := by
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  refine ⟨(intShiftEquiv r).measurable, ?_⟩
  refine Measure.eq_infinitePi (fun _ : ℤ => unifMeasure A) fun s t ht => ?_
  rw [Measure.map_apply (intShiftEquiv r).measurable
    (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  have hpre : (intShiftEquiv (A := A) r) ⁻¹' Set.pi (↑s) t =
      Set.pi (↑(s.image (· + r))) (fun j => t (j - r)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, intShiftEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro hx j ⟨i, hi, rfl⟩
      simpa using hx i hi
    · intro hx i hi
      simpa using hx (i + r) ⟨i, hi, rfl⟩
  rw [hpre, bernoulliMeasure, Measure.infinitePi_pi _ (fun j _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- The left shift `leftShift` preserves the uniform Bernoulli measure `bernoulliMeasure A`. -/
theorem leftShift_measurePreserving (hA : Nonempty A) :
    MeasurePreserving (leftShift (A := A)) (bernoulliMeasure A) (bernoulliMeasure A) :=
  intShiftEquiv_measurePreserving hA 1

/-- Finite-window bijection `Icc (-N) (N+1) → A ≃ (Icc (-N) N → A) × A`. -/
noncomputable def finWindowEquiv (op : A → A → A) (hop : IsQuasigroup op) (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N + 1 : ℤ) → A) ≃
      (Finset.Icc (-(N : ℤ)) (N : ℤ) → A) × A where
  toFun v :=
    (fun j =>
      let hj := Finset.mem_Icc.mp j.2
      op (v ⟨j.1, Finset.mem_Icc.mpr ⟨hj.1, by omega⟩⟩)
         (v ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩),
      v ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  invFun p i :=
    let extY : ℤ → A := fun j =>
      if h : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then p.1 ⟨j, h⟩ else p.2
    bipermutiveCASolve op hop extY p.2 i.1
  left_inv v := by
    funext ⟨i, hi⟩
    set extY : ℤ → A := fun j =>
      if h : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then
        let hj := Finset.mem_Icc.mp h
        op (v ⟨j, Finset.mem_Icc.mpr ⟨hj.1, by omega⟩⟩)
           (v ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
      else v ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    cases i with
    | ofNat k =>
      have hk : (k : ℤ) ≤ N + 1 := (Finset.mem_Icc.mp hi).2
      change solvePos op hop extY (v ⟨0, _⟩) k = v ⟨Int.ofNat k, hi⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        have hkN : (k : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hk1 : (k : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N + 1 : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have ih' := ih hk1 (by omega)
        simp only [solvePos, ih', extY, hkN, ↓reduceDIte]
        have hv : v ⟨(k : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ =
            v ⟨Int.ofNat (k + 1), hi⟩ := by congr 1
        rw [hv]
        exact leftDiv_symm_op op hop _ _
    | negSucc k =>
      have hk : -(N : ℤ) ≤ Int.negSucc k := (Finset.mem_Icc.mp hi).1
      change solveNeg op hop extY (v ⟨0, _⟩) k = v ⟨Int.negSucc k, hi⟩
      induction k with
      | zero =>
        have hmem : (-1 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp only [solveNeg, extY, hmem, ↓reduceDIte]
        have hv0 : v ⟨(-1 : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ =
            v ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ := by congr 1
        rw [hv0]
        exact rightDiv_symm_op op hop _ _
      | succ k ih =>
        have hmem : Int.negSucc (k + 1) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hprev : Int.negSucc k ∈ Finset.Icc (-(N : ℤ)) (N + 1 : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have ih' := ih hprev (by omega)
        simp only [solveNeg, ih', extY, hmem, ↓reduceDIte]
        have hv : v ⟨Int.negSucc (k + 1) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ =
            v ⟨Int.negSucc k, hprev⟩ := by congr 1
        rw [hv]
        exact rightDiv_symm_op op hop _ _
  right_inv p := by
    dsimp only
    refine Prod.ext ?_ rfl
    funext ⟨j, hj⟩
    have hca := congr_fun (bipermutiveCA_solve op hop
      (fun m => if h : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then p.1 ⟨m, h⟩ else p.2) p.2) j
    simpa [bipermutiveCA, hj] using hca

private lemma measure_pi_unifMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hA : Nonempty A) (E : Set (ι → A)) :
    Measure.pi (fun _ : ι => unifMeasure A) E =
      ((Fintype.card A : ℝ≥0∞) ^ Fintype.card ι)⁻¹ * Measure.count E := by
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  have h1 : ((Fintype.card A : ℝ≥0∞) ^ Fintype.card ι)⁻¹ • (Measure.count : Measure (ι → A)) =
      Measure.pi (fun _ : ι => unifMeasure A) := by
    refine (Measure.pi_eq (μ := fun _ : ι => unifMeasure A) fun s _ => ?_).symm
    simp only [smul_apply, smul_eq_mul, Measure.count_apply_finite _ (Set.toFinite _)]
    have hcard_pi : ((Set.univ.pi s).toFinite.toFinset.card : ℝ≥0∞) =
        ∏ i : ι, ((s i).toFinite.toFinset.card : ℝ≥0∞) := by
      have hset : (Set.univ.pi s).toFinite.toFinset =
          Fintype.piFinset (fun i : ι => (s i).toFinite.toFinset) := by
        ext f; simp
      rw [hset, Fintype.card_piFinset, Nat.cast_prod]
    rw [hcard_pi]
    simp only [unifMeasure, smul_apply, smul_eq_mul,
      Measure.count_apply_finite _ (Set.toFinite _), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]
  rw [← h1, smul_apply, smul_eq_mul]

/-- The measurable equivalence `x ↦ (Φ x, x 0)` is measure-preserving from `bernoulliMeasure A`
to `(bernoulliMeasure A).prod (unifMeasure A)`. -/
theorem bipermutiveCAEquiv_measurePreserving (op : A → A → A) (hop : IsQuasigroup op)
    (hA : Nonempty A) :
    MeasurePreserving (bipermutiveCAEquiv op hop)
      (bernoulliMeasure A) ((bernoulliMeasure A).prod (unifMeasure A)) := by
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  have : IsProbabilityMeasure (bernoulliMeasure A) := bernoulliMeasure_isProbabilityMeasure hA
  refine ⟨(bipermutiveCAEquiv op hop).measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs _ => ?_
  have hsingle : ∀ a : A,
      ((bernoulliMeasure A).map (bipermutiveCAEquiv op hop)) (s ×ˢ ({a} : Set A)) =
        bernoulliMeasure A s * unifMeasure A {a} := by
    intro a
    set μa : Measure (ℤ → A) :=
      ((bernoulliMeasure A).restrict {x : ℤ → A | x 0 = a}).map (bipermutiveCA op)
    have hμa_eq : ∀ u : Set (ℤ → A), MeasurableSet u →
        ((bernoulliMeasure A).map (bipermutiveCAEquiv op hop)) (u ×ˢ ({a} : Set A)) = μa u := by
      intro u hu
      rw [Measure.map_apply (bipermutiveCAEquiv op hop).measurable (hu.prod .of_discrete),
        Measure.map_apply (measurable_bipermutiveCA op) hu,
        Measure.restrict_apply ((measurable_bipermutiveCA op) hu)]
      congr 1
    rw [hμa_eq s hs, unifMeasure_singleton]
    have hq0 : (Fintype.card A : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA).ne'
    have hqtop : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    suffices hsmul : (Fintype.card A : ℝ≥0∞) • μa = bernoulliMeasure A by
      have hs' := congr_arg (fun m : Measure (ℤ → A) => m s) hsmul
      simp only [smul_apply, smul_eq_mul] at hs'
      calc μa s = (Fintype.card A : ℝ≥0∞)⁻¹ * ((Fintype.card A : ℝ≥0∞) * μa s) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 hqtop, one_mul]
        _ = (Fintype.card A : ℝ≥0∞)⁻¹ * bernoulliMeasure A s := by rw [hs']
        _ = bernoulliMeasure A s * (Fintype.card A : ℝ≥0∞)⁻¹ := mul_comm _ _
    refine Measure.eq_infinitePi (fun _ : ℤ => unifMeasure A) fun S r _ => ?_
    let N : ℕ := S.sup (fun i => i.natAbs)
    let J : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N + 1 : ℤ)
    have hSJ : S ⊆ J := fun i hi => by
      have hle : i.natAbs ≤ N := Finset.le_sup (f := fun j : ℤ => j.natAbs) hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let r' : ℤ → Set A := fun i => if i ∈ S then r i else Set.univ
    have hpi_eq : Set.pi (↑S) r = Set.pi (↑J) r' := by
      ext y
      simp only [Set.mem_pi, Finset.mem_coe, r']
      constructor
      · intro hy i _
        split_ifs with hi
        · exact hy i hi
        · trivial
      · intro hy i hi
        have := hy i (hSJ hi)
        simpa [hi] using this
    have hprod_eq : ∏ i ∈ S, unifMeasure A (r i) = ∏ i ∈ J, unifMeasure A (r' i) := by
      rw [← Finset.prod_subset hSJ]
      · refine Finset.prod_congr rfl fun i hi => by simp [r', hi]
      · intro i _ hiS
        simp [r', hiS]
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_bipermutiveCA op)
      (MeasurableSet.pi S.countable_toSet fun _ _ => .of_discrete),
      Measure.restrict_apply ((measurable_bipermutiveCA op)
        (MeasurableSet.pi S.countable_toSet fun _ _ => .of_discrete)),
      hpi_eq, hprod_eq]
    let E_I : Set (I → A) :=
      (finWindowEquiv op hop N) ⁻¹' ((Set.univ.pi (fun j : J => r' j.1)) ×ˢ ({a} : Set A))
    have hcyl : bipermutiveCA op ⁻¹' Set.pi (↑J) r' ∩ {x : ℤ → A | x 0 = a} =
        cylinder I E_I := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
        Set.mem_ofPred_eq, cylinder, E_I, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
        forall_true_left, finWindowEquiv, Equiv.coe_fn_mk, Finset.restrict, bipermutiveCA]
      constructor
      · rintro ⟨hx1, hx0⟩
        exact ⟨fun j => hx1 j.1 j.2, hx0⟩
      · rintro ⟨hx1, hx0⟩
        exact ⟨fun j hj => hx1 ⟨j, hj⟩, hx0⟩
    rw [hcyl, bernoulliMeasure, Measure.infinitePi_cylinder _ .of_discrete,
      measure_pi_unifMeasure hA E_I]
    have hcount_EI : Measure.count E_I = ∏ j ∈ J, Measure.count (r' j) := by
      rw [count_preimage_equiv (finWindowEquiv op hop N)]
      rw [Measure.count_apply_finite _ (Set.toFinite _)]
      have hset : ((Set.univ.pi (fun j : J => r' j.1)) ×ˢ ({a} : Set A)).toFinite.toFinset =
          (Fintype.piFinset (fun j : J => (r' j.1).toFinite.toFinset)) ×ˢ {a} := by
        ext p
        simp only [Set.Finite.mem_toFinset, Set.mem_prod, Set.mem_pi, Set.mem_univ,
          forall_true_left, Set.mem_singleton_iff, Finset.mem_product, Fintype.mem_piFinset,
          Finset.mem_singleton]
      rw [hset, Finset.card_product, Finset.card_singleton, mul_one,
        Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_attach J (fun j => Measure.count (r' j))]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Measure.count_apply_finite _ (Set.toFinite _)]
    rw [hcount_EI]
    have hcard_I : Fintype.card I = J.card + 1 := by
      simp only [Fintype.card_coe, I, J, Int.card_Icc]
      omega
    rw [hcard_I, pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero _ hq0))
      (Or.inl (ENNReal.pow_ne_top hqtop))]
    calc (Fintype.card A : ℝ≥0∞) *
          (((Fintype.card A : ℝ≥0∞) ^ J.card)⁻¹ * (Fintype.card A : ℝ≥0∞)⁻¹ *
            ∏ j ∈ J, Measure.count (r' j))
        = ((Fintype.card A : ℝ≥0∞) * (Fintype.card A : ℝ≥0∞)⁻¹) *
            (((Fintype.card A : ℝ≥0∞) ^ J.card)⁻¹ * ∏ j ∈ J, Measure.count (r' j)) := by ring
      _ = ((Fintype.card A : ℝ≥0∞) ^ J.card)⁻¹ * ∏ j ∈ J, Measure.count (r' j) := by
            rw [ENNReal.mul_inv_cancel hq0 hqtop, one_mul]
      _ = ∏ j ∈ J, unifMeasure A (r' j) := by
            simp only [unifMeasure, smul_apply, smul_eq_mul,
              Finset.prod_mul_distrib, Finset.prod_const, ENNReal.inv_pow]
  have hdecomp : s ×ˢ t = ⋃ a ∈ t.toFinite.toFinset, s ×ˢ ({a} : Set A) := by
    ext ⟨x, b⟩; simp
  have hdisj : Set.PairwiseDisjoint (t.toFinite.toFinset : Set A) (fun a => s ×ˢ ({a} : Set A)) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun p hp1 hp2 => hab (hp1.2.symm.trans hp2.2)
  rw [hdecomp, measure_biUnion_finset hdisj (fun a _ => hs.prod .of_discrete)]
  simp_rw [hsingle]
  rw [← Finset.mul_sum]
  congr 1
  have ht_eq : t = ⋃ a ∈ t.toFinite.toFinset, ({a} : Set A) := by ext b; simp
  have hdisj_t : Set.PairwiseDisjoint (t.toFinite.toFinset : Set A) (fun a => ({a} : Set A)) :=
    fun a _ b _ hab => Set.disjoint_singleton.mpr hab
  conv_rhs => rw [ht_eq, measure_biUnion_finset hdisj_t (fun _ _ => .of_discrete)]

/-- The bipermutive quasigroup CA `bipermutiveCA op` preserves `bernoulliMeasure A`. -/
theorem bipermutiveCA_measurePreserving (op : A → A → A) (hop : IsQuasigroup op)
    (hA : Nonempty A) :
    MeasurePreserving (bipermutiveCA op) (bernoulliMeasure A) (bernoulliMeasure A) := by
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  have : IsProbabilityMeasure (bernoulliMeasure A) := bernoulliMeasure_isProbabilityMeasure hA
  exact (measurePreserving_prod_fst (bernoulliMeasure A) (unifMeasure A)).comp
    (bipermutiveCAEquiv_measurePreserving op hop hA)

/-! #### Exactness of `bipermutiveCA op` -/

/-- Helper equivalence `((ℤ → A) × (Fin m → A)) × A ≃ᵐ (ℤ → A) × (Fin (m + 1) → A)`. -/
def finConsProdEquiv (m : ℕ) :
    ((ℤ → A) × (Fin m → A)) × A ≃ᵐ (ℤ → A) × (Fin (m + 1) → A) where
  toFun p := (p.1.1, Fin.cons p.2 p.1.2)
  invFun q := ((q.1, fun i => q.2 i.succ), q.2 0)
  left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
  right_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ext i; cases i using Fin.cases <;> simp)
  measurable_toFun := (measurable_fst.comp measurable_fst).prodMk
    (Measurable.of_eval fun i : Fin (m + 1) => by
      cases i using Fin.cases with
      | zero => exact measurable_snd
      | succ j => exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
  measurable_invFun := ((measurable_fst.prodMk
    (Measurable.of_eval fun i : Fin m =>
      (measurable_pi_apply i.succ).comp measurable_snd)).prodMk
    ((measurable_pi_apply 0).comp measurable_snd))

/-- `m`-fold iteration of `bipermutiveCAEquiv`: maps `x` to `(Φ^[m] x, fun i : Fin m => (Φ^[i] x) 0)`. -/
noncomputable def iterCAEquiv (op : A → A → A) (hop : IsQuasigroup op) :
    (m : ℕ) → (ℤ → A) ≃ᵐ (ℤ → A) × (Fin m → A)
  | 0 =>
    { toFun := fun x => (x, Fin.elim0)
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i)
      measurable_toFun := measurable_id.prodMk measurable_const
      measurable_invFun := measurable_fst }
  | m + 1 =>
    (bipermutiveCAEquiv op hop).trans <|
      ((iterCAEquiv op hop m).prodCongr (.refl A)).trans (finConsProdEquiv m)

lemma iterCAEquiv_fst (op : A → A → A) (hop : IsQuasigroup op) (m : ℕ) (x : ℤ → A) :
    (iterCAEquiv op hop m x).1 = (bipermutiveCA op)^[m] x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    change (iterCAEquiv op hop m (bipermutiveCA op x)).1 = (bipermutiveCA op)^[m + 1] x
    rw [ih, Function.iterate_succ_apply]

lemma iterCAEquiv_snd (op : A → A → A) (hop : IsQuasigroup op) (m : ℕ) (x : ℤ → A) (i : Fin m) :
    (iterCAEquiv op hop m x).2 i = ((bipermutiveCA op)^[i.1] x) 0 := by
  induction m generalizing x with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    change (Fin.cons (α := fun _ => A) (x 0) (iterCAEquiv op hop m (bipermutiveCA op x)).2) i =
      ((bipermutiveCA op)^[i.1] x) 0
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.cons_succ, Fin.val_succ, Function.iterate_succ_apply]
      exact ih (bipermutiveCA op x) j

lemma iterCAEquiv_measurePreserving (op : A → A → A) (hop : IsQuasigroup op)
    (hA : Nonempty A) (m : ℕ) :
    MeasurePreserving (iterCAEquiv op hop m)
      (bernoulliMeasure A) ((bernoulliMeasure A).prod (Measure.pi fun _ : Fin m => unifMeasure A)) := by
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  have : IsProbabilityMeasure (bernoulliMeasure A) := bernoulliMeasure_isProbabilityMeasure hA
  induction m with
  | zero =>
    refine ⟨(iterCAEquiv op hop 0).measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs _ => ?_
    rw [Measure.map_apply (iterCAEquiv op hop 0).measurable (hs.prod .of_discrete)]
    by_cases h0 : (Fin.elim0 : Fin 0 → A) ∈ t
    · have ht : t = Set.univ := Set.eq_univ_iff_forall.mpr fun f => by
        convert h0
      rw [ht, measure_univ, mul_one]
      congr 1; ext x; simp [iterCAEquiv]
    · have ht : t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf => by
        apply h0; convert hf
      rw [ht, measure_empty, mul_zero]
      have hpre : (iterCAEquiv op hop 0) ⁻¹' (s ×ˢ (∅ : Set (Fin 0 → A))) = ∅ := by simp
      rw [hpre, measure_empty]
  | succ m ih =>
    have hstep1 := bipermutiveCAEquiv_measurePreserving op hop hA
    have hstep2 : MeasurePreserving ((iterCAEquiv op hop m).prodCongr (.refl A))
        ((bernoulliMeasure A).prod (unifMeasure A))
        (((bernoulliMeasure A).prod (Measure.pi fun _ : Fin m => unifMeasure A)).prod (unifMeasure A)) :=
      ih.prod (MeasurePreserving.id (unifMeasure A))
    have hstep3 : MeasurePreserving (finConsProdEquiv (A := A) m)
        (((bernoulliMeasure A).prod (Measure.pi fun _ : Fin m => unifMeasure A)).prod (unifMeasure A))
        ((bernoulliMeasure A).prod (Measure.pi fun _ : Fin (m + 1) => unifMeasure A)) := by
      refine ⟨(finConsProdEquiv m).measurable, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs _ => ?_
      rw [Measure.map_apply (finConsProdEquiv m).measurable (hs.prod .of_discrete)]
      have ht_single : ∀ g : Fin (m + 1) → A,
          (((bernoulliMeasure A).prod (Measure.pi fun _ : Fin m => unifMeasure A)).prod (unifMeasure A))
            ((finConsProdEquiv m) ⁻¹' (s ×ˢ ({g} : Set (Fin (m + 1) → A)))) =
          bernoulliMeasure A s * Measure.pi (fun _ : Fin (m + 1) => unifMeasure A) {g} := by
        intro g
        have hpre : (finConsProdEquiv m) ⁻¹' (s ×ˢ ({g} : Set (Fin (m + 1) → A))) =
            (s ×ˢ ({fun i : Fin m => g i.succ} : Set (Fin m → A))) ×ˢ ({g 0} : Set A) := by
          ext ⟨⟨x, f⟩, a⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, finConsProdEquiv,
            MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          constructor
          · rintro ⟨hx, hcons⟩
            refine ⟨⟨hx, ?_⟩, ?_⟩
            · funext i; simpa using congr_fun hcons i.succ
            · simpa using congr_fun hcons 0
          · rintro ⟨⟨hx, hf⟩, ha⟩
            refine ⟨hx, ?_⟩
            funext i
            cases i using Fin.cases with
            | zero => simpa using ha
            | succ j => simpa using congr_fun hf j
        rw [hpre, Measure.prod_prod, Measure.prod_prod,
          measure_pi_unifMeasure hA, measure_pi_unifMeasure hA, unifMeasure_singleton]
        simp only [Measure.count_singleton, mul_one, Fintype.card_fin]
        rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA).ne')))
          (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))]
        ring
      have hdecomp : s ×ˢ t = ⋃ g ∈ t.toFinite.toFinset, s ×ˢ ({g} : Set (Fin (m + 1) → A)) := by
        ext ⟨x, g⟩; simp
      have hdisj : Set.PairwiseDisjoint (t.toFinite.toFinset : Set (Fin (m + 1) → A))
          (fun g => (finConsProdEquiv m) ⁻¹' (s ×ˢ ({g} : Set (Fin (m + 1) → A)))) := by
        intro g₁ _ g₂ _ hne
        refine Set.disjoint_left.mpr fun p hp1 hp2 => ?_
        have h1 : (finConsProdEquiv m p).2 = g₁ := (Set.mem_prod.mp hp1).2
        have h2 : (finConsProdEquiv m p).2 = g₂ := (Set.mem_prod.mp hp2).2
        exact hne (h1.symm.trans h2)
      rw [hdecomp, Set.preimage_iUnion₂, measure_biUnion_finset hdisj
        (fun _ _ => (finConsProdEquiv m).measurable (hs.prod .of_discrete))]
      simp_rw [ht_single]
      rw [← Finset.mul_sum]
      congr 1
      have ht_eq : t = ⋃ g ∈ t.toFinite.toFinset, ({g} : Set (Fin (m + 1) → A)) := by ext g; simp
      have hdisj_t : Set.PairwiseDisjoint (t.toFinite.toFinset : Set (Fin (m + 1) → A))
          (fun g => ({g} : Set (Fin (m + 1) → A))) :=
        fun _ _ _ _ hne => Set.disjoint_singleton.mpr hne
      conv_rhs => rw [ht_eq, measure_biUnion_finset hdisj_t (fun _ _ => .of_discrete)]
    exact hstep3.comp (hstep2.comp hstep1)

/-- One-step finite-prefix bijection `(v 0, ..., v m) ≃ (v 0, op (v 0) (v 1), ..., op (v (m-1)) (v m))`. -/
noncomputable def finPrefixStepEquiv (op : A → A → A) (hop : IsQuasigroup op) (m : ℕ) :
    (Fin (m + 1) → A) ≃ A × (Fin m → A) where
  toFun v := (v 0, fun i => op (v i.castSucc) (v i.succ))
  invFun p i :=
    let extY : ℤ → A := fun j =>
      if h : 0 ≤ j ∧ j < m then p.2 ⟨j.toNat, by omega⟩ else p.1
    solvePos op hop extY p.1 i.1
  left_inv v := by
    funext ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hcond : 0 ≤ (k : ℤ) ∧ (k : ℤ) < m := ⟨by omega, by omega⟩
      have ih' := ih (by omega)
      simp only [solvePos, ih']
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      have hv1 : v (⟨(k : ℤ).toNat, by omega⟩ : Fin m).castSucc = v ⟨k, by omega⟩ := by
        congr 1
      have hv2 : v (⟨(k : ℤ).toNat, by omega⟩ : Fin m).succ = v ⟨k + 1, hk⟩ := by
        congr 1
      rw [hv1, hv2]
      exact leftDiv_symm_op op hop _ _
  right_inv p := by
    dsimp only
    refine Prod.ext rfl ?_
    funext ⟨k, hk⟩
    have hcond : 0 ≤ (k : ℤ) ∧ (k : ℤ) < m := ⟨by omega, by omega⟩
    simp only [Fin.val_castSucc, Fin.val_succ, solvePos]
    rw [op_leftDiv_symm op hop, dite_eq_left_of_eq_true (eq_true hcond)]
    congr 1

/-- Triangular bijection `T_m : (Fin m → A) ≃ (Fin m → A)` sending `(x 0, ..., x (m-1))`
to `(x 0, (Φ x) 0, ..., (Φ^[m-1] x) 0)`. -/
noncomputable def triangularEquiv (op : A → A → A) (hop : IsQuasigroup op) :
    (m : ℕ) → (Fin m → A) ≃ (Fin m → A)
  | 0 => Equiv.refl _
  | m + 1 =>
    (finPrefixStepEquiv op hop m).trans <|
      ((Equiv.refl A).prodCongr (triangularEquiv op hop m)).trans
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun g => (g 0, fun i => g i.succ)
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun _ => by ext i; cases i using Fin.cases <;> simp }

omit [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A] in
lemma triangularEquiv_apply_seq (op : A → A → A) (hop : IsQuasigroup op) :
    ∀ (m : ℕ) (x : ℤ → A),
      triangularEquiv op hop m (fun i : Fin m => x i.1) =
        fun i : Fin m => ((bipermutiveCA op)^[i.1] x) 0
  | 0, _ => funext fun i => Fin.elim0 i
  | m + 1, x => by
    funext i
    change (Fin.cons (α := fun _ => A) (x 0) (triangularEquiv op hop m
      (fun k : Fin m => op (x (k.castSucc : ℕ)) (x (k.succ : ℕ))))) i =
      ((bipermutiveCA op)^[i.1] x) 0
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.cons_succ, Fin.val_succ, Function.iterate_succ_apply]
      have harg : (fun k : Fin m => op (x (k.castSucc : ℕ)) (x ((k.1 + 1 : ℕ) : ℤ))) =
          (fun k : Fin m => (bipermutiveCA op x) k.1) := by
        funext k
        simp only [bipermutiveCA, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      rw [harg]
      exact congr_fun (triangularEquiv_apply_seq op hop m (bipermutiveCA op x)) j

/-- Measure-preserving equivalence `x ↦ (Φ^[m] x, fun i : Fin m => x i)`. -/
noncomputable def coordIterEquiv (op : A → A → A) (hop : IsQuasigroup op) (m : ℕ) :
    (ℤ → A) ≃ᵐ (ℤ → A) × (Fin m → A) :=
  (iterCAEquiv op hop m).trans
    ((MeasurableEquiv.refl (ℤ → A)).prodCongr
      { toEquiv := (triangularEquiv op hop m).symm
        measurable_toFun := measurable_of_countable _
        measurable_invFun := measurable_of_countable _ })

lemma coordIterEquiv_apply (op : A → A → A) (hop : IsQuasigroup op) (m : ℕ) (x : ℤ → A) :
    coordIterEquiv op hop m x = ((bipermutiveCA op)^[m] x, fun i : Fin m => x i.1) := by
  refine Prod.ext (iterCAEquiv_fst op hop m x) ?_
  change (triangularEquiv op hop m).symm (iterCAEquiv op hop m x).2 = fun i : Fin m => x i.1
  have hsnd : (iterCAEquiv op hop m x).2 =
      triangularEquiv op hop m (fun i : Fin m => x i.1) := by
    rw [triangularEquiv_apply_seq]
    funext i
    exact iterCAEquiv_snd op hop m x i
  rw [hsnd, Equiv.symm_apply_apply]

lemma coordIterEquiv_measurePreserving (op : A → A → A) (hop : IsQuasigroup op)
    (hA : Nonempty A) (m : ℕ) :
    MeasurePreserving (coordIterEquiv op hop m)
      (bernoulliMeasure A) ((bernoulliMeasure A).prod (Measure.pi fun _ : Fin m => unifMeasure A)) := by
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  have : IsProbabilityMeasure (bernoulliMeasure A) := bernoulliMeasure_isProbabilityMeasure hA
  have hbi : MeasurePreserving (triangularEquiv op hop m).symm
      (Measure.pi fun _ : Fin m => unifMeasure A) (Measure.pi fun _ : Fin m => unifMeasure A) := by
    refine ⟨measurable_of_countable _, ?_⟩
    refine Measure.ext fun E _ => ?_
    rw [Measure.map_apply (measurable_of_countable _) .of_discrete,
      measure_pi_unifMeasure hA, measure_pi_unifMeasure hA,
      count_preimage_equiv (triangularEquiv op hop m).symm]
  exact ((MeasurePreserving.id (bernoulliMeasure A)).prod hbi).comp
    (iterCAEquiv_measurePreserving op hop hA m)

/-- **Exactness of `bipermutiveCA op`**: every set `E` in the tail σ-algebra
`⨅ m : ℕ, MeasurableSpace.comap ((bipermutiveCA op)^[m]) inferInstance` has measure `0` or `1`. -/
theorem bipermutiveCA_exact (op : A → A → A) (hop : IsQuasigroup op) (hcard : 2 ≤ Fintype.card A)
    (E : Set (ℤ → A))
    (hE : MeasurableSet[⨅ m : ℕ, MeasurableSpace.comap ((bipermutiveCA op)^[m]) inferInstance] E) :
    bernoulliMeasure A E = 0 ∨ bernoulliMeasure A E = 1 := by
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  have : IsProbabilityMeasure (bernoulliMeasure A) := bernoulliMeasure_isProbabilityMeasure hA
  by_cases hE0 : bernoulliMeasure A E = 0
  · exact Or.inl hE0
  right
  have hE_meas : MeasurableSet E := by
    have h0 : MeasurableSet[MeasurableSpace.comap ((bipermutiveCA op)^[0]) inferInstance] E :=
      iInf_le (fun m : ℕ => MeasurableSpace.comap ((bipermutiveCA op)^[m]) inferInstance) 0 E hE
    rcases h0 with ⟨S, hS, rfl⟩
    exact hS
  have hindep : ∀ (S : Finset ℤ) (t : ℤ → Set A),
      bernoulliMeasure A (Set.pi (↑S) t ∩ E) =
        bernoulliMeasure A (Set.pi (↑S) t) * bernoulliMeasure A E := by
    intro S t
    by_cases hS : S.Nonempty
    · let r : ℤ := S.min' hS
      let m : ℕ := (S.max' hS - r).toNat + 1
      have hEm : MeasurableSet[MeasurableSpace.comap ((bipermutiveCA op)^[m]) inferInstance] E :=
        iInf_le (fun n : ℕ => MeasurableSpace.comap ((bipermutiveCA op)^[n]) inferInstance) m E hE
      rcases hEm with ⟨B, hB, rfl⟩
      let B' : Set (ℤ → A) := (intShiftEquiv (-r)) ⁻¹' B
      have hB' : MeasurableSet B' := (intShiftEquiv (-r)).measurable hB
      let C : Set (Fin m → A) :=
        {v : Fin m → A | ∀ j : ℤ, (hj : j ∈ S) → v ⟨(j - r).toNat, by
          have h1 : r ≤ j := Finset.min'_le S j hj
          have h2 : j ≤ S.max' hS := Finset.le_max' S j hj
          omega⟩ ∈ t j}
      have hshift_inter :
          (intShiftEquiv (-r)) ⁻¹' (Set.pi (↑S) t ∩ ((bipermutiveCA op)^[m]) ⁻¹' B) =
            (coordIterEquiv op hop m) ⁻¹' (B' ×ˢ C) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe,
          Set.mem_prod, coordIterEquiv_apply, B', C, Set.mem_ofPred_eq]
        rw [bipermutiveCA_iter_comm_shift op m (-r) x, and_comm]
        refine and_congr Iff.rfl ?_
        refine forall₂_congr fun j hj => ?_
        have h1 : r ≤ j := Finset.min'_le S j hj
        have hcoord : j + -r = ((j - r).toNat : ℤ) := by omega
        simp only [intShiftEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hcoord]
      have hshift_pi :
          (intShiftEquiv (-r)) ⁻¹' Set.pi (↑S) t =
            (coordIterEquiv op hop m) ⁻¹' (Set.univ ×ˢ C) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
          true_and, coordIterEquiv_apply, C, Set.mem_ofPred_eq]
        refine forall₂_congr fun j hj => ?_
        have h1 : r ≤ j := Finset.min'_le S j hj
        have hcoord : j + -r = ((j - r).toNat : ℤ) := by omega
        simp only [intShiftEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hcoord]
      have hshift_E :
          (intShiftEquiv (-r)) ⁻¹' (((bipermutiveCA op)^[m]) ⁻¹' B) =
            (coordIterEquiv op hop m) ⁻¹' (B' ×ˢ Set.univ) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
          coordIterEquiv_apply, B']
        rw [bipermutiveCA_iter_comm_shift op m (-r) x]
      have hmp_shift := intShiftEquiv_measurePreserving hA (-r)
      have hmp_coord := coordIterEquiv_measurePreserving op hop hA m
      have hmeas_pi : MeasurableSet (Set.pi (↑S) t) :=
        MeasurableSet.pi S.countable_toSet fun _ _ => .of_discrete
      have hmeas_E : MeasurableSet (((bipermutiveCA op)^[m]) ⁻¹' B) :=
        ((measurable_bipermutiveCA op).iterate m) hB
      have h1 : bernoulliMeasure A (Set.pi (↑S) t ∩ ((bipermutiveCA op)^[m]) ⁻¹' B) =
          bernoulliMeasure A B' * Measure.pi (fun _ : Fin m => unifMeasure A) C := by
        rw [← hmp_shift.measure_preimage (hmeas_pi.inter hmeas_E).nullMeasurableSet,
          hshift_inter, hmp_coord.measure_preimage (hB'.prod .of_discrete).nullMeasurableSet,
          Measure.prod_prod]
      have h2 : bernoulliMeasure A (Set.pi (↑S) t) =
          Measure.pi (fun _ : Fin m => unifMeasure A) C := by
        rw [← hmp_shift.measure_preimage hmeas_pi.nullMeasurableSet,
          hshift_pi, hmp_coord.measure_preimage (MeasurableSet.univ.prod .of_discrete).nullMeasurableSet,
          Measure.prod_prod, measure_univ, one_mul]
      have h3 : bernoulliMeasure A (((bipermutiveCA op)^[m]) ⁻¹' B) =
          bernoulliMeasure A B' := by
        rw [← hmp_shift.measure_preimage hmeas_E.nullMeasurableSet,
          hshift_E, hmp_coord.measure_preimage (hB'.prod .univ).nullMeasurableSet,
          Measure.prod_prod, measure_univ, mul_one]
      rw [h1, h2, h3, mul_comm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
  have hE_top : bernoulliMeasure A E ≠ ⊤ := measure_ne_top _ _
  set ν : Measure (ℤ → A) := (bernoulliMeasure A E)⁻¹ • (bernoulliMeasure A).restrict E
  have hν_eq : ν = bernoulliMeasure A := by
    refine Measure.eq_infinitePi (fun _ : ℤ => unifMeasure A) fun S t _ => ?_
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply (MeasurableSet.pi S.countable_toSet fun _ _ => .of_discrete),
      hindep S t, mul_comm (bernoulliMeasure A (Set.pi (↑S) t)), ← mul_assoc,
      ENNReal.inv_mul_cancel hE0 hE_top, one_mul,
      bernoulliMeasure, Measure.infinitePi_pi _ (fun _ _ => .of_discrete)]
  have hEval := congr_arg (fun m : Measure (ℤ → A) => m E) hν_eq
  simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hE_meas, Set.inter_self,
    ENNReal.inv_mul_cancel hE0 hE_top] at hEval
  exact hEval.symm

/-! #### Natural extension of `bipermutiveCA op`, canonical `ℤ^2`-action, and zero `ℤ^2`-entropy -/

/-- Recursive past rows reconstructed from `(row0, past0) ∈ (ℤ → A) × (ℕ → A)`. -/
noncomputable def natExtPastRow (op : A → A → A) (hop : IsQuasigroup op)
    (row0 : ℤ → A) (past0 : ℕ → A) : ℕ → (ℤ → A)
  | 0 => row0
  | k + 1 => bipermutiveCASolve op hop (natExtPastRow op hop row0 past0 k) (past0 k)

lemma measurable_natExtPastRow (op : A → A → A) (hop : IsQuasigroup op) (k : ℕ) :
    Measurable (fun p : (ℤ → A) × (ℕ → A) => natExtPastRow op hop p.1 p.2 k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    exact (measurable_bipermutiveCASolve op hop).comp
      (ih.prodMk ((measurable_pi_apply k).comp measurable_snd))

/-- Reconstructed two-sided orbit in `NaturalExtSpace (bipermutiveCA op)` from `(row0, past0)`. -/
noncomputable def natExtFromInit (op : A → A → A) (hop : IsQuasigroup op)
    (p : (ℤ → A) × (ℕ → A)) : NaturalExtSpace (bipermutiveCA op) :=
  ⟨fun t =>
    match t with
    | Int.ofNat k => (bipermutiveCA op)^[k] p.1
    | Int.negSucc k => natExtPastRow op hop p.1 p.2 (k + 1),
   by
    intro n
    cases n with
    | ofNat k =>
      change bipermutiveCA op ((bipermutiveCA op)^[k] p.1) = (bipermutiveCA op)^[k + 1] p.1
      exact (Function.iterate_succ_apply' (bipermutiveCA op) k p.1).symm
    | negSucc k =>
      cases k with
      | zero =>
        change bipermutiveCA op (natExtPastRow op hop p.1 p.2 1) = p.1
        exact bipermutiveCA_solve op hop p.1 (p.2 0)
      | succ k =>
        have hsucc : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
        change bipermutiveCA op (natExtPastRow op hop p.1 p.2 (k + 2)) = _
        rw [hsucc]
        exact bipermutiveCA_solve op hop (natExtPastRow op hop p.1 p.2 (k + 1)) (p.2 (k + 1))⟩

/-- Measurable equivalence `NaturalExtSpace (bipermutiveCA op) ≃ᵐ (ℤ → A) × (ℕ → A)`. -/
noncomputable def natExtEquiv (op : A → A → A) (hop : IsQuasigroup op) :
    NaturalExtSpace (bipermutiveCA op) ≃ᵐ (ℤ → A) × (ℕ → A) where
  toFun x := (x.1 0, fun k : ℕ => x.1 (Int.negSucc k) 0)
  invFun := natExtFromInit op hop
  left_inv x := by
    apply Subtype.ext
    funext t
    cases t with
    | ofNat k =>
      change (bipermutiveCA op)^[k] (x.1 0) = x.1 k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        simpa [Nat.cast_add, Nat.cast_one] using x.2 k
    | negSucc k =>
      change natExtPastRow op hop (x.1 0) (fun j => x.1 (Int.negSucc j) 0) (k + 1) =
        x.1 (Int.negSucc k)
      induction k with
      | zero =>
        change bipermutiveCASolve op hop (x.1 0) (x.1 (-1) 0) = x.1 (-1)
        have h0 : bipermutiveCA op (x.1 (-1)) = x.1 0 := by simpa using x.2 (-1)
        rw [← h0]
        exact bipermutiveCASolve_ca op hop (x.1 (-1))
      | succ k ih =>
        change bipermutiveCASolve op hop
          (natExtPastRow op hop (x.1 0) (fun j => x.1 (Int.negSucc j) 0) (k + 1))
          (x.1 (Int.negSucc (k + 1)) 0) = x.1 (Int.negSucc (k + 1))
        rw [ih]
        have hstep : bipermutiveCA op (x.1 (Int.negSucc (k + 1))) = x.1 (Int.negSucc k) := by
          have hsucc : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
          simpa [hsucc] using x.2 (Int.negSucc (k + 1))
        rw [← hstep]
        exact bipermutiveCASolve_ca op hop (x.1 (Int.negSucc (k + 1)))
  right_inv p := by
    refine Prod.ext rfl ?_
    funext k
    change (natExtPastRow op hop p.1 p.2 (k + 1)) 0 = p.2 k
    exact bipermutiveCASolve_zero op hop (natExtPastRow op hop p.1 p.2 k) (p.2 k)
  measurable_toFun :=
    ((measurable_pi_apply (0 : ℤ)).comp measurable_natExtVal).prodMk
      (Measurable.of_eval fun k : ℕ =>
        (measurable_pi_apply (0 : ℤ)).comp
          ((measurable_pi_apply (Int.negSucc k)).comp measurable_natExtVal))
  measurable_invFun := by
    refine measurable_natExtMk _ (Measurable.of_eval fun t : ℤ => ?_)
    cases t with
    | ofNat k => exact ((measurable_bipermutiveCA op).iterate k).comp measurable_fst
    | negSucc k => exact measurable_natExtPastRow op hop (k + 1)

/-- Invariant probability measure `μ̃` on `NaturalExtSpace (bipermutiveCA op)`. -/
noncomputable def natExtMeasure (op : A → A → A) (hop : IsQuasigroup op) :
    Measure (NaturalExtSpace (bipermutiveCA op)) :=
  ((bernoulliMeasure A).prod (Measure.infinitePi (fun _ : ℕ => unifMeasure A))).map
    (natExtEquiv op hop).symm

lemma natExtMeasure_isProbabilityMeasure (op : A → A → A) (hop : IsQuasigroup op)
    (hA : Nonempty A) :
    IsProbabilityMeasure (natExtMeasure op hop) := by
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  have : IsProbabilityMeasure (bernoulliMeasure A) := bernoulliMeasure_isProbabilityMeasure hA
  unfold natExtMeasure
  infer_instance

/-- Canonical time-shift automorphism `Φ̃` on `NaturalExtSpace Φ`. -/
def natExtPhi {X₀ : Type*} [MeasurableSpace X₀] (Φ : X₀ → X₀) :
    NaturalExtSpace Φ ≃ᵐ NaturalExtSpace Φ where
  toFun x := ⟨fun t => x.1 (t + 1), fun n => x.2 (n + 1)⟩
  invFun x := ⟨fun t => x.1 (t - 1), fun n => by
    have h := x.2 (n - 1)
    simpa [sub_add_cancel] using h⟩
  left_inv x := Subtype.ext (funext fun t => by simp)
  right_inv x := Subtype.ext (funext fun t => by simp)
  measurable_toFun := measurable_natExtMk _
    (Measurable.of_eval fun t => (measurable_pi_apply (t + 1)).comp measurable_natExtVal)
  measurable_invFun := measurable_natExtMk _
    (Measurable.of_eval fun t => (measurable_pi_apply (t - 1)).comp measurable_natExtVal)

/-- Canonical spatial-shift automorphism `σ̃` on `NaturalExtSpace (bipermutiveCA op)`. -/
def natExtShift (op : A → A → A) :
    NaturalExtSpace (bipermutiveCA op) ≃ᵐ NaturalExtSpace (bipermutiveCA op) where
  toFun x := ⟨fun t => leftShift (x.1 t), fun n => by
    have h := congr_fun (bipermutiveCA_comm_shift op) (x.1 n)
    simp only [Function.comp_apply] at h
    rw [h, x.2 n]⟩
  invFun x := ⟨fun t => intShiftEquiv (-1) (x.1 t), fun n => by
    have h := bipermutiveCA_iter_comm_shift op 1 (-1) (x.1 n)
    simp only [Function.iterate_one] at h
    rw [h, x.2 n]⟩
  left_inv x := Subtype.ext (funext fun t => funext fun j => by
    simp [leftShift, intShiftEquiv])
  right_inv x := Subtype.ext (funext fun t => funext fun j => by
    simp [leftShift, intShiftEquiv])
  measurable_toFun := measurable_natExtMk _
    (Measurable.of_eval fun t =>
      (intShiftEquiv (A := A) 1).measurable.comp
        ((measurable_pi_apply t).comp measurable_natExtVal))
  measurable_invFun := measurable_natExtMk _
    (Measurable.of_eval fun t =>
      (intShiftEquiv (A := A) (-1)).measurable.comp
        ((measurable_pi_apply t).comp measurable_natExtVal))

/-- Helper equivalence `A × (ℕ → A) ≃ᵐ (ℕ → A)` prepending an element at index `0`. -/
def natConsEquiv : A × (ℕ → A) ≃ᵐ (ℕ → A) where
  toFun p n := match n with | 0 => p.1 | k + 1 => p.2 k
  invFun f := (f 0, fun k => f (k + 1))
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv f := funext fun n => by cases n <;> rfl
  measurable_toFun := Measurable.of_eval fun n => by
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  measurable_invFun := (measurable_pi_apply 0).prodMk
    (Measurable.of_eval fun k => measurable_pi_apply (k + 1))

private lemma natConsEquiv_measurePreserving (hA : Nonempty A) :
    MeasurePreserving (natConsEquiv (A := A))
      ((unifMeasure A).prod (Measure.infinitePi (fun _ : ℕ => unifMeasure A)))
      (Measure.infinitePi (fun _ : ℕ => unifMeasure A)) := by
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  refine ⟨natConsEquiv.measurable, ?_⟩
  refine Measure.eq_infinitePi (fun _ : ℕ => unifMeasure A) fun s t _ => ?_
  rw [Measure.map_apply natConsEquiv.measurable
    (MeasurableSet.pi s.countable_toSet fun _ _ => .of_discrete)]
  let s' : Finset ℕ := (s.erase 0).preimage Nat.succ (fun a _ b _ h => Nat.succ.inj h)
  have hpre : natConsEquiv ⁻¹' Set.pi (↑s) t =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi (↑s') (fun k => t (k + 1)) := by
    ext ⟨a, f⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
      natConsEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h
      refine ⟨?_, fun k hk => ?_⟩
      · split_ifs with h0
        · exact h 0 h0
        · trivial
      · have hk' : k + 1 ∈ s := (Finset.mem_erase.mp (Finset.mem_preimage.mp hk)).2
        exact h (k + 1) hk'
    · rintro ⟨h0, hs'⟩ n hn
      cases n with
      | zero => simpa [hn] using h0
      | succ k =>
        exact hs' k (Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, hn⟩))
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ => .of_discrete)]
  have hprod_s' : ∏ k ∈ s', unifMeasure A (t (k + 1)) = ∏ n ∈ s.erase 0, unifMeasure A (t n) := by
    refine Finset.prod_nbij Nat.succ ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_preimage.mp hk
    · intro a _ b _ h; exact Nat.succ.inj h
    · intro n hn
      cases n with
      | zero => exact absurd rfl (Finset.mem_erase.mp hn).1
      | succ k => exact ⟨k, Finset.mem_preimage.mpr hn, rfl⟩
    · intro k _; rfl
  rw [hprod_s']
  split_ifs with h0
  · exact Finset.mul_prod_erase s (fun n => unifMeasure A (t n)) h0
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

/-- Time-shift `natExtPhi (bipermutiveCA op)` preserves `natExtMeasure op hop`. -/
theorem natExtPhi_measurePreserving (op : A → A → A) (hop : IsQuasigroup op) (hA : Nonempty A) :
    MeasurePreserving (natExtPhi (bipermutiveCA op))
      (natExtMeasure op hop) (natExtMeasure op hop) := by
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  have : IsProbabilityMeasure (bernoulliMeasure A) := bernoulliMeasure_isProbabilityMeasure hA
  set μinit : Measure ((ℤ → A) × (ℕ → A)) :=
    (bernoulliMeasure A).prod (Measure.infinitePi (fun _ : ℕ => unifMeasure A))
  let stepInit : (ℤ → A) × (ℕ → A) ≃ᵐ (ℤ → A) × (ℕ → A) :=
    ((bipermutiveCAEquiv op hop).prodCongr (.refl (ℕ → A))).trans <|
      (MeasurableEquiv.prodAssoc).trans
        ((MeasurableEquiv.refl (ℤ → A)).prodCongr natConsEquiv)
  have hconj : ∀ p : (ℤ → A) × (ℕ → A),
      natExtPhi (bipermutiveCA op) ((natExtEquiv op hop).symm p) =
        (natExtEquiv op hop).symm (stepInit p) := by
    intro p
    apply (natExtEquiv op hop).injective
    rw [MeasurableEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · change ((natExtFromInit op hop p).1 (0 + 1)) = bipermutiveCA op p.1
      rfl
    · funext k
      cases k with
      | zero =>
        change (natExtFromInit op hop p).1 (Int.negSucc 0 + 1) 0 = p.1 0
        have h0 : Int.negSucc 0 + 1 = 0 := by omega
        rw [h0]
        rfl
      | succ k =>
        have hsucc : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
        change (natExtFromInit op hop p).1 (Int.negSucc (k + 1) + 1) 0 = p.2 k
        rw [hsucc]
        exact bipermutiveCASolve_zero op hop (natExtPastRow op hop p.1 p.2 k) (p.2 k)
  have hmp_step : MeasurePreserving stepInit μinit μinit := by
    have h1 := (bipermutiveCAEquiv_measurePreserving op hop hA).prod
      (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => unifMeasure A))
    have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℤ → A) (β := A) (γ := ℕ → A))
        (((bernoulliMeasure A).prod (unifMeasure A)).prod
          (Measure.infinitePi fun _ : ℕ => unifMeasure A))
        ((bernoulliMeasure A).prod
          ((unifMeasure A).prod (Measure.infinitePi fun _ : ℕ => unifMeasure A))) :=
      MeasureTheory.measurePreserving_prodAssoc _ _ _
    have h3 := (MeasurePreserving.id (bernoulliMeasure A)).prod (natConsEquiv_measurePreserving hA)
    exact h3.comp (h2.comp h1)
  refine ⟨(natExtPhi (bipermutiveCA op)).measurable, ?_⟩
  calc (natExtMeasure op hop).map (natExtPhi (bipermutiveCA op))
      = (μinit.map (natExtEquiv op hop).symm).map (natExtPhi (bipermutiveCA op)) := rfl
    _ = μinit.map (natExtPhi (bipermutiveCA op) ∘ (natExtEquiv op hop).symm) :=
          Measure.map_map (natExtPhi (bipermutiveCA op)).measurable
            (natExtEquiv op hop).symm.measurable
    _ = μinit.map ((natExtEquiv op hop).symm ∘ stepInit) := by
          congr 1; funext p; exact hconj p
    _ = (μinit.map stepInit).map (natExtEquiv op hop).symm :=
          (Measure.map_map (natExtEquiv op hop).symm.measurable stepInit.measurable).symm
    _ = natExtMeasure op hop := by rw [hmp_step.map_eq]; rfl

/-- Projection `x ↦ x.1 0` is measure-preserving from `natExtMeasure op hop` to `bernoulliMeasure A`. -/
theorem natExtProj0_measurePreserving (op : A → A → A) (hop : IsQuasigroup op) (hA : Nonempty A) :
    MeasurePreserving (fun x : NaturalExtSpace (bipermutiveCA op) => x.1 0)
      (natExtMeasure op hop) (bernoulliMeasure A) := by
  have : IsProbabilityMeasure (unifMeasure A) := unifMeasure_isProbabilityMeasure hA
  have : IsProbabilityMeasure (bernoulliMeasure A) := bernoulliMeasure_isProbabilityMeasure hA
  have hmeas : Measurable (fun x : NaturalExtSpace (bipermutiveCA op) => x.1 0) :=
    (measurable_pi_apply (0 : ℤ)).comp measurable_natExtVal
  refine ⟨hmeas, ?_⟩
  rw [natExtMeasure, Measure.map_map hmeas (natExtEquiv op hop).symm.measurable]
  have hcomp : (fun x : NaturalExtSpace (bipermutiveCA op) => x.1 0) ∘
      (natExtEquiv op hop).symm = Prod.fst := by
    funext p; rfl
  rw [hcomp]
  exact (measurePreserving_prod_fst (bernoulliMeasure A) _).map_eq

/-- Spatial shift `natExtShift op` preserves `natExtMeasure op hop`. -/
theorem natExtShift_measurePreserving (op : A → A → A) (hop : IsQuasigroup op) (hA : Nonempty A) :
    MeasurePreserving (natExtShift op) (natExtMeasure op hop) (natExtMeasure op hop) := by
  have : IsProbabilityMeasure (natExtMeasure op hop) :=
    natExtMeasure_isProbabilityMeasure op hop hA
  refine ⟨(natExtShift op).measurable, ?_⟩
  let C : Set (Set (NaturalExtSpace (bipermutiveCA op))) :=
    {S | ∃ (m : ℕ) (E : Set (ℤ → A)), MeasurableSet E ∧
      S = (fun x : NaturalExtSpace (bipermutiveCA op) => x.1 (-(m : ℤ))) ⁻¹' E}
  have hgen : (inferInstance : MeasurableSpace (NaturalExtSpace (bipermutiveCA op))) =
      MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change MeasurableSpace.comap Subtype.val
        (⨆ t : ℤ, MeasurableSpace.comap (Function.eval t) _) ≤ _
      rw [MeasurableSpace.comap_iSup]
      simp only [MeasurableSpace.comap_comp]
      refine iSup_le fun t => ?_
      cases t with
      | ofNat k =>
        rintro _ ⟨E, hE, rfl⟩
        have heq : (Function.eval (Int.ofNat k) ∘ Subtype.val) ⁻¹' E =
            (fun x : NaturalExtSpace (bipermutiveCA op) => x.1 (-(0 : ℕ) : ℤ)) ⁻¹'
              (((bipermutiveCA op)^[k]) ⁻¹' E) := by
          ext x
          have hx : x.1 (Int.ofNat k) = (bipermutiveCA op)^[k] (x.1 0) := by
            induction k with
            | zero => rfl
            | succ k ih =>
              rw [Function.iterate_succ_apply', ← ih]
              have hstep : ((k : ℕ) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
              have hx2 := x.2 (k : ℤ)
              rw [hstep] at hx2
              exact hx2.symm
          simp only [Set.mem_preimage, Function.comp_apply, Function.eval, hx,
            Nat.cast_zero, neg_zero]
          rfl
        rw [heq]
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨0, ((bipermutiveCA op)^[k]) ⁻¹' E, ((measurable_bipermutiveCA op).iterate k) hE, rfl⟩
      | negSucc k =>
        rintro _ ⟨E, hE, rfl⟩
        have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨k + 1, E, hE, by
            ext x
            simp only [Set.mem_preimage, Function.comp_apply, Function.eval, hneg]
            rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨m, E, hE, rfl⟩
      exact ((measurable_pi_apply (-(m : ℤ))).comp measurable_natExtVal) hE
  have hpi : IsPiSystem C := by
    rintro _ ⟨m₁, E₁, hE₁, rfl⟩ _ ⟨m₂, E₂, hE₂, rfl⟩ _
    have hproj : ∀ (k d : ℕ) (x : NaturalExtSpace (bipermutiveCA op)),
        x.1 (-(k : ℤ)) = (bipermutiveCA op)^[d] (x.1 (-((k + d : ℕ) : ℤ))) := by
      intro k d x
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : -((k + (d + 1) : ℕ) : ℤ) + 1 = -((k + d : ℕ) : ℤ) := by omega
        rw [Function.iterate_succ_apply, x.2, hstep]
        exact ih
    let m : ℕ := max m₁ m₂
    have h1 : m₁ + (m - m₁) = m := Nat.add_sub_of_le (le_max_left m₁ m₂)
    have h2 : m₂ + (m - m₂) = m := Nat.add_sub_of_le (le_max_right m₁ m₂)
    refine ⟨m, (((bipermutiveCA op)^[m - m₁]) ⁻¹' E₁) ∩ (((bipermutiveCA op)^[m - m₂]) ⁻¹' E₂),
      (((measurable_bipermutiveCA op).iterate _) hE₁).inter
        (((measurable_bipermutiveCA op).iterate _) hE₂), ?_⟩
    ext x
    have hx1 : x.1 (-(m₁ : ℤ)) = (bipermutiveCA op)^[m - m₁] (x.1 (-(m : ℤ))) := by
      simpa [h1] using hproj m₁ (m - m₁) x
    have hx2 : x.1 (-(m₂ : ℤ)) = (bipermutiveCA op)^[m - m₂] (x.1 (-(m : ℤ))) := by
      simpa [h2] using hproj m₂ (m - m₂) x
    simp [hx1, hx2]
  have hproj_mp : ∀ m : ℕ,
      MeasurePreserving (fun x : NaturalExtSpace (bipermutiveCA op) => x.1 (-(m : ℤ)))
        (natExtMeasure op hop) (bernoulliMeasure A) := by
    intro m
    have hphi_symm : MeasurePreserving (natExtPhi (bipermutiveCA op)).symm
        (natExtMeasure op hop) (natExtMeasure op hop) :=
      (natExtPhi_measurePreserving op hop hA).symm
    have hiter : MeasurePreserving ((natExtPhi (bipermutiveCA op)).symm^[m])
        (natExtMeasure op hop) (natExtMeasure op hop) :=
      hphi_symm.iterate m
    have hcomp : (fun x : NaturalExtSpace (bipermutiveCA op) => x.1 (-(m : ℤ))) =
        (fun x : NaturalExtSpace (bipermutiveCA op) => x.1 0) ∘
          ((natExtPhi (bipermutiveCA op)).symm^[m]) := by
      funext x
      have hgen_iter : ∀ (k : ℕ) (t : ℤ),
          (((natExtPhi (bipermutiveCA op)).symm^[k]) x).1 t = x.1 (t - k) := by
        intro k
        induction k with
        | zero => intro t; simp
        | succ k ih =>
          intro t
          rw [Function.iterate_succ_apply']
          change (((natExtPhi (bipermutiveCA op)).symm^[k]) x).1 (t - 1) = x.1 (t - (k + 1 : ℕ))
          rw [ih (t - 1)]
          rw [show t - 1 - (k : ℤ) = t - ((k + 1 : ℕ) : ℤ) by omega]
      simpa using (hgen_iter m 0).symm
    rw [hcomp]
    exact (natExtProj0_measurePreserving op hop hA).comp hiter
  refine ext_of_generate_finite C hgen hpi ?_ (by simp)
  rintro _ ⟨m, E, hE, rfl⟩
  have hmeas_m : Measurable (fun x : NaturalExtSpace (bipermutiveCA op) => x.1 (-(m : ℤ))) :=
    (measurable_pi_apply (-(m : ℤ))).comp measurable_natExtVal
  have hleft_meas : Measurable (leftShift (A := A)) := (intShiftEquiv (A := A) 1).measurable
  rw [Measure.map_apply (natExtShift op).measurable (hmeas_m hE)]
  have hpre : (natExtShift op) ⁻¹' ((fun x : NaturalExtSpace (bipermutiveCA op) => x.1 (-(m : ℤ))) ⁻¹' E) =
      (fun x : NaturalExtSpace (bipermutiveCA op) => x.1 (-(m : ℤ))) ⁻¹' (leftShift ⁻¹' E) := rfl
  rw [hpre]
  calc natExtMeasure op hop ((fun x : NaturalExtSpace (bipermutiveCA op) => x.1 (-(m : ℤ))) ⁻¹' (leftShift ⁻¹' E))
      = bernoulliMeasure A (leftShift ⁻¹' E) :=
        (hproj_mp m).measure_preimage (hleft_meas hE).nullMeasurableSet
    _ = bernoulliMeasure A E :=
        (leftShift_measurePreserving hA).measure_preimage hE.nullMeasurableSet
    _ = natExtMeasure op hop ((fun x : NaturalExtSpace (bipermutiveCA op) => x.1 (-(m : ℤ))) ⁻¹' E) :=
        ((hproj_mp m).measure_preimage hE.nullMeasurableSet).symm

/-- Natural number power `T^n` as a `MeasurableEquiv`. -/
def iterateMeasEquiv {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) : ℕ → X ≃ᵐ X
  | 0 => MeasurableEquiv.refl X
  | n + 1 => (iterateMeasEquiv T n).trans T

lemma iterateMeasEquiv_toEquiv {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ) :
    (iterateMeasEquiv T n).toEquiv = T.toEquiv ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    change T ((iterateMeasEquiv T n).toEquiv x) = (T.toEquiv ^ (n + 1)) x
    rw [ih, pow_succ']
    rfl

lemma iterateMeasEquiv_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (n : ℕ) :
    MeasurePreserving (iterateMeasEquiv T n) μ μ := by
  induction n with
  | zero => exact MeasurePreserving.id μ
  | succ n ih => exact hT.comp ih

/-- Integer power `T^n` (`n : ℤ`) as a `MeasurableEquiv`. -/
def zpowMeasEquiv {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) : ℤ → X ≃ᵐ X
  | Int.ofNat n => iterateMeasEquiv T n
  | Int.negSucc n => iterateMeasEquiv T.symm (n + 1)

lemma zpowMeasEquiv_toEquiv {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℤ) :
    (zpowMeasEquiv T n).toEquiv = T.toEquiv ^ n := by
  cases n with
  | ofNat k => exact iterateMeasEquiv_toEquiv T k
  | negSucc k =>
    change (iterateMeasEquiv T.symm (k + 1)).toEquiv = T.toEquiv ^ Int.negSucc k
    rw [iterateMeasEquiv_toEquiv, zpow_negSucc]
    have hinv : T.symm.toEquiv = T.toEquiv⁻¹ := rfl
    rw [hinv, inv_pow]

lemma zpowMeasEquiv_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (n : ℤ) :
    MeasurePreserving (zpowMeasEquiv T n) μ μ := by
  cases n with
  | ofNat k => exact iterateMeasEquiv_measurePreserving hT k
  | negSucc k => exact iterateMeasEquiv_measurePreserving hT.symm (k + 1)

/-- Canonical `ℤ^2`-action `(v₀, v₁) ↦ σ̃^{v₀} ∘ Φ̃^{v₁}` on `NaturalExtSpace (bipermutiveCA op)`. -/
noncomputable def natExtAction (op : A → A → A) (hop : IsQuasigroup op) (hA : Nonempty A) :
    AbelianMPS (Multiplicative (Fin 2 → ℤ)) (NaturalExtSpace (bipermutiveCA op))
      (natExtMeasure op hop) where
  act g :=
    let v := Multiplicative.toAdd g
    (zpowMeasEquiv (natExtPhi (bipermutiveCA op)) (v 1)).trans
      (zpowMeasEquiv (natExtShift op) (v 0))
  act_one x := by
    simp [zpowMeasEquiv, iterateMeasEquiv]
  act_mul g h x := by
    have hcomm : Commute (natExtShift op).toEquiv (natExtPhi (bipermutiveCA op)).toEquiv := by
      ext y; apply Subtype.ext; funext t; funext j; rfl
    change ((zpowMeasEquiv (natExtShift op) (Multiplicative.toAdd (g * h) 0)).toEquiv *
      (zpowMeasEquiv (natExtPhi (bipermutiveCA op)) (Multiplicative.toAdd (g * h) 1)).toEquiv) x =
      ((zpowMeasEquiv (natExtShift op) (Multiplicative.toAdd g 0)).toEquiv *
        (zpowMeasEquiv (natExtPhi (bipermutiveCA op)) (Multiplicative.toAdd g 1)).toEquiv *
        ((zpowMeasEquiv (natExtShift op) (Multiplicative.toAdd h 0)).toEquiv *
          (zpowMeasEquiv (natExtPhi (bipermutiveCA op)) (Multiplicative.toAdd h 1)).toEquiv)) x
    rw [zpowMeasEquiv_toEquiv, zpowMeasEquiv_toEquiv, zpowMeasEquiv_toEquiv,
      zpowMeasEquiv_toEquiv, zpowMeasEquiv_toEquiv, zpowMeasEquiv_toEquiv]
    simp only [toAdd_mul, Pi.add_apply, zpow_add]
    have hc : (natExtPhi (bipermutiveCA op)).toEquiv ^ Multiplicative.toAdd g 1 *
        (natExtShift op).toEquiv ^ Multiplicative.toAdd h 0 =
        (natExtShift op).toEquiv ^ Multiplicative.toAdd h 0 *
          (natExtPhi (bipermutiveCA op)).toEquiv ^ Multiplicative.toAdd g 1 :=
      (hcomm.zpow_zpow _ _).symm
    congr 1
    calc (natExtShift op).toEquiv ^ Multiplicative.toAdd g 0 *
          (natExtShift op).toEquiv ^ Multiplicative.toAdd h 0 *
          ((natExtPhi (bipermutiveCA op)).toEquiv ^ Multiplicative.toAdd g 1 *
            (natExtPhi (bipermutiveCA op)).toEquiv ^ Multiplicative.toAdd h 1)
        = (natExtShift op).toEquiv ^ Multiplicative.toAdd g 0 *
          ((natExtShift op).toEquiv ^ Multiplicative.toAdd h 0 *
            (natExtPhi (bipermutiveCA op)).toEquiv ^ Multiplicative.toAdd g 1) *
          (natExtPhi (bipermutiveCA op)).toEquiv ^ Multiplicative.toAdd h 1 := by group
      _ = (natExtShift op).toEquiv ^ Multiplicative.toAdd g 0 *
          ((natExtPhi (bipermutiveCA op)).toEquiv ^ Multiplicative.toAdd g 1 *
            (natExtShift op).toEquiv ^ Multiplicative.toAdd h 0) *
          (natExtPhi (bipermutiveCA op)).toEquiv ^ Multiplicative.toAdd h 1 := by rw [← hc]
      _ = _ := by group
  mp g :=
    (zpowMeasEquiv_measurePreserving (natExtShift_measurePreserving op hop hA) _).comp
      (zpowMeasEquiv_measurePreserving (natExtPhi_measurePreserving op hop hA) _)

lemma natExtAction_apply (op : A → A → A) (hop : IsQuasigroup op) (hA : Nonempty A)
    (v : Fin 2 → ℤ) (x : NaturalExtSpace (bipermutiveCA op)) (t j : ℤ) :
    ((natExtAction op hop hA).act (Multiplicative.ofAdd v) x).1 t j =
      x.1 (t + v 1) (j + v 0) := by
  have hphi_pos : ∀ (n : ℕ) (y : NaturalExtSpace (bipermutiveCA op)) (s k : ℤ),
      (iterateMeasEquiv (natExtPhi (bipermutiveCA op)) n y).1 s k = y.1 (s + n) k := by
    intro n
    induction n with
    | zero => intro y s k; simp [iterateMeasEquiv]
    | succ n ih =>
      intro y s k
      change (iterateMeasEquiv (natExtPhi (bipermutiveCA op)) n y).1 (s + 1) k = _
      rw [ih y (s + 1) k, show s + 1 + (n : ℤ) = s + ((n + 1 : ℕ) : ℤ) by omega]
  have hphi_neg : ∀ (m : ℕ) (y : NaturalExtSpace (bipermutiveCA op)) (s k : ℤ),
      (iterateMeasEquiv (natExtPhi (bipermutiveCA op)).symm m y).1 s k = y.1 (s - m) k := by
    intro m
    induction m with
    | zero => intro y s k; simp [iterateMeasEquiv]
    | succ m ih =>
      intro y s k
      change (iterateMeasEquiv (natExtPhi (bipermutiveCA op)).symm m y).1 (s - 1) k = _
      rw [ih y (s - 1) k, show s - 1 - (m : ℤ) = s - ((m + 1 : ℕ) : ℤ) by omega]
  have hphi : ∀ (a : ℤ) (y : NaturalExtSpace (bipermutiveCA op)) (s k : ℤ),
      (zpowMeasEquiv (natExtPhi (bipermutiveCA op)) a y).1 s k = y.1 (s + a) k := by
    intro a y s k
    cases a with
    | ofNat n => exact hphi_pos n y s k
    | negSucc n =>
      change (iterateMeasEquiv (natExtPhi (bipermutiveCA op)).symm (n + 1) y).1 s k = _
      rw [hphi_neg (n + 1) y s k, show s - ((n + 1 : ℕ) : ℤ) = s + Int.negSucc n by omega]
  have hshift_pos : ∀ (n : ℕ) (y : NaturalExtSpace (bipermutiveCA op)) (s k : ℤ),
      (iterateMeasEquiv (natExtShift op) n y).1 s k = y.1 s (k + n) := by
    intro n
    induction n with
    | zero => intro y s k; simp [iterateMeasEquiv]
    | succ n ih =>
      intro y s k
      change (iterateMeasEquiv (natExtShift op) n y).1 s (k + 1) = _
      rw [ih y s (k + 1), show k + 1 + (n : ℤ) = k + ((n + 1 : ℕ) : ℤ) by omega]
  have hshift_neg : ∀ (m : ℕ) (y : NaturalExtSpace (bipermutiveCA op)) (s k : ℤ),
      (iterateMeasEquiv (natExtShift op).symm m y).1 s k = y.1 s (k - m) := by
    intro m
    induction m with
    | zero => intro y s k; simp [iterateMeasEquiv]
    | succ m ih =>
      intro y s k
      change (iterateMeasEquiv (natExtShift op).symm m y).1 s (k + -1) = _
      rw [ih y s (k + -1), show k + -1 - (m : ℤ) = k - ((m + 1 : ℕ) : ℤ) by omega]
  have hshift : ∀ (a : ℤ) (y : NaturalExtSpace (bipermutiveCA op)) (s k : ℤ),
      (zpowMeasEquiv (natExtShift op) a y).1 s k = y.1 s (k + a) := by
    intro a y s k
    cases a with
    | ofNat n => exact hshift_pos n y s k
    | negSucc n =>
      change (iterateMeasEquiv (natExtShift op).symm (n + 1) y).1 s k = _
      rw [hshift_neg (n + 1) y s k, show k - ((n + 1 : ℕ) : ℤ) = k + Int.negSucc n by omega]
  change (zpowMeasEquiv (natExtShift op) (v 0)
    (zpowMeasEquiv (natExtPhi (bipermutiveCA op)) (v 1) x)).1 t j = x.1 (t + v 1) (j + v 0)
  rw [hshift, hphi]

/-- Zero-coordinate generating partition `P₀(x) = x(0, 0)` on `NaturalExtSpace (bipermutiveCA op)`. -/
def natExtPartition0 (op : A → A → A) (x : NaturalExtSpace (bipermutiveCA op)) : A :=
  x.1 0 0

/-- `natExtPartition0` generates the σ-algebra of `NaturalExtSpace (bipermutiveCA op)` under `natExtAction`. -/
theorem natExtPartition0_generates (op : A → A → A) (hop : IsQuasigroup op) (hA : Nonempty A) :
    (⨆ g : Multiplicative (Fin 2 → ℤ),
      MeasurableSpace.comap (fun x => natExtPartition0 op ((natExtAction op hop hA).act g x)) ⊤) =
      (inferInstance : MeasurableSpace (NaturalExtSpace (bipermutiveCA op))) := by
  apply le_antisymm
  · refine iSup_le fun g => ?_
    have hm : Measurable (fun x => natExtPartition0 op ((natExtAction op hop hA).act g x)) :=
      ((measurable_pi_apply (0 : ℤ)).comp
        ((measurable_pi_apply (0 : ℤ)).comp measurable_natExtVal)).comp
        ((natExtAction op hop hA).act g).measurable
    rintro _ ⟨S, _, rfl⟩
    exact hm .of_discrete
  · change MeasurableSpace.comap Subtype.val (⨆ t : ℤ, MeasurableSpace.comap (Function.eval t)
      (⨆ j : ℤ, MeasurableSpace.comap (Function.eval j) _)) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun t => ?_
    rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    refine iSup_le fun j => ?_
    refine le_iSup_of_le (Multiplicative.ofAdd ![j, t]) ?_
    rintro _ ⟨S, _, rfl⟩
    refine ⟨S, trivial, ?_⟩
    ext x
    simp only [Set.mem_preimage, natExtPartition0,
      natExtAction_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
    rfl

/-! #### Shannon entropy upper bound via Jensen and zero `ℤ^2`-entropy of `natExtAction` -/

private lemma shannonEntropy_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] (P : X → ι) :
    0 ≤ shannonEntropy μ P := by
  refine Finset.sum_nonneg fun i _ => ?_
  refine Real.negMulLog_nonneg measureReal_nonneg ?_
  calc μ.real (P ⁻¹' {i}) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp

lemma shannonEntropy_le_log_card_of_support {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : X → ι) (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i}))
    (S : Finset ι) (hS : S.Nonempty) (hsupp : ∀ i : ι, i ∉ S → μ.real (P ⁻¹' {i}) = 0) :
    shannonEntropy μ P ≤ Real.log (S.card : ℝ) := by
  have hsum_all : ∑ i : ι, μ.real (P ⁻¹' {i}) = 1 := by
    have hunion : (⋃ i ∈ (Finset.univ : Finset ι), P ⁻¹' {i}) = Set.univ := by
      ext x; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι) (fun i => P ⁻¹' {i}) :=
      fun a _ b _ hab => (Set.disjoint_singleton.mpr hab).preimage P
    have hμ_sum : ∑ i : ι, μ (P ⁻¹' {i}) = 1 := by
      rw [← measure_biUnion_finset hdisj (fun i _ => hP i), hunion, measure_univ]
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top μ _), hμ_sum, ENNReal.toReal_one]
  have hsum_S : ∑ i ∈ S, μ.real (P ⁻¹' {i}) = 1 := by
    rw [← hsum_all]
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hsupp i hi)
  have hH_S : shannonEntropy μ P = ∑ i ∈ S, Real.negMulLog (μ.real (P ⁻¹' {i})) := by
    unfold shannonEntropy
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    rw [hsupp i hi, Real.negMulLog_zero]
  rw [hH_S]
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hjensen := Real.convexOn_mul_log.map_sum_le
    (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := fun i => μ.real (P ⁻¹' {i}))
    (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by simp [hcard_pos.ne'])
    (fun _ _ => measureReal_nonneg)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum_S, mul_one, Real.log_inv] at hjensen
  have hmul : -Real.log (S.card : ℝ) ≤ ∑ i ∈ S, μ.real (P ⁻¹' {i}) * Real.log (μ.real (P ⁻¹' {i})) := by
    have := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at this
    exact this
  have hneg : ∑ i ∈ S, Real.negMulLog (μ.real (P ⁻¹' {i})) =
      -(∑ i ∈ S, μ.real (P ⁻¹' {i}) * Real.log (μ.real (P ⁻¹' {i}))) := by
    simp [Real.negMulLog_eq_neg, Finset.sum_neg_distrib]
  linarith

/-- **Zero `ℤ^2`-entropy of the bipermutive quasigroup CA natural extension**:
the generating partition `natExtPartition0` has `dynEntropyZr = 0`. -/
theorem bipermutiveCA_zero_Z2_entropy [DecidableEq A] (op : A → A → A) (hop : IsQuasigroup op)
    (hcard : 2 ≤ Fintype.card A) :
    dynEntropyZr (natExtAction op hop (Fintype.card_pos_iff.mp (by omega)))
      (natExtPartition0 op) = 0 := by
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have : IsProbabilityMeasure (natExtMeasure op hop) :=
    natExtMeasure_isProbabilityMeasure op hop hA
  unfold dynEntropyZr
  suffices htend : Tendsto (fun N : ℕ =>
      let B := (lexFolnerBox 1 N).image Multiplicative.ofAdd
      if B.card = 0 then (0 : ℝ)
      else shannonEntropy (natExtMeasure op hop)
        (partitionJoin (natExtAction op hop hA) B (natExtPartition0 op)) / (B.card : ℝ))
      atTop (nhds 0) by
    exact htend.limsup_eq
  have hupper : Tendsto (fun N : ℕ => (2 * Real.log (Fintype.card A : ℝ)) / (N : ℝ))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Eventually.of_forall fun N => ?_
    dsimp only
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (shannonEntropy_nonneg _ _) (Nat.cast_nonneg _)
  · refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    dsimp only
    set B := (lexFolnerBox 1 N).image Multiplicative.ofAdd
    have hBcard : B.card = (2 * N + 1) * N := by
      rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective,
        lexFolnerBox, Fintype.card_piFinset, Fin.prod_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.zero_ne_one, ↓reduceIte,
        Int.card_Icc, Int.card_Ico]
      have h1 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      have h2 : ((N : ℤ) - 0).toNat = N := by omega
      rw [h1, h2]
    have hBne0 : B.card ≠ 0 := by rw [hBcard]; positivity
    simp only [hBne0, ↓reduceIte]
    let W : Finset ℤ := Finset.Icc (-(N : ℤ)) (2 * (N : ℤ))
    let a₀ : A := Classical.arbitrary A
    let reconstruct : (W → A) → (B → A) := fun u s =>
      let v := Multiplicative.toAdd s.1
      evalCA op (fun k => if hk : k ∈ W then u ⟨k, hk⟩ else a₀) (v 1).toNat (v 0)
    let rowSlice : NaturalExtSpace (bipermutiveCA op) → (W → A) := fun x k => x.1 0 k.1
    have hfactor : partitionJoin (natExtAction op hop hA) B (natExtPartition0 op) =
        reconstruct ∘ rowSlice := by
      funext x ⟨s, hs⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
      have hv0 : -(N : ℤ) ≤ v 0 ∧ v 0 ≤ (N : ℤ) := by
        simpa [lexFolnerBox] using (Fintype.mem_piFinset.mp hv) 0
      have hv1 : (0 : ℤ) ≤ v 1 ∧ v 1 < (N : ℤ) := by
        simpa [lexFolnerBox] using (Fintype.mem_piFinset.mp hv) 1
      simp only [partitionJoin, natExtPartition0, Function.comp_apply, reconstruct, rowSlice,
        toAdd_ofAdd]
      have hcongr : evalCA op (fun k => if hk : k ∈ W then x.1 0 k else a₀) (v 1).toNat (v 0) =
          evalCA op (x.1 0) (v 1).toNat (v 0) := by
        refine evalCA_congr op _ _ (v 1).toNat (v 0) fun k hk1 hk2 => ?_
        have hkW : k ∈ W := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp [hkW]
      rw [hcongr, evalCA_eq_natExt]
      have hv1_eq : ((v 1).toNat : ℤ) = v 1 := by omega
      rw [hv1_eq, natExtAction_apply, zero_add, zero_add]
    let S : Finset (B → A) := Finset.univ.image reconstruct
    have hS_ne : S.Nonempty := Finset.univ_nonempty.image reconstruct
    have hS_card : S.card ≤ (Fintype.card A) ^ (3 * N + 1) := by
      calc S.card ≤ Fintype.card (W → A) := Finset.card_image_le
        _ = (Fintype.card A) ^ W.card := by simp
        _ = (Fintype.card A) ^ (3 * N + 1) := by
              congr 1
              simp only [W, Int.card_Icc]
              omega
    have hsupp : ∀ f : B → A, f ∉ S →
        (natExtMeasure op hop).real
          (partitionJoin (natExtAction op hop hA) B (natExtPartition0 op) ⁻¹' {f}) = 0 := by
      intro f hf
      have hempty : partitionJoin (natExtAction op hop hA) B (natExtPartition0 op) ⁻¹' {f} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          hfactor, Function.comp_apply]
        intro hfx
        exact hf (Finset.mem_image.mpr ⟨rowSlice x, Finset.mem_univ _, hfx⟩)
      rw [hempty, measureReal_empty]
    have hmeas_join : ∀ f : B → A, MeasurableSet
        (partitionJoin (natExtAction op hop hA) B (natExtPartition0 op) ⁻¹' {f}) := by
      intro f
      have hm : Measurable (partitionJoin (natExtAction op hop hA) B (natExtPartition0 op)) :=
        Measurable.of_eval fun s =>
          ((measurable_pi_apply (0 : ℤ)).comp
            ((measurable_pi_apply (0 : ℤ)).comp measurable_natExtVal)).comp
            ((natExtAction op hop hA).act s.1).measurable
      exact hm .of_discrete
    have hH_le : shannonEntropy (natExtMeasure op hop)
        (partitionJoin (natExtAction op hop hA) B (natExtPartition0 op)) ≤
        (3 * N + 1 : ℝ) * Real.log (Fintype.card A : ℝ) := by
      calc shannonEntropy (natExtMeasure op hop)
            (partitionJoin (natExtAction op hop hA) B (natExtPartition0 op))
          ≤ Real.log (S.card : ℝ) :=
            shannonEntropy_le_log_card_of_support _ _ hmeas_join S hS_ne hsupp
        _ ≤ Real.log (((Fintype.card A) ^ (3 * N + 1) : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hS_ne.card_pos) (Nat.cast_le.mpr hS_card)
        _ = (3 * N + 1 : ℝ) * Real.log (Fintype.card A : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow]
            push_cast
            rfl
    have hlog_nonneg : 0 ≤ Real.log (Fintype.card A : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card A))
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2N1_pos : (0 : ℝ) < (2 * (N : ℝ) + 1) := by positivity
    calc shannonEntropy (natExtMeasure op hop)
          (partitionJoin (natExtAction op hop hA) B (natExtPartition0 op)) / (B.card : ℝ)
        ≤ ((3 * (N : ℝ) + 1) * Real.log (Fintype.card A : ℝ)) /
            ((2 * (N : ℝ) + 1) * (N : ℝ)) := by
          rw [hBcard]
          push_cast
          exact div_le_div_of_nonneg_right hH_le (by positivity)
      _ ≤ (2 * Real.log (Fintype.card A : ℝ)) / (N : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hN_pos]
          have hlin : (3 * (N : ℝ) + 1) ≤ 2 * (2 * (N : ℝ) + 1) := by linarith [hN_pos]
          have hmul1 : (3 * (N : ℝ) + 1) * Real.log (Fintype.card A : ℝ) ≤
              2 * (2 * (N : ℝ) + 1) * Real.log (Fintype.card A : ℝ) :=
            mul_le_mul_of_nonneg_right hlin hlog_nonneg
          nlinarith

end BipermutiveCA

/-! ### Part 3: General Natural Extension Filtration Builder (for Theorem 4(a)) -/

section NaturalExtensionFiltration

/-- Tail σ-algebra `T(Φ) = ⋂_{m ∈ ℕ} Φ^{-m} B₀` of an endomorphism `Φ : X₀ → X₀`. -/
def endoTailSigma {X₀ : Type*} [mX₀ : MeasurableSpace X₀] (Φ : X₀ → X₀) : MeasurableSpace X₀ :=
  ⨅ m : ℕ, MeasurableSpace.comap (Φ^[m]) mX₀

lemma endoTailSigma_le {X₀ : Type*} [mX₀ : MeasurableSpace X₀] (Φ : X₀ → X₀) :
    endoTailSigma Φ ≤ mX₀ := by
  have h0 : endoTailSigma Φ ≤ MeasurableSpace.comap (Φ^[0]) mX₀ :=
    iInf_le (fun n : ℕ => MeasurableSpace.comap (Φ^[n]) mX₀) 0
  intro s hs
  rcases h0 s hs with ⟨t, ht, rfl⟩
  exact ht

/-- Coordinate projection `π_r((x_n)) = x_r` on `NaturalExtSpace Φ`. -/
def natExtProj {X₀ : Type*} {Φ : X₀ → X₀} (r : ℤ) (x : NaturalExtSpace Φ) : X₀ :=
  x.1 r

lemma measurable_natExtProj {X₀ : Type*} [MeasurableSpace X₀] {Φ : X₀ → X₀} (r : ℤ) :
    Measurable (natExtProj (Φ := Φ) r) :=
  (measurable_pi_apply r).comp measurable_natExtVal

/-- Coordinatewise lift `h̃` of an automorphism `h : X₀ ≃ᵐ X₀` commuting with `Φ`. -/
def natExtLiftAut {X₀ : Type*} [MeasurableSpace X₀] {Φ : X₀ → X₀}
    (h : X₀ ≃ᵐ X₀) (hcomm : ∀ x : X₀, Φ (h x) = h (Φ x)) :
    NaturalExtSpace Φ ≃ᵐ NaturalExtSpace Φ where
  toFun x := ⟨fun n => h (x.1 n), fun n => by rw [hcomm, x.2 n]⟩
  invFun x := ⟨fun n => h.symm (x.1 n), fun n => by
    apply h.injective
    rw [← hcomm, h.apply_symm_apply, h.apply_symm_apply, x.2 n]⟩
  left_inv x := Subtype.ext (funext fun n => h.symm_apply_apply (x.1 n))
  right_inv x := Subtype.ext (funext fun n => h.apply_symm_apply (x.1 n))
  measurable_toFun := measurable_natExtMk _
    (Measurable.of_eval fun n => h.measurable.comp ((measurable_pi_apply n).comp measurable_natExtVal))
  measurable_invFun := measurable_natExtMk _
    (Measurable.of_eval fun n => h.symm.measurable.comp ((measurable_pi_apply n).comp measurable_natExtVal))

lemma natExtProj_add_nat {X₀ : Type*} {Φ : X₀ → X₀} (x : NaturalExtSpace Φ) (r : ℤ) :
    ∀ k : ℕ, natExtProj (r + k) x = Φ^[k] (natExtProj r x)
  | 0 => by simp [natExtProj]
  | k + 1 => by
    rw [Function.iterate_succ_apply', ← natExtProj_add_nat x r k]
    have hadd : r + ((k + 1 : ℕ) : ℤ) = (r + k) + 1 := by omega
    rw [hadd]
    exact (x.2 (r + k)).symm

lemma natExtProj_zpow_phi {X₀ : Type*} [MeasurableSpace X₀] (Φ : X₀ → X₀)
    (r a : ℤ) (x : NaturalExtSpace Φ) :
    natExtProj r (((natExtPhi Φ).toEquiv ^ a) x) = natExtProj (r + a) x := by
  have hpos : ∀ (n : ℕ) (s : ℤ),
      natExtProj s (iterateMeasEquiv (natExtPhi Φ) n x) = natExtProj (s + n) x := by
    intro n
    induction n with
    | zero => intro s; simp [iterateMeasEquiv]
    | succ n ih =>
      intro s
      change natExtProj (s + 1) (iterateMeasEquiv (natExtPhi Φ) n x) = _
      rw [ih (s + 1), show s + 1 + (n : ℤ) = s + ((n + 1 : ℕ) : ℤ) by omega]
  have hneg : ∀ (m : ℕ) (s : ℤ),
      natExtProj s (iterateMeasEquiv (natExtPhi Φ).symm m x) = natExtProj (s - m) x := by
    intro m
    induction m with
    | zero => intro s; simp [iterateMeasEquiv]
    | succ m ih =>
      intro s
      change natExtProj (s - 1) (iterateMeasEquiv (natExtPhi Φ).symm m x) = _
      rw [ih (s - 1), show s - 1 - (m : ℤ) = s - ((m + 1 : ℕ) : ℤ) by omega]
  rw [← zpowMeasEquiv_toEquiv]
  cases a with
  | ofNat n => exact hpos n r
  | negSucc n =>
    change natExtProj r (iterateMeasEquiv (natExtPhi Φ).symm (n + 1) x) = _
    rw [hneg (n + 1) r, show r - ((n + 1 : ℕ) : ℤ) = r + Int.negSucc n by omega]

lemma natExtProj_liftAut {X₀ : Type*} [MeasurableSpace X₀] {Φ : X₀ → X₀}
    (h : X₀ ≃ᵐ X₀) (hcomm : ∀ x : X₀, Φ (h x) = h (Φ x))
    (r : ℤ) (x : NaturalExtSpace Φ) :
    natExtProj r (natExtLiftAut h hcomm x) = h (natExtProj r x) :=
  rfl

lemma natExtPhi_comm_liftAut {X₀ : Type*} [MeasurableSpace X₀] {Φ : X₀ → X₀}
    (h : X₀ ≃ᵐ X₀) (hcomm : ∀ x : X₀, Φ (h x) = h (Φ x)) :
    Commute (natExtPhi Φ).toEquiv (natExtLiftAut h hcomm).toEquiv := by
  ext x; apply Subtype.ext; funext n; rfl

/-- Measurable equivalence version of `composeShifts`. -/
def composeShiftsMeasEquiv {Y : Type*} [MeasurableSpace Y] {k : ℕ}
    (T : Fin k → Y ≃ᵐ Y) (v : Fin k → ℤ) : Y ≃ᵐ Y :=
  (List.finRange k).foldr (fun j (acc : Y ≃ᵐ Y) => acc.trans (zpowMeasEquiv (T j) (v j)))
    (MeasurableEquiv.refl Y)

lemma composeShiftsMeasEquiv_toEquiv {Y : Type*} [MeasurableSpace Y] {k : ℕ}
    (T : Fin k → Y ≃ᵐ Y) (v : Fin k → ℤ) :
    (composeShiftsMeasEquiv T v).toEquiv = composeShifts T v := by
  unfold composeShiftsMeasEquiv composeShifts
  suffices h : ∀ l : List (Fin k),
      (l.foldr (fun j (acc : Y ≃ᵐ Y) => acc.trans (zpowMeasEquiv (T j) (v j)))
        (MeasurableEquiv.refl Y)).toEquiv =
      l.foldr (fun j acc => ((T j).toEquiv ^ v j) * acc) 1 from h (List.finRange k)
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    ext y
    change (zpowMeasEquiv (T a) (v a))
      ((t.foldr (fun j (acc : Y ≃ᵐ Y) => acc.trans (zpowMeasEquiv (T j) (v j)))
        (MeasurableEquiv.refl Y)).toEquiv y) = _
    rw [ih]
    exact congr_arg (fun e : Equiv.Perm Y => e _) (zpowMeasEquiv_toEquiv (T a) (v a))

private lemma foldr_comm_mul {M : Type*} [Group M] {k : ℕ}
    (g : Fin k → M) (hcomm : ∀ i j, Commute (g i) (g j))
    (v w : Fin k → ℤ) (l : List (Fin k)) :
    (l.foldr (fun j acc => (g j ^ v j) * acc) 1) *
      (l.foldr (fun j acc => (g j ^ w j) * acc) 1) =
    l.foldr (fun j acc => (g j ^ (v j + w j)) * acc) 1 := by
  have hcomm_fold : ∀ (i : Fin k) (u : Fin k → ℤ) (l' : List (Fin k)),
      Commute (g i ^ u i) (l'.foldr (fun j acc => (g j ^ v j) * acc) 1) := by
    intro i u l'
    induction l' with
    | nil => exact Commute.one_right _
    | cons a t iht =>
      simp only [List.foldr_cons]
      exact ((hcomm i a).zpow_zpow (u i) (v a)).mul_right iht
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    have hc : (t.foldr (fun j acc => (g j ^ v j) * acc) 1) * (g a ^ w a) =
        (g a ^ w a) * (t.foldr (fun j acc => (g j ^ v j) * acc) 1) :=
      (hcomm_fold a w t).symm
    calc (g a ^ v a * t.foldr (fun j acc => (g j ^ v j) * acc) 1) *
          (g a ^ w a * t.foldr (fun j acc => (g j ^ w j) * acc) 1)
        = g a ^ v a * (t.foldr (fun j acc => (g j ^ v j) * acc) 1 * g a ^ w a) *
            t.foldr (fun j acc => (g j ^ w j) * acc) 1 := by group
      _ = g a ^ v a * (g a ^ w a * t.foldr (fun j acc => (g j ^ v j) * acc) 1) *
            t.foldr (fun j acc => (g j ^ w j) * acc) 1 := by rw [hc]
      _ = (g a ^ v a * g a ^ w a) *
            (t.foldr (fun j acc => (g j ^ v j) * acc) 1 *
              t.foldr (fun j acc => (g j ^ w j) * acc) 1) := by group
      _ = g a ^ (v a + w a) * t.foldr (fun j acc => (g j ^ (v j + w j)) * acc) 1 := by
            rw [← zpow_add, ih]

/-- Free abelian `ℤ^k`-action generated by a `CommutingMPS Y μY k`. -/
def commutingMPSAction {Y : Type*} [MeasurableSpace Y] {μY : Measure Y} {k : ℕ}
    (sys : CommutingMPS Y μY k) : AbelianMPS (Multiplicative (Fin k → ℤ)) Y μY where
  act g := composeShiftsMeasEquiv sys.T (Multiplicative.toAdd g)
  act_one y := by
    have h1 : (composeShiftsMeasEquiv sys.T 0).toEquiv = 1 := by
      rw [composeShiftsMeasEquiv_toEquiv]
      unfold composeShifts
      suffices h : ∀ l : List (Fin k),
          l.foldr (fun j acc => ((sys.T j).toEquiv ^ (0 : ℤ)) * acc) 1 = 1 from h _
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp
    exact congr_arg (fun e : Equiv.Perm Y => e y) h1
  act_mul g h y := by
    change (composeShiftsMeasEquiv sys.T (Multiplicative.toAdd (g * h))).toEquiv y =
      ((composeShiftsMeasEquiv sys.T (Multiplicative.toAdd g)).toEquiv *
        (composeShiftsMeasEquiv sys.T (Multiplicative.toAdd h)).toEquiv) y
    rw [composeShiftsMeasEquiv_toEquiv, composeShiftsMeasEquiv_toEquiv,
      composeShiftsMeasEquiv_toEquiv, toAdd_mul]
    congr 1
    exact (foldr_comm_mul (fun i => (sys.T i).toEquiv) sys.comm
      (Multiplicative.toAdd g) (Multiplicative.toAdd h) (List.finRange k)).symm
  mp g := by
    unfold composeShiftsMeasEquiv
    suffices h : ∀ l : List (Fin k),
        MeasurePreserving ⇑(l.foldr (fun j (acc : Y ≃ᵐ Y) =>
          acc.trans (zpowMeasEquiv (sys.T j) (Multiplicative.toAdd g j)))
          (MeasurableEquiv.refl Y)) μY μY from h (List.finRange k)
    intro l
    induction l with
    | nil => exact MeasurePreserving.id μY
    | cons a t ih =>
      simp only [List.foldr_cons]
      exact (zpowMeasEquiv_measurePreserving (sys.mp a) _).comp ih

/-- Standard `m`-th generator `e_m ∈ ℤ^k`. -/
def stdGen (k : ℕ) (m : Fin k) : Multiplicative (Fin k → ℤ) :=
  Multiplicative.ofAdd (Pi.single m (1 : ℤ))

lemma commutingMPSAction_stdGen {Y : Type*} [MeasurableSpace Y] {μY : Measure Y} {k : ℕ}
    (sys : CommutingMPS Y μY k) (m : Fin k) :
    (commutingMPSAction sys).act (stdGen k m) = sys.T m := by
  ext y
  change (composeShiftsMeasEquiv sys.T (Pi.single m (1 : ℤ))).toEquiv y = (sys.T m).toEquiv y
  rw [composeShiftsMeasEquiv_toEquiv]
  congr 1
  unfold composeShifts
  have hfold : ∀ (l : List (Fin k)), l.Nodup →
      l.foldr (fun j acc => ((sys.T j).toEquiv ^ ((Pi.single m (1 : ℤ) : Fin k → ℤ) j)) * acc) 1 =
        if m ∈ l then (sys.T m).toEquiv else 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, ih hl.2, List.mem_cons]
      by_cases ham : a = m
      · subst ham
        simp [hl.1]
      · have hne : m ≠ a := Ne.symm ham
        simp [hne]
  have hmem : m ∈ List.finRange k := List.mem_finRange m
  rw [hfold (List.finRange k) (List.nodup_finRange k)]
  simp only [hmem, ↓reduceIte]

/-- The homomorphism `φ(n) = -∑_{m} n_m a_m` from `ℤ^k` to `ℤ`. -/
def negWeightedHom {k : ℕ} (a : Fin k → ℤ) : GroupHomZ (Multiplicative (Fin k → ℤ)) where
  toFun g := -∑ m : Fin k, Multiplicative.toAdd g m * a m
  map_mul' g h := by
    simp only [toAdd_mul, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add]

@[simp]
lemma negWeightedHom_apply_stdGen {k : ℕ} (a : Fin k → ℤ) (m : Fin k) :
    negWeightedHom a (stdGen k m) = -a m := by
  simp [negWeightedHom, stdGen, Pi.single_apply]

/-- `l`-transversality of `negWeightedHom a` when `a_l ∉ {0} ∪ {a_m : m ≠ l}`. -/
theorem negWeightedHom_isLTransverse {k : ℕ} (a : Fin k → ℤ) (l : Fin k)
    (hl0 : a l ≠ 0) (hldist : ∀ m : Fin k, m ≠ l → a l ≠ a m) :
    IsLTransverse (stdGen k) l (negWeightedHom a) := by
  refine ⟨?_, ?_⟩
  · simpa using hl0
  · intro m hm heq
    simp only [negWeightedHom_apply_stdGen, neg_inj] at heq
    exact hldist m hm heq

/-- Explicit `ℤ^k`-covariant `φ`-filtration `F_m = π⁻¹(π_{-m}⁻¹(B₀))` on `Y`
associated with a lifting extension `π : Y → NaturalExtSpace Φ`. -/
def natExtFiltration {X₀ : Type*} [mX₀ : MeasurableSpace X₀]
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} {k : ℕ}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    (sys : CommutingMPS Y μY k)
    (π : Y → NaturalExtSpace Φ) (hπ : Measurable π)
    (a : Fin k → ℤ)
    (h : Fin k → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hlift : ∀ (m : Fin k) (y : Y),
      π (sys.T m y) = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) (π y))) :
    CovariantFiltration (commutingMPSAction sys) (negWeightedHom a) where
  F m := MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-m)) mX₀)
  F_le m := by
    rw [MeasurableSpace.comap_comp]
    exact ((measurable_natExtProj (-m)).comp hπ).comap_le
  mono m₁ m₂ hm := by
    dsimp only
    rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    have hproj : (natExtProj (Φ := Φ) (-m₁)) ∘ π =
        (Φ^[(m₂ - m₁).toNat]) ∘ ((natExtProj (Φ := Φ) (-m₂)) ∘ π) := by
      funext y
      simp only [Function.comp_apply]
      have hadd : -m₁ = -m₂ + ((m₂ - m₁).toNat : ℤ) := by omega
      rw [hadd]
      exact natExtProj_add_nat (π y) (-m₂) (m₂ - m₁).toNat
    rw [hproj, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((hΦ.iterate _).comap_le)
  covariant g m := by
    have hgen : ∀ (r : Fin k) (n : ℤ),
        MeasurableSpace.comap (sys.T r)
          (MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-n)) mX₀)) =
        MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-(n - a r))) mX₀) := by
      intro r n
      rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      have hfn : natExtProj (Φ := Φ) (-n) ∘ π ∘ ⇑(sys.T r) =
          ⇑(h r) ∘ (natExtProj (Φ := Φ) (-(n - a r)) ∘ π) := by
        funext y
        simp only [Function.comp_apply, hlift r y, natExtProj_liftAut, natExtProj_zpow_phi]
        rw [show -n + a r = -(n - a r) by omega]
      rw [hfn, ← MeasurableSpace.comap_comp, comap_measurableEquiv (h r)]
    have hgen_inv : ∀ (r : Fin k) (n : ℤ),
        MeasurableSpace.comap (sys.T r).symm
          (MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-n)) mX₀)) =
        MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-(n + a r))) mX₀) := by
      intro r n
      have h1 := hgen r (n + a r)
      have hsub : n + a r - a r = n := by omega
      rw [hsub] at h1
      rw [← h1, MeasurableSpace.comap_comp]
      have hcomp : (sys.T r) ∘ (sys.T r).symm = id := funext (sys.T r).apply_symm_apply
      rw [hcomp, MeasurableSpace.comap_id]
    have hpos : ∀ (r : Fin k) (d : ℕ) (n : ℤ),
        MeasurableSpace.comap (iterateMeasEquiv (sys.T r) d)
          (MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-n)) mX₀)) =
        MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-(n - d * a r))) mX₀) := by
      intro r d
      induction d with
      | zero =>
        intro n
        have hrefl : ⇑(iterateMeasEquiv (sys.T r) 0) = id := rfl
        rw [hrefl, MeasurableSpace.comap_id]
        simp
      | succ d ih =>
        intro n
        change MeasurableSpace.comap (sys.T r ∘ iterateMeasEquiv (sys.T r) d) _ = _
        rw [← MeasurableSpace.comap_comp, hgen r n, ih (n - a r)]
        congr 3; push_cast; ring
    have hneg : ∀ (r : Fin k) (e : ℕ) (n : ℤ),
        MeasurableSpace.comap (iterateMeasEquiv (sys.T r).symm e)
          (MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-n)) mX₀)) =
        MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-(n + e * a r))) mX₀) := by
      intro r e
      induction e with
      | zero =>
        intro n
        have hrefl : ⇑(iterateMeasEquiv (sys.T r).symm 0) = id := rfl
        rw [hrefl, MeasurableSpace.comap_id]
        simp
      | succ e ih =>
        intro n
        change MeasurableSpace.comap ((sys.T r).symm ∘ iterateMeasEquiv (sys.T r).symm e) _ = _
        rw [← MeasurableSpace.comap_comp, hgen_inv r n, ih (n + a r)]
        congr 3; push_cast; ring
    have hzpow : ∀ (r : Fin k) (c n : ℤ),
        MeasurableSpace.comap (zpowMeasEquiv (sys.T r) c)
          (MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-n)) mX₀)) =
        MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-(n - c * a r))) mX₀) := by
      intro r c n
      cases c with
      | ofNat d => exact hpos r d n
      | negSucc d =>
        change MeasurableSpace.comap (iterateMeasEquiv (sys.T r).symm (d + 1)) _ = _
        rw [hneg r (d + 1) n]
        congr 3
        have hns : Int.negSucc d = -((d + 1 : ℕ) : ℤ) := by omega
        rw [hns]; ring
    set v := Multiplicative.toAdd g
    have hlist : ∀ (l : List (Fin k)) (n : ℤ),
        MeasurableSpace.comap
          ⇑(l.foldr (fun j (acc : Y ≃ᵐ Y) => acc.trans (zpowMeasEquiv (sys.T j) (v j)))
            (MeasurableEquiv.refl Y))
          (MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-n)) mX₀)) =
        MeasurableSpace.comap π
          (MeasurableSpace.comap (natExtProj (-(n - (l.map (fun j => v j * a j)).sum))) mX₀) := by
      intro l
      induction l with
      | nil =>
        intro n
        have hrefl : ⇑(([] : List (Fin k)).foldr
          (fun j (acc : Y ≃ᵐ Y) => acc.trans (zpowMeasEquiv (sys.T j) (v j)))
          (MeasurableEquiv.refl Y)) = id := rfl
        rw [hrefl, MeasurableSpace.comap_id]
        simp
      | cons r t ih =>
        intro n
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        change MeasurableSpace.comap
          (⇑(zpowMeasEquiv (sys.T r) (v r)) ∘
            ⇑(t.foldr (fun j (acc : Y ≃ᵐ Y) => acc.trans (zpowMeasEquiv (sys.T j) (v j)))
              (MeasurableEquiv.refl Y))) _ = _
        rw [← MeasurableSpace.comap_comp, hzpow r (v r) n, ih (n - v r * a r)]
        congr 3; ring
    have hsum : ((List.finRange k).map (fun j => v j * a j)).sum = ∑ j : Fin k, v j * a j := by
      rw [← Fin.sum_univ_def]
    have hres := hlist (List.finRange k) m
    rw [hsum] at hres
    simpa [commutingMPSAction, composeShiftsMeasEquiv, negWeightedHom, sub_eq_add_neg] using hres

/-- The join `F_∞` of `natExtFiltration` equals `π⁻¹(B̃)` exactly. -/
theorem natExtFiltration_join {X₀ : Type*} [mX₀ : MeasurableSpace X₀]
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} {k : ℕ}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    (sys : CommutingMPS Y μY k)
    (π : Y → NaturalExtSpace Φ) (hπ : Measurable π)
    (a : Fin k → ℤ)
    (h : Fin k → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hlift : ∀ (m : Fin k) (y : Y),
      π (sys.T m y) = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) (π y))) :
    (natExtFiltration Φ hΦ sys π hπ a h hcomm hlift).join =
      MeasurableSpace.comap π inferInstance := by
  unfold CovariantFiltration.join natExtFiltration
  simp only [← MeasurableSpace.comap_iSup]
  congr 1
  change (⨆ m : ℤ, MeasurableSpace.comap (natExtProj (-m)) mX₀) =
    MeasurableSpace.comap Subtype.val (⨆ r : ℤ, MeasurableSpace.comap (Function.eval r) mX₀)
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  apply le_antisymm
  · refine iSup_le fun m => le_iSup_of_le (-m) ?_
    rfl
  · refine iSup_le fun r => le_iSup_of_le (-r) ?_
    rw [neg_neg]
    rfl

/-- Exact inclusion `π⁻¹(π₀⁻¹(T(Φ))) ≤ F_{-∞}` for `natExtFiltration`. -/
theorem natExtFiltration_tail_ge {X₀ : Type*} [mX₀ : MeasurableSpace X₀]
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} {k : ℕ}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    (sys : CommutingMPS Y μY k)
    (π : Y → NaturalExtSpace Φ) (hπ : Measurable π)
    (a : Fin k → ℤ)
    (h : Fin k → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hlift : ∀ (m : Fin k) (y : Y),
      π (sys.T m y) = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) (π y))) :
    MeasurableSpace.comap (natExtProj 0 ∘ π) (endoTailSigma Φ) ≤
      (natExtFiltration Φ hΦ sys π hπ a h hcomm hlift).tail := by
  refine le_iInf fun m => ?_
  by_cases hm : m ≤ 0
  · let n : ℕ := (-m).toNat
    have hmn : -m = (n : ℤ) := by omega
    have hproj : (natExtProj (Φ := Φ) (-m)) ∘ π = (Φ^[n]) ∘ (natExtProj 0 ∘ π) := by
      funext y
      simp only [Function.comp_apply, hmn]
      simpa using natExtProj_add_nat (π y) 0 n
    change MeasurableSpace.comap (natExtProj 0 ∘ π) (endoTailSigma Φ) ≤
      MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-m)) mX₀)
    conv_rhs => rw [MeasurableSpace.comap_comp, hproj, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (iInf_le (fun j : ℕ => MeasurableSpace.comap (Φ^[j]) mX₀) n)
  · have hmono := (natExtFiltration Φ hΦ sys π hπ a h hcomm hlift).mono (show (0 : ℤ) ≤ m by omega)
    refine le_trans ?_ hmono
    change MeasurableSpace.comap (natExtProj 0 ∘ π) (endoTailSigma Φ) ≤
      MeasurableSpace.comap π (MeasurableSpace.comap (natExtProj (-0)) mX₀)
    conv_rhs => rw [neg_zero, MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (endoTailSigma_le Φ)

/-- Modulo `μY`-null sets, every set in `F_{-∞}` is a pullback of a set in `T(Φ) = endoTailSigma Φ`. -/
theorem natExtFiltration_tail_ae_eq {X₀ : Type*} [mX₀ : MeasurableSpace X₀] {μ₀ : Measure X₀}
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} {k : ℕ}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    (sys : CommutingMPS Y μY k)
    (π : Y → NaturalExtSpace Φ) (hπ : Measurable π)
    (hπ0_mp : MeasurePreserving (natExtProj 0 ∘ π) μY μ₀)
    (a : Fin k → ℤ)
    (h : Fin k → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hlift : ∀ (m : Fin k) (y : Y),
      π (sys.T m y) = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) (π y)))
    (E : Set Y)
    (hE : MeasurableSet[(natExtFiltration Φ hΦ sys π hπ a h hcomm hlift).tail] E) :
    ∃ A : Set X₀, MeasurableSet[endoTailSigma Φ] A ∧
      E =ᵐ[μY] (natExtProj 0 ∘ π) ⁻¹' A := by
  have hex : ∀ m : ℕ, ∃ A : Set X₀,
      MeasurableSet[MeasurableSpace.comap (Φ^[m]) mX₀] A ∧ (natExtProj 0 ∘ π) ⁻¹' A = E := by
    intro m
    have hEm := iInf_le (natExtFiltration Φ hΦ sys π hπ a h hcomm hlift).F (-(m : ℤ)) E hE
    rcases hEm with ⟨S, ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨Φ^[m] ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
    ext y
    simp only [Set.mem_preimage, Function.comp_apply, neg_neg]
    have hadd := natExtProj_add_nat (π y) 0 m
    rw [zero_add] at hadd
    rw [hadd]
  choose A hAm hAeq using hex
  let Ainf : Set X₀ := ⋂ N : ℕ, ⋃ m ≥ N, A m
  have hAinf_tail : MeasurableSet[endoTailSigma Φ] Ainf := by
    rw [endoTailSigma, MeasurableSpace.measurableSet_iInf]
    intro r
    have hAinf_eq : Ainf = ⋂ N : ℕ, ⋃ m ≥ N + r, A m := by
      ext x
      simp only [Ainf, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro hx N
        exact hx (N + r)
      · intro hx N
        obtain ⟨m, hm, hxm⟩ := hx N
        exact ⟨m, by omega, hxm⟩
    rw [hAinf_eq]
    refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun hm => ?_
    have hle : MeasurableSpace.comap (Φ^[m]) mX₀ ≤ MeasurableSpace.comap (Φ^[r]) mX₀ := by
      have hdecomp : Φ^[m] = (Φ^[m - r]) ∘ (Φ^[r]) := by
        rw [← Function.iterate_add, Nat.sub_add_cancel (by omega)]
      rw [hdecomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hΦ.iterate (m - r)).comap_le
    exact hle _ (hAm m)
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m => (hΦ.iterate m).comap_le _ (hAm m)
  have hA_ae : ∀ m : ℕ, A m =ᵐ[μ₀] A 0 := by
    intro m
    rw [ae_eq_set]
    have hsd_meas : MeasurableSet (symmDiff (A m) (A 0)) :=
      (hA_meas m).symmDiff (hA_meas 0)
    have hsd_pre : (natExtProj 0 ∘ π) ⁻¹' (symmDiff (A m) (A 0)) = ∅ := by
      rw [Set.preimage_symmDiff, hAeq m, hAeq 0, symmDiff_self]
      rfl
    have hsd_zero : μ₀ (symmDiff (A m) (A 0)) = 0 := by
      rw [← hπ0_mp.measure_preimage hsd_meas.nullMeasurableSet, hsd_pre, measure_empty]
    exact ⟨measure_mono_null Set.subset_union_left hsd_zero,
      measure_mono_null Set.subset_union_right hsd_zero⟩
  have hAinf_ae : Ainf =ᵐ[μ₀] A 0 := by
    have hall : ∀ᵐ x ∂μ₀, ∀ m : ℕ, (x ∈ A m) = (x ∈ A 0) :=
      ae_all_iff.mpr fun m => by
        filter_upwards [hA_ae m] with x hx
        exact propext hx
    filter_upwards [hall] with x hx
    simp only [Ainf, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨m, _, hxm⟩ := h 0
      rwa [hx m] at hxm
    · intro h0 N
      exact ⟨N, le_rfl, (hx N).mpr h0⟩
  refine ⟨Ainf, hAinf_tail, ?_⟩
  have hpull : (natExtProj 0 ∘ π) ⁻¹' Ainf =ᵐ[μY] (natExtProj 0 ∘ π) ⁻¹' (A 0) :=
    hπ0_mp.quasiMeasurePreserving.preimage_ae_eq hAinf_ae
  rw [hAeq 0] at hpull
  exact hpull.symm

/-- Exact equality `F_{-∞} = π⁻¹(π₀⁻¹(T(Φ)))` when `π₀ ∘ π` is surjective. -/
theorem natExtFiltration_tail_eq_of_surjective {X₀ : Type*} [mX₀ : MeasurableSpace X₀]
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} {k : ℕ}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    (sys : CommutingMPS Y μY k)
    (π : Y → NaturalExtSpace Φ) (hπ : Measurable π)
    (hsurj : Function.Surjective (natExtProj 0 ∘ π))
    (a : Fin k → ℤ)
    (h : Fin k → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hlift : ∀ (m : Fin k) (y : Y),
      π (sys.T m y) = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) (π y))) :
    (natExtFiltration Φ hΦ sys π hπ a h hcomm hlift).tail =
      MeasurableSpace.comap (natExtProj 0 ∘ π) (endoTailSigma Φ) := by
  apply le_antisymm
  · intro E hE
    have hex : ∀ m : ℕ, ∃ A : Set X₀,
        MeasurableSet[MeasurableSpace.comap (Φ^[m]) mX₀] A ∧ (natExtProj 0 ∘ π) ⁻¹' A = E := by
      intro m
      have hEm := iInf_le (natExtFiltration Φ hΦ sys π hπ a h hcomm hlift).F (-(m : ℤ)) E hE
      rcases hEm with ⟨S, ⟨B, hB, rfl⟩, rfl⟩
      refine ⟨Φ^[m] ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
      ext y
      simp only [Set.mem_preimage, Function.comp_apply, neg_neg]
      have hadd := natExtProj_add_nat (π y) 0 m
      rw [zero_add] at hadd
      rw [hadd]
    obtain ⟨A₀, _, hA₀⟩ := hex 0
    refine ⟨A₀, ?_, hA₀⟩
    rw [endoTailSigma, MeasurableSpace.measurableSet_iInf]
    intro m
    obtain ⟨Am, hAm, hAm_eq⟩ := hex m
    have hEq : A₀ = Am := hsurj.preimage_injective (hA₀.trans hAm_eq.symm)
    rwa [hEq]
  · exact natExtFiltration_tail_ge Φ hΦ sys π hπ a h hcomm hlift

/-- Conditional expectation vanishing transfers from `π₀⁻¹(T(Φ))` on `X̃` to `F_{-∞}` on `Y`. -/
theorem natExtFiltration_condExp_tail_eq_zero {X₀ : Type*} [mX₀ : MeasurableSpace X₀]
    {μ₀ : Measure X₀} (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    {μt : Measure (NaturalExtSpace Φ)}
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY] {k : ℕ}
    (sys : CommutingMPS Y μY k)
    (π : Y → NaturalExtSpace Φ) (hπ : Measurable π)
    (hπ_mp : MeasurePreserving π μY μt)
    (hπ0_mp : MeasurePreserving (natExtProj (Φ := Φ) 0) μt μ₀)
    (a : Fin k → ℤ)
    (h : Fin k → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hlift : ∀ (m : Fin k) (y : Y),
      π (sys.T m y) = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) (π y)))
    (f : NaturalExtSpace Φ → ℂ) (hf : Integrable f μt)
    (hcond : μt[f | MeasurableSpace.comap (natExtProj 0) (endoTailSigma Φ)] =ᵐ[μt] 0) :
    μY[f ∘ π | (natExtFiltration Φ hΦ sys π hπ a h hcomm hlift).tail] =ᵐ[μY] 0 := by
  have : IsProbabilityMeasure μt := by rw [← hπ_mp.map_eq]; infer_instance
  let ℱ := natExtFiltration Φ hΦ sys π hπ a h hcomm hlift
  have hle : ℱ.tail ≤ mY := (iInf_le ℱ.F 0).trans (ℱ.F_le 0)
  have hfπ : Integrable (f ∘ π) μY := hπ_mp.integrable_comp_of_integrable hf
  have htail_le : MeasurableSpace.comap (natExtProj (Φ := Φ) 0) (endoTailSigma Φ) ≤
      (inferInstance : MeasurableSpace (NaturalExtSpace Φ)) :=
    (MeasurableSpace.comap_mono (endoTailSigma_le Φ)).trans (measurable_natExtProj 0).comap_le
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hfπ
    (fun s _ _ => integrableOn_zero) ?_ (stronglyMeasurable_const.aestronglyMeasurable)
  intro E hE _
  have hzero_lhs : ∫ y in E, (0 : Y → ℂ) y ∂μY = 0 := integral_zero _ _
  rw [hzero_lhs]
  obtain ⟨A, hA_tail, hE_ae⟩ :=
    natExtFiltration_tail_ae_eq Φ hΦ sys π hπ (hπ0_mp.comp hπ_mp) a h hcomm hlift E hE
  have hA_meas : MeasurableSet A := endoTailSigma_le Φ A hA_tail
  have hset_eq : ∫ y in E, (f ∘ π) y ∂μY = ∫ y in (natExtProj 0 ∘ π) ⁻¹' A, (f ∘ π) y ∂μY :=
    setIntegral_congr_set hE_ae
  rw [hset_eq]
  have hS : MeasurableSet (natExtProj (Φ := Φ) 0 ⁻¹' A) := measurable_natExtProj 0 hA_meas
  have hpull : ∫ y in (natExtProj 0 ∘ π) ⁻¹' A, (f ∘ π) y ∂μY =
      ∫ x in natExtProj 0 ⁻¹' A, f x ∂μt := by
    have hfm : AEStronglyMeasurable ((natExtProj (Φ := Φ) 0 ⁻¹' A).indicator f) (μY.map π) := by
      rw [hπ_mp.map_eq]
      exact hf.aestronglyMeasurable.indicator hS
    rw [Set.preimage_comp, ← integral_indicator (hπ hS), ← integral_indicator hS, ← hπ_mp.map_eq,
      integral_map hπ.aemeasurable hfm]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : π y ∈ natExtProj (Φ := Φ) 0 ⁻¹' A <;> simp [Set.indicator, hy]
  rw [hpull]
  have hcond_int : ∫ x in natExtProj 0 ⁻¹' A, f x ∂μt =
      ∫ x in natExtProj 0 ⁻¹' A,
        (μt[f | MeasurableSpace.comap (natExtProj 0) (endoTailSigma Φ)]) x ∂μt :=
    (setIntegral_condExp htail_le hf ⟨A, hA_tail, rfl⟩).symm
  rw [hcond_int]
  have hzero : ∫ x in natExtProj 0 ⁻¹' A,
      (μt[f | MeasurableSpace.comap (natExtProj 0) (endoTailSigma Φ)]) x ∂μt =
      ∫ x in natExtProj 0 ⁻¹' A, (0 : ℂ) ∂μt :=
    setIntegral_congr_ae hS (hcond.mono fun _ hx _ => hx)
  rw [hzero, integral_zero]

/-- If `Φ` is exact (`μ₀`-trivial tail), then `natExtFiltration` has `μY`-trivial tail. -/
theorem natExtFiltration_tail_trivial_of_exact {X₀ : Type*} [mX₀ : MeasurableSpace X₀]
    {μ₀ : Measure X₀} {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} {k : ℕ}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    (hexact : ∀ A : Set X₀, MeasurableSet[endoTailSigma Φ] A → μ₀ A = 0 ∨ μ₀ A = 1)
    (sys : CommutingMPS Y μY k)
    (π : Y → NaturalExtSpace Φ) (hπ : Measurable π)
    (hπ0_mp : MeasurePreserving (natExtProj 0 ∘ π) μY μ₀)
    (a : Fin k → ℤ)
    (h : Fin k → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hlift : ∀ (m : Fin k) (y : Y),
      π (sys.T m y) = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) (π y)))
    (E : Set Y)
    (hE : MeasurableSet[(natExtFiltration Φ hΦ sys π hπ a h hcomm hlift).tail] E) :
    μY E = 0 ∨ μY E = 1 := by
  obtain ⟨A, hA_tail, hE_ae⟩ :=
    natExtFiltration_tail_ae_eq Φ hΦ sys π hπ hπ0_mp a h hcomm hlift E hE
  have hA_meas : MeasurableSet A := endoTailSigma_le Φ A hA_tail
  rw [measure_congr hE_ae, hπ0_mp.measure_preimage hA_meas.nullMeasurableSet]
  exact hexact A hA_tail

end NaturalExtensionFiltration

end BoxGowers
