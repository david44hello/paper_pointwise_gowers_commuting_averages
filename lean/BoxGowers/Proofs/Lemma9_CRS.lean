/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# BoxGowers.Proofs.Lemma9_CRS — Conze–Rokhlin–Sinai Half-Space Tail Containment (Lemma 9)

Proves Lemma 9 (`lem:crs`) of the paper:
1. Elementary properties of Shannon and conditional entropy for finite measurable partitions
   on a probability space `(X, μ)`:
   - `condEntropy_bot`, `condEntropy_nonneg`, `shannonEntropy_nonneg`,
     `condEntropy_le_shannonEntropy`, `shannonEntropy_le_log_card`,
     `condEntropy_eq_zero_of_comap_le`
   - `condEntropy_anti` (via conditional Jensen's inequality for `Real.negMulLog`)
   - `condEntropy_chain_rule` and `shannonEntropy_prod`
   - `condEntropy_measurePreserving` and `shannonEntropy_measurePreserving`
   - `condEntropy_tendsto_iSup` (upward martingale convergence + dominated convergence)
   - `condEntropy_subadd` and `condEntropy_approx_cube`
2. Reverse-lexicographic entropy identity `lemma9_lex_entropy_eq` (display (20)):
   `dynEntropyZr α P = condEntropy μ P P_lex_minus`.
3. Half-space tail containment `lemma9_halfspace_tail_in_pinsker` (Lemma 9):
   for any surjective `φ : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ))` and any finite
   measurable partition `P`, `halfSpaceTail α φ P ≤ pinskerFactorZr α`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Filter Topology Function

set_option warn.classDefReducibility false

namespace BoxGowers

/-! ### 1. Indicator conditional expectations and `Real.negMulLog` bounds -/

section IndicatorHelpers

variable {X : Type*} {m : MeasurableSpace X} {mX : MeasurableSpace X} {μ : Measure X}

private lemma indicator_one_integrable [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A) :
    Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
  (integrable_const (1 : ℝ)).indicator hA

private lemma condExp_indicator_one_nonneg (A : Set X) :
    0 ≤ᵐ[μ] μ[A.indicator (fun _ => (1 : ℝ)) | m] := by
  refine condExp_nonneg ?_
  filter_upwards with x
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

private lemma condExp_indicator_one_le_one [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) (hm : m ≤ mX) :
    μ[A.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
  have h1 : μ[A.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | m] :=
    condExp_mono (indicator_one_integrable hA) (integrable_const 1)
      (Eventually.of_forall fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x)
  have h2 : μ[fun _ => (1 : ℝ) | m] = fun _ => (1 : ℝ) := condExp_const hm 1
  simpa [h2] using h1

private lemma condExp_indicator_one_mono [IsProbabilityMeasure μ] {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    μ[A.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] μ[B.indicator (fun _ => (1 : ℝ)) | m] := by
  refine condExp_mono (indicator_one_integrable hA) (indicator_one_integrable hB) ?_
  filter_upwards with x
  exact Set.indicator_le_indicator_of_subset hAB (fun _ => zero_le_one) x

private lemma negMulLog_le_one_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (_h1 : t ≤ 1) :
    Real.negMulLog t ≤ 1 := by
  linarith [Real.negMulLog_le_one_sub_self h0]

private lemma norm_negMulLog_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖Real.negMulLog t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.negMulLog_nonneg h0 h1)]
  exact negMulLog_le_one_of_mem_Icc h0 h1

private lemma negMulLog_condExp_indicator_integrable [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) (hm : m ≤ mX) :
    Integrable (fun x => Real.negMulLog ((μ[A.indicator (fun _ => (1 : ℝ)) | m]) x)) μ := by
  refine Integrable.of_bound
    (Real.continuous_negMulLog.comp_aestronglyMeasurable
      (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable) 1 ?_
  filter_upwards [condExp_indicator_one_nonneg (m := m) A,
    condExp_indicator_one_le_one (m := m) hA hm] with x hx0 hx1
  exact norm_negMulLog_le_one hx0 hx1

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma comap_top_le_iff {ι : Type*} [Fintype ι] {P : X → ι} :
    MeasurableSpace.comap P ⊤ ≤ m ↔ ∀ i : ι, MeasurableSet[m] (P ⁻¹' {i}) := by
  constructor
  · intro h i
    exact h _ ⟨{i}, trivial, rfl⟩
  · intro h s hs
    rcases hs with ⟨S, _, rfl⟩
    classical
    have heq : P ⁻¹' S = ⋃ i ∈ Finset.univ.filter (fun i => i ∈ S), P ⁻¹' {i} := by
      ext x
      simp
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun i _ => h i

lemma measurableSet_preimage_singleton_of_measurable {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : X → ι} (hP : Measurable P) (i : ι) :
    MeasurableSet (P ⁻¹' {i}) :=
  hP (measurableSet_singleton i)

lemma measurableSpace_eq_top_of_fintype {ι : Type*} [Fintype ι] [mι : MeasurableSpace ι]
    [MeasurableSingletonClass ι] : mι = ⊤ := by
  ext s
  simp only [MeasurableSpace.measurableSet_top, iff_true]
  classical
  have heq : s = ⋃ i ∈ Finset.univ.filter (fun i => i ∈ s), ({i} : Set ι) := by
    ext x; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun i _ => measurableSet_singleton i

end IndicatorHelpers

/-! ### 2. Elementary properties of Shannon and conditional entropy -/

section CondEntropyBasic

variable {X : Type*} {m m₁ m₂ : MeasurableSpace X} {mX : MeasurableSpace X}
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- `H(P | ⊥) = H(P)`. -/
theorem condEntropy_bot {ι : Type*} [Fintype ι] {P : X → ι}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    condEntropy μ P ⊥ = shannonEntropy μ P := by
  unfold condEntropy shannonEntropy
  have hconst : ∀ x : X,
      ∑ i : ι, Real.negMulLog ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | ⊥]) x) =
      ∑ i : ι, Real.negMulLog (μ.real (P ⁻¹' {i})) := by
    intro x
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [condExp_bot, integral_indicator (hP i), setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [hconst]
  rw [integral_const, probReal_univ, one_smul]

/-- `H(P | m) ≥ 0`. -/
theorem condEntropy_nonneg {ι : Type*} [Fintype ι] {P : X → ι}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) (hm : m ≤ mX) :
    0 ≤ condEntropy μ P m := by
  unfold condEntropy
  rw [integral_finsetSum _ fun i _ => negMulLog_condExp_indicator_integrable (hP i) hm]
  refine Finset.sum_nonneg fun i _ => integral_nonneg_of_ae ?_
  filter_upwards [condExp_indicator_one_nonneg (m := m) (P ⁻¹' {i}),
    condExp_indicator_one_le_one (m := m) (hP i) hm] with x hx0 hx1
  exact Real.negMulLog_nonneg hx0 hx1

/-- `H(P) ≥ 0`. -/
theorem shannonEntropy_nonneg {ι : Type*} [Fintype ι] {P : X → ι}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    0 ≤ shannonEntropy μ P := by
  rw [← condEntropy_bot hP]
  exact condEntropy_nonneg hP bot_le

/-- Conditioning decreases entropy: if `m₁ ≤ m₂ ≤ mX`, then `H(P | m₂) ≤ H(P | m₁)`. -/
theorem condEntropy_anti {ι : Type*} [Fintype ι] {P : X → ι}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i}))
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mX) :
    condEntropy μ P m₂ ≤ condEntropy μ P m₁ := by
  have hm₁ : m₁ ≤ mX := hm₁₂.trans hm₂
  unfold condEntropy
  rw [integral_finsetSum _ fun i _ => negMulLog_condExp_indicator_integrable (hP i) hm₂,
      integral_finsetSum _ fun i _ => negMulLog_condExp_indicator_integrable (hP i) hm₁]
  refine Finset.sum_le_sum fun i _ => ?_
  let f : X → ℝ := (P ⁻¹' {i}).indicator (fun _ => (1 : ℝ))
  let Y : X → ℝ := μ[f | m₂]
  have hY_nonneg : ∀ᵐ x ∂μ, Y x ∈ Set.Ici (0 : ℝ) :=
    condExp_indicator_one_nonneg (m := m₂) (P ⁻¹' {i})
  have hY_int : Integrable Y μ := integrable_condExp
  have hηY_int : Integrable (Real.negMulLog ∘ Y) μ :=
    negMulLog_condExp_indicator_integrable (hP i) hm₂
  have hjensen : μ[Real.negMulLog ∘ Y | m₁] ≤ᵐ[μ] Real.negMulLog ∘ μ[Y | m₁] :=
    Real.concaveOn_negMulLog.condExp_map_le hm₁
      Real.continuous_negMulLog.continuousOn.upperSemicontinuousOn
      hY_nonneg isClosed_Ici hY_int hηY_int
  have htower : μ[Y | m₁] =ᵐ[μ] μ[f | m₁] := condExp_condExp_of_le hm₁₂ hm₂
  have hle : μ[Real.negMulLog ∘ Y | m₁] ≤ᵐ[μ] fun x => Real.negMulLog ((μ[f | m₁]) x) := by
    filter_upwards [hjensen, htower] with x hx1 hx2
    simpa [Function.comp_apply, hx2] using hx1
  calc
    ∫ x, Real.negMulLog (Y x) ∂μ
        = ∫ x, (μ[Real.negMulLog ∘ Y | m₁]) x ∂μ := (integral_condExp hm₁).symm
    _ ≤ ∫ x, Real.negMulLog ((μ[f | m₁]) x) ∂μ :=
        integral_mono_ae integrable_condExp
          (negMulLog_condExp_indicator_integrable (hP i) hm₁) hle

/-- `H(P | m) ≤ H(P)`. -/
theorem condEntropy_le_shannonEntropy {ι : Type*} [Fintype ι] {P : X → ι}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) (hm : m ≤ mX) :
    condEntropy μ P m ≤ shannonEntropy μ P := by
  rw [← condEntropy_bot hP]
  exact condEntropy_anti hP bot_le hm

/-- `H(P) ≤ log |ι|`. -/
theorem shannonEntropy_le_log_card {ι : Type*} [Fintype ι] {P : X → ι}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    shannonEntropy μ P ≤ Real.log (Fintype.card ι : ℝ) := by
  have hneX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
    exact one_ne_zero (measure_univ.symm.trans h0)
  have hneι : Nonempty ι := ⟨P (Classical.arbitrary X)⟩
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNne : (Fintype.card ι : ℝ) ≠ 0 := hNpos.ne'
  set N : ℝ := (Fintype.card ι : ℝ)
  have hsum_p : ∑ i : ι, μ.real (P ⁻¹' {i}) = 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι) (fun i => P ⁻¹' {i}) := by
      intro i _ j _ hij
      exact Set.disjoint_iff.mpr fun x ⟨hxi, hxj⟩ => hij (hxi.symm.trans hxj)
    have hunion : (⋃ i ∈ (Finset.univ : Finset ι), P ⁻¹' {i}) = Set.univ := by
      ext x; simp
    rw [← measureReal_biUnion_finset hdisj (fun i _ => hP i), hunion, probReal_univ]
  unfold shannonEntropy
  have hterm : ∀ i : ι,
      Real.negMulLog (μ.real (P ⁻¹' {i})) ≤
        (1 - N * μ.real (P ⁻¹' {i})) / N + μ.real (P ⁻¹' {i}) * Real.log N := by
    intro i
    set p : ℝ := μ.real (P ⁻¹' {i})
    have hp : 0 ≤ p := measureReal_nonneg
    have hmul : Real.negMulLog (N * p) = p * Real.negMulLog N + N * Real.negMulLog p :=
      Real.negMulLog_mul N p
    have hbound : Real.negMulLog (N * p) ≤ 1 - N * p :=
      Real.negMulLog_le_one_sub_self (mul_nonneg hNpos.le hp)
    have hident : Real.negMulLog p =
        Real.negMulLog (N * p) / N + p * Real.log N := by
      have : Real.negMulLog N = -N * Real.log N := rfl
      rw [this] at hmul
      field_simp [hNne]
      linarith
    rw [hident]
    have : Real.negMulLog (N * p) / N ≤ (1 - N * p) / N :=
      div_le_div_of_nonneg_right hbound hNpos.le
    linarith
  calc
    ∑ i : ι, Real.negMulLog (μ.real (P ⁻¹' {i}))
        ≤ ∑ i : ι, ((1 - N * μ.real (P ⁻¹' {i})) / N + μ.real (P ⁻¹' {i}) * Real.log N) :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : ι, (1 - N * μ.real (P ⁻¹' {i}))) / N +
          (∑ i : ι, μ.real (P ⁻¹' {i})) * Real.log N := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    _ = (N - N * (∑ i : ι, μ.real (P ⁻¹' {i}))) / N +
          (∑ i : ι, μ.real (P ⁻¹' {i})) * Real.log N := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum]
    _ = Real.log N := by
          rw [hsum_p]
          ring

/-- If `P` is `m`-measurable, then `H(P | m) = 0`. -/
theorem condEntropy_eq_zero_of_comap_le {ι : Type*} [Fintype ι] {P : X → ι}
    (hm : m ≤ mX) (hPm : MeasurableSpace.comap P ⊤ ≤ m) :
    condEntropy μ P m = 0 := by
  have hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i}) := fun i => hm _ (comap_top_le_iff.mp hPm i)
  unfold condEntropy
  rw [integral_finsetSum _ fun i _ => negMulLog_condExp_indicator_integrable (hP i) hm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hsm : StronglyMeasurable[m] ((P ⁻¹' {i}).indicator (fun _ => (1 : ℝ))) :=
    stronglyMeasurable_const.indicator (comap_top_le_iff.mp hPm i)
  have hce : μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ]
      (P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hsm (indicator_one_integrable (hP i)))
  have hzero : (fun x => Real.negMulLog ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m]) x))
      =ᵐ[μ] fun _ => (0 : ℝ) := by
    filter_upwards [hce] with x hx
    rw [hx]
    by_cases hxi : x ∈ P ⁻¹' {i}
    · simp [hxi]
    · simp [hxi]
  rw [integral_congr_ae hzero, integral_zero]

/-- Structure of sets in `m ⊔ comap Q ⊤` for a finite partition `Q`: every such set is a
disjoint union `⋃ j, E j ∩ Q ⁻¹' {j}` with each `E j` measurable in `m`. -/
private lemma measurableSet_sup_comap_iff {κ : Type*} [Fintype κ] {Q : X → κ}
    {s : Set X} (hs : MeasurableSet[m ⊔ MeasurableSpace.comap Q ⊤] s) :
    ∃ E : κ → Set X, (∀ j : κ, MeasurableSet[m] (E j)) ∧ s = ⋃ j : κ, E j ∩ Q ⁻¹' {j} := by
  let C : MeasurableSpace X :=
    { MeasurableSet' := fun t =>
        ∃ E : κ → Set X, (∀ j : κ, MeasurableSet[m] (E j)) ∧ t = ⋃ j : κ, E j ∩ Q ⁻¹' {j}
      measurableSet_empty := ⟨fun _ => ∅, fun _ => MeasurableSet.empty, by simp⟩
      measurableSet_compl := fun t ⟨E, hE, ht⟩ => by
        refine ⟨fun j => (E j)ᶜ, fun j => (hE j).compl, ?_⟩
        rw [ht]
        ext x
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff, not_exists, not_and]
        constructor
        · intro hx
          exact ⟨Q x, fun h => hx (Q x) h rfl, rfl⟩
        · rintro ⟨j, hj, rfl⟩ k hk hkq
          subst hkq
          exact hj hk
      measurableSet_iUnion := fun f hf => by
        choose E hE hfE using hf
        refine ⟨fun j => ⋃ n, E n j, fun j => MeasurableSet.iUnion (fun n => hE n j), ?_⟩
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, hx⟩
          rw [hfE n] at hx
          simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff] at hx
          rcases hx with ⟨j, hxj, rfl⟩
          exact ⟨Q x, ⟨n, hxj⟩, rfl⟩
        · rintro ⟨j, ⟨n, hxj⟩, rfl⟩
          refine ⟨n, ?_⟩
          rw [hfE n]
          exact Set.mem_iUnion.mpr ⟨Q x, hxj, rfl⟩ }
  have hle : m ⊔ MeasurableSpace.comap Q ⊤ ≤ C := by
    refine sup_le ?_ ?_
    · intro A hA
      refine ⟨fun _ => A, fun _ => hA, ?_⟩
      ext x
      simp
    · intro A hA
      rcases hA with ⟨S, _, rfl⟩
      classical
      refine ⟨fun j => if j ∈ S then Set.univ else ∅,
        fun j => by by_cases hj : j ∈ S <;> simp [hj], ?_⟩
      ext x
      simp
  exact hle s hs

/-- Explicit representation of `E[1_{P⁻¹{i}} | m ⊔ comap Q ⊤]` via `E[1_{P⁻¹{i} ∩ Q⁻¹{j}} | m]`
and `E[1_{Q⁻¹{j}} | m]`. -/
private lemma condExp_sup_comap_ae_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : X → ι} {Q : X → κ}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) (hQ : ∀ j : κ, MeasurableSet (Q ⁻¹' {j}))
    (hm : m ≤ mX) (i : ι) :
    μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m ⊔ MeasurableSpace.comap Q ⊤] =ᵐ[μ]
      fun x => ∑ j : κ, (Q ⁻¹' {j}).indicator
        (fun y => (μ[(P ⁻¹' {i} ∩ Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | m]) y /
          (μ[(Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | m]) y) x := by
  have hmQ : MeasurableSpace.comap Q ⊤ ≤ mX := comap_top_le_iff.mpr hQ
  have hm' : m ⊔ MeasurableSpace.comap Q ⊤ ≤ mX := sup_le hm hmQ
  let p : κ → X → ℝ := fun j => μ[(P ⁻¹' {i} ∩ Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | m]
  let q : κ → X → ℝ := fun j => μ[(Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | m]
  let g : X → ℝ := fun x => ∑ j : κ, (Q ⁻¹' {j}).indicator (fun y => p j y / q j y) x
  have hp_le_q : ∀ j : κ, ∀ᵐ x ∂μ, 0 ≤ p j x ∧ p j x ≤ q j x := fun j => by
    filter_upwards [condExp_indicator_one_nonneg (m := m) (P ⁻¹' {i} ∩ Q ⁻¹' {j}),
      condExp_indicator_one_mono (m := m) ((hP i).inter (hQ j)) (hQ j)
        Set.inter_subset_right] with x h1 h2
    exact ⟨h1, h2⟩
  have hratio_bdd : ∀ j : κ, ∀ᵐ x ∂μ, 0 ≤ p j x / q j x ∧ p j x / q j x ≤ 1 := fun j => by
    filter_upwards [hp_le_q j] with x ⟨hp0, hpq⟩
    by_cases hq0 : q j x = 0
    · simp [hq0]
    · have hqpos : 0 < q j x := lt_of_le_of_ne (hp0.trans hpq) (Ne.symm hq0)
      exact ⟨div_nonneg hp0 hqpos.le, (div_le_one hqpos).mpr hpq⟩
  have hratio_mul : ∀ j : κ, (fun x => (p j x / q j x) * q j x) =ᵐ[μ] p j := fun j => by
    filter_upwards [hp_le_q j] with x ⟨hp0, hpq⟩
    by_cases hq0 : q j x = 0
    · have hpzero : p j x = 0 := le_antisymm (hq0 ▸ hpq) hp0
      simp [hq0, hpzero]
    · exact div_mul_cancel₀ _ hq0
  have hsm_ratio : ∀ j : κ, StronglyMeasurable[m] (fun y => p j y / q j y) := fun j =>
    stronglyMeasurable_condExp.div stronglyMeasurable_condExp
  have hsm_g : StronglyMeasurable[m ⊔ MeasurableSpace.comap Q ⊤] g := by
    have hg_eq : g = ∑ j : κ, (Q ⁻¹' {j}).indicator (fun y => p j y / q j y) := by
      ext x; simp [g]
    rw [hg_eq]
    refine Finset.stronglyMeasurable_sum (Finset.univ : Finset κ) fun j _ => ?_
    refine ((hsm_ratio j).mono (le_sup_left : m ≤ m ⊔ MeasurableSpace.comap Q ⊤)).indicator ?_
    have hQle : MeasurableSpace.comap Q ⊤ ≤ m ⊔ MeasurableSpace.comap Q ⊤ := le_sup_right
    exact hQle _ ⟨{j}, trivial, rfl⟩
  have hg_int : Integrable g μ := by
    refine integrable_finsetSum Finset.univ fun j _ => ?_
    refine Integrable.of_bound
      ((hsm_ratio j).mono hm |>.indicator (hQ j) |>.aestronglyMeasurable) 1 ?_
    filter_upwards [hratio_bdd j] with x ⟨h0, h1⟩
    by_cases hxj : x ∈ Q ⁻¹' {j}
    · simp only [Set.indicator_of_mem hxj, Real.norm_of_nonneg h0]
      exact h1
    · simp [hxj]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' (indicator_one_integrable (hP i))
    (fun s _ _ => hg_int.integrableOn) ?_ hsm_g.aestronglyMeasurable).symm
  intro s hs _
  obtain ⟨E, hE, rfl⟩ := measurableSet_sup_comap_iff hs
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset κ)) (Disjoint on fun j => E j ∩ Q ⁻¹' {j}) := by
    intro j₁ _ j₂ _ hne
    exact Set.disjoint_iff.mpr fun x ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩ => hne (hx1.symm.trans hx2)
  have hmeas_piece : ∀ j : κ, MeasurableSet (E j ∩ Q ⁻¹' {j}) := fun j => (hm _ (hE j)).inter (hQ j)
  have hUeq : (⋃ j : κ, E j ∩ Q ⁻¹' {j}) = ⋃ j ∈ (Finset.univ : Finset κ), E j ∩ Q ⁻¹' {j} := by
    simp
  rw [hUeq, integral_biUnion_finset Finset.univ (fun j _ => hmeas_piece j) hdisj
    (fun j _ => hg_int.integrableOn),
    integral_biUnion_finset Finset.univ (fun j _ => hmeas_piece j) hdisj
    (fun j _ => (indicator_one_integrable (hP i)).integrableOn)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg_on : Set.EqOn g (fun y => p j y / q j y) (E j ∩ Q ⁻¹' {j}) := by
    intro x ⟨_, hxj⟩
    simp only [g]
    rw [Finset.sum_eq_single j]
    · simp [hxj]
    · intro k _ hkj
      have hxk : x ∉ Q ⁻¹' {k} := fun h => hkj (h.symm.trans hxj)
      simp [hxk]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have h1_on : ∫ x in E j ∩ Q ⁻¹' {j}, g x ∂μ =
      ∫ x in E j, ((fun y => p j y / q j y) * (Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ))) x ∂μ := by
    rw [setIntegral_congr_fun (hmeas_piece j) hg_on,
      ← integral_indicator (hmeas_piece j), ← integral_indicator (hm _ (hE j))]
    congr 1 with x
    by_cases hxE : x ∈ E j <;> by_cases hxQ : x ∈ Q ⁻¹' {j} <;>
      simp [hxE, hxQ]
  rw [h1_on]
  have hmul_int : Integrable
      ((fun y => p j y / q j y) * (Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ))) μ := by
    refine Integrable.of_bound
      ((((hsm_ratio j).mono hm).aestronglyMeasurable).mul
        (indicator_one_integrable (hQ j)).aestronglyMeasurable) 1 ?_
    filter_upwards [hratio_bdd j] with x ⟨h0, h1⟩
    by_cases hxQ : x ∈ Q ⁻¹' {j}
    · simp only [Pi.mul_apply, Set.indicator_of_mem hxQ, mul_one, Real.norm_of_nonneg h0]
      exact h1
    · simp [hxQ]
  have hpull : μ[(fun y => p j y / q j y) * (Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ]
      fun y => (p j y / q j y) * q j y :=
    condExp_mul_of_stronglyMeasurable_left (hsm_ratio j) hmul_int (indicator_one_integrable (hQ j))
  calc
    ∫ x in E j, ((fun y => p j y / q j y) * (Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ))) x ∂μ
        = ∫ x in E j,
            (μ[(fun y => p j y / q j y) * (Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | m]) x ∂μ :=
          (setIntegral_condExp hm hmul_int (hE j)).symm
    _ = ∫ x in E j, (p j x / q j x) * q j x ∂μ :=
          setIntegral_congr_ae (hm _ (hE j)) (hpull.mono fun x hx _ => hx)
    _ = ∫ x in E j, p j x ∂μ :=
          setIntegral_congr_ae (hm _ (hE j)) ((hratio_mul j).mono fun x hx _ => hx)
    _ = ∫ x in E j, (P ⁻¹' {i} ∩ Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) x ∂μ :=
          setIntegral_condExp hm (indicator_one_integrable ((hP i).inter (hQ j))) (hE j)
    _ = ∫ x in E j ∩ Q ⁻¹' {j}, (P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) x ∂μ := by
          rw [← integral_indicator (hm _ (hE j)), ← integral_indicator (hmeas_piece j)]
          congr 1 with x
          by_cases hxE : x ∈ E j <;> by_cases hxQ : x ∈ Q ⁻¹' {j} <;>
            by_cases hxP : x ∈ P ⁻¹' {i} <;> simp [hxE, hxQ, hxP]

/-- General chain rule for conditional entropy:
`H((P, Q) | m) = H(Q | m) + H(P | m ⊔ comap Q ⊤)`. -/
theorem condEntropy_chain_rule {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : X → ι} {Q : X → κ}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) (hQ : ∀ j : κ, MeasurableSet (Q ⁻¹' {j}))
    (hm : m ≤ mX) :
    condEntropy μ (fun x => (P x, Q x)) m =
      condEntropy μ Q m + condEntropy μ P (m ⊔ MeasurableSpace.comap Q ⊤) := by
  have hmQ : MeasurableSpace.comap Q ⊤ ≤ mX := comap_top_le_iff.mpr hQ
  have hm' : m ⊔ MeasurableSpace.comap Q ⊤ ≤ mX := sup_le hm hmQ
  have hPQ : ∀ ij : ι × κ, MeasurableSet ((fun x => (P x, Q x)) ⁻¹' {ij}) := fun ⟨i, j⟩ => by
    have heq : (fun x => (P x, Q x)) ⁻¹' {(i, j)} = P ⁻¹' {i} ∩ Q ⁻¹' {j} := by
      ext x; simp
    rw [heq]
    exact (hP i).inter (hQ j)
  let p : ι → κ → X → ℝ := fun i j => μ[(P ⁻¹' {i} ∩ Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | m]
  let q : κ → X → ℝ := fun j => μ[(Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | m]
  have hp_le_q : ∀ i : ι, ∀ j : κ, ∀ᵐ x ∂μ, 0 ≤ p i j x ∧ p i j x ≤ q j x := fun i j => by
    filter_upwards [condExp_indicator_one_nonneg (m := m) (P ⁻¹' {i} ∩ Q ⁻¹' {j}),
      condExp_indicator_one_mono (m := m) ((hP i).inter (hQ j)) (hQ j)
        Set.inter_subset_right] with x h1 h2
    exact ⟨h1, h2⟩
  have hratio_bdd : ∀ i : ι, ∀ j : κ, ∀ᵐ x ∂μ, 0 ≤ p i j x / q j x ∧ p i j x / q j x ≤ 1 :=
    fun i j => by
      filter_upwards [hp_le_q i j] with x ⟨hp0, hpq⟩
      by_cases hq0 : q j x = 0
      · simp [hq0]
      · have hqpos : 0 < q j x := lt_of_le_of_ne (hp0.trans hpq) (Ne.symm hq0)
        exact ⟨div_nonneg hp0 hqpos.le, (div_le_one hqpos).mpr hpq⟩
  have hHP_term : ∀ i : ι,
      ∫ x, Real.negMulLog
          ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m ⊔ MeasurableSpace.comap Q ⊤]) x) ∂μ =
        ∑ j : κ, ∫ x, q j x * Real.negMulLog (p i j x / q j x) ∂μ := by
    intro i
    have hη_eq : (fun x => Real.negMulLog
        ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m ⊔ MeasurableSpace.comap Q ⊤]) x))
        =ᵐ[μ] fun x => ∑ j : κ,
          (Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) x * Real.negMulLog (p i j x / q j x) := by
      filter_upwards [condExp_sup_comap_ae_eq hP hQ hm i] with x hx
      rw [hx]
      have huniq : ∑ j : κ, (Q ⁻¹' {j}).indicator (fun y => p i j y / q j y) x =
          p i (Q x) x / q (Q x) x := by
        rw [Finset.sum_eq_single (Q x)]
        · simp
        · intro k _ hkx
          have hxk : x ∉ Q ⁻¹' {k} := fun h => hkx h.symm
          simp [hxk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [huniq]
      symm
      rw [Finset.sum_eq_single (Q x)]
      · simp
      · intro k _ hkx
        have hxk : x ∉ Q ⁻¹' {k} := fun h => hkx h.symm
        simp [hxk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hterm_int : ∀ j : κ, Integrable
        (fun x => (Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) x *
          Real.negMulLog (p i j x / q j x)) μ := fun j => by
      have hsm : StronglyMeasurable[m] (fun y => Real.negMulLog (p i j y / q j y)) :=
        Real.continuous_negMulLog.comp_stronglyMeasurable
          (stronglyMeasurable_condExp.div stronglyMeasurable_condExp)
      refine Integrable.of_bound
        ((indicator_one_integrable (hQ j)).aestronglyMeasurable.mul
          (hsm.mono hm).aestronglyMeasurable) 1 ?_
      filter_upwards [hratio_bdd i j] with x ⟨h0, h1⟩
      by_cases hxQ : x ∈ Q ⁻¹' {j}
      · simp only [Set.indicator_of_mem hxQ, one_mul]
        exact norm_negMulLog_le_one h0 h1
      · simp [hxQ]
    rw [integral_congr_ae hη_eq, integral_finsetSum _ fun j _ => hterm_int j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsm : StronglyMeasurable[m] (fun y => Real.negMulLog (p i j y / q j y)) :=
      Real.continuous_negMulLog.comp_stronglyMeasurable
        (stronglyMeasurable_condExp.div stronglyMeasurable_condExp)
    have hpull : μ[(Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) *
        (fun y => Real.negMulLog (p i j y / q j y)) | m] =ᵐ[μ]
        fun y => q j y * Real.negMulLog (p i j y / q j y) :=
      condExp_mul_of_stronglyMeasurable_right hsm (hterm_int j) (indicator_one_integrable (hQ j))
    calc
      ∫ x, (Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) x * Real.negMulLog (p i j x / q j x) ∂μ
          = ∫ x, (μ[(Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) *
              (fun y => Real.negMulLog (p i j y / q j y)) | m]) x ∂μ :=
            (integral_condExp hm).symm
      _ = ∫ x, q j x * Real.negMulLog (p i j x / q j x) ∂μ := integral_congr_ae hpull
  have hsum_p : ∀ j : κ, (fun x => ∑ i : ι, p i j x) =ᵐ[μ] q j := fun j => by
    have hce_sum : μ[∑ i : ι, (P ⁻¹' {i} ∩ Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ]
        ∑ i : ι, p i j :=
      condExp_finsetSum (fun i _ => indicator_one_integrable ((hP i).inter (hQ j))) m
    have hfun_eq : (∑ i : ι, (P ⁻¹' {i} ∩ Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ))) =
        (Q ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) := by
      ext x
      simp only [Finset.sum_apply]
      by_cases hxQ : x ∈ Q ⁻¹' {j}
      · rw [Set.indicator_of_mem hxQ, Finset.sum_eq_single (P x)]
        · simp [hxQ]
        · intro k _ hkx
          have : x ∉ P ⁻¹' {k} ∩ Q ⁻¹' {j} := fun h => hkx h.1.symm
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Set.indicator_of_notMem hxQ]
        refine Finset.sum_eq_zero fun k _ => ?_
        have : x ∉ P ⁻¹' {k} ∩ Q ⁻¹' {j} := fun h => hxQ h.2
        simp [this]
    rw [hfun_eq] at hce_sum
    filter_upwards [hce_sum] with x hx
    simpa [Finset.sum_apply] using hx.symm
  have hpt : ∀ j : κ,
      (fun x => ∑ i : ι, Real.negMulLog (p i j x)) =ᵐ[μ]
        fun x => Real.negMulLog (q j x) + ∑ i : ι, q j x * Real.negMulLog (p i j x / q j x) := by
    intro j
    have hall : ∀ᵐ x ∂μ, ∀ i : ι, 0 ≤ p i j x ∧ p i j x ≤ q j x :=
      ae_all_iff.mpr (fun i => hp_le_q i j)
    filter_upwards [hall, hsum_p j] with x hpx hsumx
    by_cases hq0 : q j x = 0
    · have hp0 : ∀ i : ι, p i j x = 0 := fun i => le_antisymm (hq0 ▸ (hpx i).2) (hpx i).1
      simp [hq0, hp0]
    · have hterm : ∀ i : ι,
          Real.negMulLog (p i j x) =
            (p i j x / q j x) * Real.negMulLog (q j x) +
              q j x * Real.negMulLog (p i j x / q j x) := fun i => by
        have hmul : p i j x = q j x * (p i j x / q j x) := (mul_div_cancel₀ _ hq0).symm
        conv_lhs => rw [hmul]
        exact Real.negMulLog_mul (q j x) (p i j x / q j x)
      calc
        ∑ i : ι, Real.negMulLog (p i j x)
            = ∑ i : ι, ((p i j x / q j x) * Real.negMulLog (q j x) +
                q j x * Real.negMulLog (p i j x / q j x)) := Finset.sum_congr rfl fun i _ => hterm i
        _ = (∑ i : ι, p i j x / q j x) * Real.negMulLog (q j x) +
              ∑ i : ι, q j x * Real.negMulLog (p i j x / q j x) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = ((∑ i : ι, p i j x) / q j x) * Real.negMulLog (q j x) +
              ∑ i : ι, q j x * Real.negMulLog (p i j x / q j x) := by
              rw [← Finset.sum_div]
        _ = Real.negMulLog (q j x) +
              ∑ i : ι, q j x * Real.negMulLog (p i j x / q j x) := by
              rw [hsumx, div_self hq0, one_mul]
  have hqη_int : ∀ i : ι, ∀ j : κ,
      Integrable (fun x => q j x * Real.negMulLog (p i j x / q j x)) μ := fun i j => by
    have hsm : StronglyMeasurable[m] (fun y => q j y * Real.negMulLog (p i j y / q j y)) :=
      stronglyMeasurable_condExp.mul
        (Real.continuous_negMulLog.comp_stronglyMeasurable
          (stronglyMeasurable_condExp.div stronglyMeasurable_condExp))
    refine Integrable.of_bound (hsm.mono hm).aestronglyMeasurable 1 ?_
    filter_upwards [condExp_indicator_one_nonneg (m := m) (Q ⁻¹' {j}),
      condExp_indicator_one_le_one (m := m) (hQ j) hm, hratio_bdd i j] with x hq0 hq1 ⟨hr0, hr1⟩
    rw [Real.norm_of_nonneg (mul_nonneg hq0 (Real.negMulLog_nonneg hr0 hr1))]
    nlinarith [negMulLog_le_one_of_mem_Icc hr0 hr1, Real.negMulLog_nonneg hr0 hr1]
  have hLHS : condEntropy μ (fun x => (P x, Q x)) m =
      ∑ j : κ, ∫ x, ∑ i : ι, Real.negMulLog (p i j x) ∂μ := by
    unfold condEntropy
    rw [integral_finsetSum _ fun ij _ => negMulLog_condExp_indicator_integrable (hPQ ij) hm]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun i _ =>
      negMulLog_condExp_indicator_integrable ((hP i).inter (hQ j)) hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : (fun x => (P x, Q x)) ⁻¹' {(i, j)} = P ⁻¹' {i} ∩ Q ⁻¹' {j} := by
      ext x; simp
    simp only [heq]
  have hRHS1 : condEntropy μ Q m = ∑ j : κ, ∫ x, Real.negMulLog (q j x) ∂μ := by
    unfold condEntropy
    exact integral_finsetSum _ fun j _ => negMulLog_condExp_indicator_integrable (hQ j) hm
  have hRHS2 : condEntropy μ P (m ⊔ MeasurableSpace.comap Q ⊤) =
      ∑ j : κ, ∑ i : ι, ∫ x, q j x * Real.negMulLog (p i j x / q j x) ∂μ := by
    unfold condEntropy
    rw [integral_finsetSum _ fun i _ => negMulLog_condExp_indicator_integrable (hP i) hm']
    simp_rw [hHP_term]
    exact Finset.sum_comm
  rw [hLHS, hRHS1, hRHS2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_congr_ae (hpt j),
    integral_add (negMulLog_condExp_indicator_integrable (hQ j) hm)
      (integrable_finsetSum _ fun i _ => hqη_int i j),
    integral_finsetSum _ fun i _ => hqη_int i j]

/-- Chain rule for Shannon entropy: `H(P, Q) = H(Q) + H(P | comap Q ⊤)`. -/
theorem shannonEntropy_prod {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : X → ι} {Q : X → κ}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) (hQ : ∀ j : κ, MeasurableSet (Q ⁻¹' {j})) :
    shannonEntropy μ (fun x => (P x, Q x)) =
      shannonEntropy μ Q + condEntropy μ P (MeasurableSpace.comap Q ⊤) := by
  have hPQ : ∀ ij : ι × κ, MeasurableSet ((fun x => (P x, Q x)) ⁻¹' {ij}) := fun ⟨i, j⟩ => by
    have heq : (fun x => (P x, Q x)) ⁻¹' {(i, j)} = P ⁻¹' {i} ∩ Q ⁻¹' {j} := by ext x; simp
    rw [heq]; exact (hP i).inter (hQ j)
  rw [← condEntropy_bot hPQ, ← condEntropy_bot hQ, condEntropy_chain_rule hP hQ bot_le, bot_sup_eq]

omit [IsProbabilityMeasure μ] in
/-- Reindexing the codomain of a partition by an equivalence leaves `condEntropy` unchanged. -/
theorem condEntropy_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (P : X → ι) :
    condEntropy μ (e ∘ P) m = condEntropy μ P m := by
  unfold condEntropy
  congr 1 with x
  refine Fintype.sum_equiv e.symm _ _ fun j => ?_
  have heq : (e ∘ P) ⁻¹' {j} = P ⁻¹' {e.symm j} := by
    ext y; simp [Equiv.eq_symm_apply]
  rw [heq]

omit [IsProbabilityMeasure μ] in
/-- Symmetry of conditional entropy for paired partitions. -/
theorem condEntropy_prod_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : X → ι) (Q : X → κ) :
    condEntropy μ (fun x => (P x, Q x)) m = condEntropy μ (fun x => (Q x, P x)) m :=
  condEntropy_comp_equiv (m := m) (Equiv.prodComm κ ι) (fun x => (Q x, P x))

/-- Monotonicity of `condEntropy` in the partition σ-algebra: if `comap P₁ ⊤ ≤ comap P₂ ⊤`,
then `H(P₁ | m) ≤ H(P₂ | m)`. -/
theorem condEntropy_mono_comap {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P₁ : X → ι₁} {P₂ : X → ι₂}
    (hP₁ : ∀ i : ι₁, MeasurableSet (P₁ ⁻¹' {i})) (hP₂ : ∀ j : ι₂, MeasurableSet (P₂ ⁻¹' {j}))
    (hm : m ≤ mX) (hle : MeasurableSpace.comap P₁ ⊤ ≤ MeasurableSpace.comap P₂ ⊤) :
    condEntropy μ P₁ m ≤ condEntropy μ P₂ m := by
  have h1 : condEntropy μ (fun x => (P₂ x, P₁ x)) m =
      condEntropy μ P₁ m + condEntropy μ P₂ (m ⊔ MeasurableSpace.comap P₁ ⊤) :=
    condEntropy_chain_rule hP₂ hP₁ hm
  have h2 : condEntropy μ (fun x => (P₁ x, P₂ x)) m =
      condEntropy μ P₂ m + condEntropy μ P₁ (m ⊔ MeasurableSpace.comap P₂ ⊤) :=
    condEntropy_chain_rule hP₁ hP₂ hm
  have h0 : condEntropy μ P₁ (m ⊔ MeasurableSpace.comap P₂ ⊤) = 0 :=
    condEntropy_eq_zero_of_comap_le (sup_le hm (comap_top_le_iff.mpr hP₂)) (hle.trans le_sup_right)
  have hnn : 0 ≤ condEntropy μ P₂ (m ⊔ MeasurableSpace.comap P₁ ⊤) :=
    condEntropy_nonneg hP₂ (sup_le hm (comap_top_le_iff.mpr hP₁))
  have hcomm := condEntropy_prod_comm (μ := μ) (m := m) P₂ P₁
  linarith

/-- Two finite measurable partitions generating the same σ-algebra have equal conditional entropy. -/
theorem condEntropy_congr_comap {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P₁ : X → ι₁} {P₂ : X → ι₂}
    (hP₁ : ∀ i : ι₁, MeasurableSet (P₁ ⁻¹' {i})) (hP₂ : ∀ j : ι₂, MeasurableSet (P₂ ⁻¹' {j}))
    (hm : m ≤ mX) (heq : MeasurableSpace.comap P₁ ⊤ = MeasurableSpace.comap P₂ ⊤) :
    condEntropy μ P₁ m = condEntropy μ P₂ m :=
  le_antisymm (condEntropy_mono_comap hP₁ hP₂ hm heq.le) (condEntropy_mono_comap hP₂ hP₁ hm heq.ge)

/-- Monotonicity of `shannonEntropy` in the generated σ-algebra. -/
theorem shannonEntropy_mono_comap {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P₁ : X → ι₁} {P₂ : X → ι₂}
    (hP₁ : ∀ i : ι₁, MeasurableSet (P₁ ⁻¹' {i})) (hP₂ : ∀ j : ι₂, MeasurableSet (P₂ ⁻¹' {j}))
    (hle : MeasurableSpace.comap P₁ ⊤ ≤ MeasurableSpace.comap P₂ ⊤) :
    shannonEntropy μ P₁ ≤ shannonEntropy μ P₂ := by
  rw [← condEntropy_bot hP₁, ← condEntropy_bot hP₂]
  exact condEntropy_mono_comap hP₁ hP₂ bot_le hle

/-- Congruence of `shannonEntropy` under equal generated σ-algebras. -/
theorem shannonEntropy_congr_comap {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P₁ : X → ι₁} {P₂ : X → ι₂}
    (hP₁ : ∀ i : ι₁, MeasurableSet (P₁ ⁻¹' {i})) (hP₂ : ∀ j : ι₂, MeasurableSet (P₂ ⁻¹' {j}))
    (heq : MeasurableSpace.comap P₁ ⊤ = MeasurableSpace.comap P₂ ⊤) :
    shannonEntropy μ P₁ = shannonEntropy μ P₂ :=
  le_antisymm (shannonEntropy_mono_comap hP₁ hP₂ heq.le) (shannonEntropy_mono_comap hP₂ hP₁ heq.ge)

/-- Subadditivity of conditional entropy for a pair of partitions. -/
theorem condEntropy_subadd_prod {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : X → ι} {Q : X → κ}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) (hQ : ∀ j : κ, MeasurableSet (Q ⁻¹' {j}))
    (hm : m ≤ mX) :
    condEntropy μ (fun x => (P x, Q x)) m ≤ condEntropy μ P m + condEntropy μ Q m := by
  rw [condEntropy_chain_rule hP hQ hm]
  have hle : condEntropy μ P (m ⊔ MeasurableSpace.comap Q ⊤) ≤ condEntropy μ P m :=
    condEntropy_anti hP le_sup_left (sup_le hm (comap_top_le_iff.mpr hQ))
  linarith

/-- Conditional expectation commutes with a measure-preserving measurable automorphism. -/
private lemma condExp_comp_measurePreserving {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    (hm : m ≤ mX) {f : X → ℝ} (hf : Integrable f μ) :
    μ[f ∘ T | MeasurableSpace.comap T m] =ᵐ[μ] (μ[f | m]) ∘ T := by
  have hTm : MeasurableSpace.comap T m ≤ mX :=
    (MeasurableSpace.comap_mono hm).trans T.measurable.comap_le
  have hfT : Integrable (f ∘ T) μ := hT.integrable_comp_emb T.measurableEmbedding |>.mpr hf
  have hceT_int : Integrable ((μ[f | m]) ∘ T) μ :=
    hT.integrable_comp_emb T.measurableEmbedding |>.mpr integrable_condExp
  have hsm : StronglyMeasurable[MeasurableSpace.comap T m] ((μ[f | m]) ∘ T) :=
    stronglyMeasurable_condExp.comp_measurable (Measurable.of_comap_le le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hTm hfT
    (fun s _ _ => hceT_int.integrableOn) ?_ hsm.aestronglyMeasurable).symm
  intro s hs _
  rcases hs with ⟨t, ht, rfl⟩
  simp only [Function.comp_apply]
  rw [hT.setIntegral_preimage_emb T.measurableEmbedding (μ[f | m]) t,
      hT.setIntegral_preimage_emb T.measurableEmbedding f t]
  exact setIntegral_condExp hm hf ht

/-- Invariance of conditional entropy under a measure-preserving automorphism `T : X ≃ᵐ X`. -/
theorem condEntropy_measurePreserving {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {ι : Type*} [Fintype ι] {P : X → ι} (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i}))
    (hm : m ≤ mX) :
    condEntropy μ (P ∘ T) (MeasurableSpace.comap T m) = condEntropy μ P m := by
  have hTm : MeasurableSpace.comap T m ≤ mX :=
    (MeasurableSpace.comap_mono hm).trans T.measurable.comap_le
  have hPT : ∀ i : ι, MeasurableSet ((P ∘ T) ⁻¹' {i}) := fun i => T.measurable (hP i)
  unfold condEntropy
  rw [integral_finsetSum _ fun i _ => negMulLog_condExp_indicator_integrable (hPT i) hTm,
      integral_finsetSum _ fun i _ => negMulLog_condExp_indicator_integrable (hP i) hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hind : ((P ∘ T) ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) =
      ((P ⁻¹' {i}).indicator (fun _ => (1 : ℝ))) ∘ T := by
    ext x; rfl
  have hce : μ[((P ∘ T) ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap T m] =ᵐ[μ]
      (μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m]) ∘ T := by
    rw [hind]
    exact condExp_comp_measurePreserving hT hm (indicator_one_integrable (hP i))
  have hcongr : (fun x => Real.negMulLog
      ((μ[((P ∘ T) ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap T m]) x)) =ᵐ[μ]
      fun x => Real.negMulLog ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m]) (T x)) := by
    filter_upwards [hce] with x hx
    simp [hx]
  rw [integral_congr_ae hcongr,
      hT.integral_comp T.measurableEmbedding
        (fun y => Real.negMulLog ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m]) y))]

/-- Invariance of Shannon entropy under a measure-preserving automorphism. -/
theorem shannonEntropy_measurePreserving {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {ι : Type*} [Fintype ι] {P : X → ι} (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    shannonEntropy μ (P ∘ T) = shannonEntropy μ P := by
  have hPT : ∀ i : ι, MeasurableSet ((P ∘ T) ⁻¹' {i}) := fun i => T.measurable (hP i)
  rw [← condEntropy_bot hPT, ← condEntropy_bot hP]
  simpa using condEntropy_measurePreserving hT hP bot_le

/-- Upward martingale convergence for conditional entropy along an increasing sequence
of sub-σ-algebras `m_seq k ↑ ⨆ k, m_seq k`. -/
theorem condEntropy_tendsto_iSup {ι : Type*} [Fintype ι] {P : X → ι}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i}))
    (m_seq : ℕ → MeasurableSpace X) (hm_mono : Monotone m_seq) (hm_le : ∀ k, m_seq k ≤ mX) :
    Tendsto (fun k => condEntropy μ P (m_seq k)) atTop (nhds (condEntropy μ P (⨆ k, m_seq k))) := by
  let ℱ : Filtration ℕ mX := ⟨m_seq, hm_mono, hm_le⟩
  have hm_sup : (⨆ k, m_seq k) ≤ mX := iSup_le hm_le
  have hterm : ∀ i : ι,
      Tendsto (fun k => ∫ x, Real.negMulLog
          ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m_seq k]) x) ∂μ)
        atTop
        (nhds (∫ x, Real.negMulLog
          ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | ⨆ k, m_seq k]) x) ∂μ)) := by
    intro i
    let f : X → ℝ := (P ⁻¹' {i}).indicator (fun _ => (1 : ℝ))
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => Real.continuous_negMulLog.comp_aestronglyMeasurable
        (stronglyMeasurable_condExp.mono (hm_le k)).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) ?_ ?_
    · intro k
      filter_upwards [condExp_indicator_one_nonneg (m := m_seq k) (P ⁻¹' {i}),
        condExp_indicator_one_le_one (m := m_seq k) (hP i) (hm_le k)] with x hx0 hx1
      exact norm_negMulLog_le_one hx0 hx1
    · have hae := MeasureTheory.tendsto_ae_condExp (μ := μ) (ℱ := ℱ) f
      filter_upwards [hae] with x hx
      exact (Real.continuous_negMulLog.tendsto _).comp hx
  have hsum := tendsto_finset_sum_real (Finset.univ : Finset ι) fun i _ => hterm i
  have htarget : condEntropy μ P (⨆ k, m_seq k) =
      ∑ i : ι, ∫ x, Real.negMulLog
        ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | ⨆ k, m_seq k]) x) ∂μ := by
    unfold condEntropy
    exact integral_finsetSum _ fun i _ => negMulLog_condExp_indicator_integrable (hP i) hm_sup
  rw [htarget]
  refine hsum.congr fun k => ?_
  unfold condEntropy
  exact (integral_finsetSum _ fun i _ =>
    negMulLog_condExp_indicator_integrable (hP i) (hm_le k)).symm

end CondEntropyBasic

/-! ### 3. Partition joins, subadditivity, and finite-box approximation -/

section PartitionJoinHelpers

variable {G : Type*} [CommGroup G]
variable {X : Type*} {m : MeasurableSpace X} {mX : MeasurableSpace X}
  {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma measurableSet_preimage_partitionJoin {α : AbelianMPS G X μ} (S : Finset G)
    {ι : Type*} [Fintype ι] {P : X → ι} (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i}))
    (f : S → ι) :
    MeasurableSet ((partitionJoin α S P) ⁻¹' {f}) := by
  have heq : (partitionJoin α S P) ⁻¹' {f} =
      ⋂ s : S, (fun x => P (α.act s.1 x)) ⁻¹' {f s} := by
    ext x
    simp [partitionJoin, funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun s => (α.act s.1).measurable (hP (f s))

omit [IsProbabilityMeasure μ] in
/-- The σ-algebra generated by `partitionJoin α S P` is `⨆ s ∈ S, comap (P ∘ α.act s) ⊤`. -/
lemma comap_partitionJoin {α : AbelianMPS G X μ} (S : Finset G)
    {ι : Type*} [Fintype ι] (P : X → ι) :
    MeasurableSpace.comap (partitionJoin α S P) ⊤ =
      ⨆ s ∈ S, MeasurableSpace.comap (fun x => P (α.act s x)) ⊤ := by
  classical
  apply le_antisymm
  · rw [comap_top_le_iff]
    intro f
    have heq : (partitionJoin α S P) ⁻¹' {f} =
        ⋂ s : S, (fun x => P (α.act s.1 x)) ⁻¹' {f s} := by
      ext x
      simp [partitionJoin, funext_iff]
    rw [heq]
    refine MeasurableSet.iInter fun s => ?_
    have hle : MeasurableSpace.comap (fun x => P (α.act s.1 x)) ⊤ ≤
        ⨆ t ∈ S, MeasurableSpace.comap (fun x => P (α.act t x)) ⊤ :=
      le_iSup₂_of_le s.1 s.2 le_rfl
    exact hle _ ⟨{f s}, trivial, rfl⟩
  · refine iSup₂_le fun s hs => ?_
    have hcomp : (fun x => P (α.act s x)) = (fun f : S → ι => f ⟨s, hs⟩) ∘ partitionJoin α S P := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top

omit [IsProbabilityMeasure μ] in
lemma comap_partitionJoin_le {α : AbelianMPS G X μ} (S : Finset G)
    {ι : Type*} [Fintype ι] {P : X → ι} (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    MeasurableSpace.comap (partitionJoin α S P) ⊤ ≤ mX := by
  classical
  exact comap_top_le_iff.mpr (measurableSet_preimage_partitionJoin S hP)

omit [IsProbabilityMeasure μ] in
lemma comap_prod_top {ι κ : Type*} [Fintype ι] [Fintype κ] (P : X → ι) (Q : X → κ) :
    MeasurableSpace.comap (fun x => (P x, Q x)) ⊤ =
      MeasurableSpace.comap P ⊤ ⊔ MeasurableSpace.comap Q ⊤ := by
  apply le_antisymm
  · rw [comap_top_le_iff]
    rintro ⟨i, j⟩
    have heq : (fun x => (P x, Q x)) ⁻¹' {(i, j)} = P ⁻¹' {i} ∩ Q ⁻¹' {j} := by ext x; simp
    rw [heq]
    have hL : MeasurableSpace.comap P ⊤ ≤
        MeasurableSpace.comap P ⊤ ⊔ MeasurableSpace.comap Q ⊤ := le_sup_left
    have hR : MeasurableSpace.comap Q ⊤ ≤
        MeasurableSpace.comap P ⊤ ⊔ MeasurableSpace.comap Q ⊤ := le_sup_right
    exact (hL _ ⟨{i}, trivial, rfl⟩).inter (hR _ ⟨{j}, trivial, rfl⟩)
  · refine sup_le ?_ ?_
    · have : P = Prod.fst ∘ (fun x => (P x, Q x)) := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono le_top
    · have : Q = Prod.snd ∘ (fun x => (P x, Q x)) := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono le_top

/-- Subadditivity of conditional entropy for a partition join:
`H(Q_S | m) ≤ ∑ s ∈ S, H(Q ∘ α.act s | m)`. -/
theorem condEntropy_partitionJoin_le_sum {α : AbelianMPS G X μ} [DecidableEq G] (S : Finset G)
    {ι : Type*} [Fintype ι] {Q : X → ι} (hQ : ∀ i : ι, MeasurableSet (Q ⁻¹' {i}))
    (hm : m ≤ mX) :
    condEntropy μ (partitionJoin α S Q) m ≤
      ∑ s ∈ S, condEntropy μ (fun x => Q (α.act s x)) m := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hle : condEntropy μ (partitionJoin α ∅ Q) m ≤
        shannonEntropy μ (partitionJoin α ∅ Q) :=
      condEntropy_le_shannonEntropy (measurableSet_preimage_partitionJoin ∅ hQ) hm
    have hcard : Fintype.card ((∅ : Finset G) → ι) = 1 := by simp
    have hlog : shannonEntropy μ (partitionJoin α ∅ Q) ≤ Real.log (1 : ℝ) := by
      simpa [hcard] using shannonEntropy_le_log_card (measurableSet_preimage_partitionJoin ∅ hQ)
    rw [Real.log_one] at hlog
    exact hle.trans hlog
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hQa : ∀ i : ι, MeasurableSet ((fun x => Q (α.act a x)) ⁻¹' {i}) :=
      fun i => (α.act a).measurable (hQ i)
    have hQS : ∀ f : S → ι, MeasurableSet ((partitionJoin α S Q) ⁻¹' {f}) :=
      measurableSet_preimage_partitionJoin S hQ
    have hcomap : MeasurableSpace.comap (partitionJoin α (insert a S) Q) ⊤ =
        MeasurableSpace.comap (fun x => (Q (α.act a x), partitionJoin α S Q x)) ⊤ := by
      rw [comap_partitionJoin, comap_prod_top, comap_partitionJoin]
      apply le_antisymm
      · refine iSup₂_le fun s hs => ?_
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact le_sup_left
        · exact le_trans
            (le_iSup₂ (f := fun s (_ : s ∈ S) =>
              MeasurableSpace.comap (fun x => Q (α.act s x)) ⊤) s hs')
            le_sup_right
      · refine sup_le (le_iSup₂_of_le a (Finset.mem_insert_self a S) le_rfl) ?_
        exact iSup₂_le fun s hs => le_iSup₂_of_le s (Finset.mem_insert_of_mem hs) le_rfl
    have hpair_meas : ∀ p : ι × (S → ι),
        MeasurableSet ((fun x => (Q (α.act a x), partitionJoin α S Q x)) ⁻¹' {p}) := fun ⟨i, f⟩ => by
      have heq : (fun x => (Q (α.act a x), partitionJoin α S Q x)) ⁻¹' {(i, f)} =
          (fun x => Q (α.act a x)) ⁻¹' {i} ∩ (partitionJoin α S Q) ⁻¹' {f} := by ext x; simp
      rw [heq]; exact (hQa i).inter (hQS f)
    rw [condEntropy_congr_comap (measurableSet_preimage_partitionJoin (insert a S) hQ)
      hpair_meas hm hcomap]
    calc
      condEntropy μ (fun x => (Q (α.act a x), partitionJoin α S Q x)) m
          ≤ condEntropy μ (fun x => Q (α.act a x)) m + condEntropy μ (partitionJoin α S Q) m :=
            condEntropy_subadd_prod hQa hQS hm
      _ ≤ condEntropy μ (fun x => Q (α.act a x)) m +
            ∑ s ∈ S, condEntropy μ (fun x => Q (α.act s x)) m := by linarith

/-- Subadditivity of conditional entropy for joins:
`H(Q_S | Q'_S) ≤ |S| * H(Q | Q')`. -/
theorem condEntropy_subadd {α : AbelianMPS G X μ} [DecidableEq G] (S : Finset G)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Q : X → ι} {Q' : X → κ}
    (hQ : ∀ i : ι, MeasurableSet (Q ⁻¹' {i})) (hQ' : ∀ j : κ, MeasurableSet (Q' ⁻¹' {j})) :
    condEntropy μ (partitionJoin α S Q) (MeasurableSpace.comap (partitionJoin α S Q') ⊤) ≤
      (S.card : ℝ) * condEntropy μ Q (MeasurableSpace.comap Q' ⊤) := by
  have hmS : MeasurableSpace.comap (partitionJoin α S Q') ⊤ ≤ mX :=
    comap_partitionJoin_le S hQ'
  have h1 := condEntropy_partitionJoin_le_sum (α := α) S hQ hmS
  have hterm : ∀ s ∈ S,
      condEntropy μ (fun x => Q (α.act s x)) (MeasurableSpace.comap (partitionJoin α S Q') ⊤) ≤
        condEntropy μ Q (MeasurableSpace.comap Q' ⊤) := by
    intro s hs
    have hle : MeasurableSpace.comap (fun x => Q' (α.act s x)) ⊤ ≤
        MeasurableSpace.comap (partitionJoin α S Q') ⊤ := by
      rw [comap_partitionJoin]
      exact le_iSup₂_of_le s hs le_rfl
    have hQs : ∀ i : ι, MeasurableSet ((fun x => Q (α.act s x)) ⁻¹' {i}) :=
      fun i => (α.act s).measurable (hQ i)
    calc
      condEntropy μ (fun x => Q (α.act s x)) (MeasurableSpace.comap (partitionJoin α S Q') ⊤)
          ≤ condEntropy μ (fun x => Q (α.act s x))
              (MeasurableSpace.comap (fun x => Q' (α.act s x)) ⊤) :=
            condEntropy_anti hQs hle hmS
      _ = condEntropy μ (Q ∘ α.act s)
            (MeasurableSpace.comap (α.act s) (MeasurableSpace.comap Q' ⊤)) := by
            rw [MeasurableSpace.comap_comp]
            rfl
      _ = condEntropy μ Q (MeasurableSpace.comap Q' ⊤) :=
            condEntropy_measurePreserving (α.mp s) hQ (comap_top_le_iff.mpr hQ')
  calc
    condEntropy μ (partitionJoin α S Q) (MeasurableSpace.comap (partitionJoin α S Q') ⊤)
        ≤ ∑ s ∈ S, condEntropy μ (fun x => Q (α.act s x))
            (MeasurableSpace.comap (partitionJoin α S Q') ⊤) := h1
    _ ≤ ∑ _s ∈ S, condEntropy μ Q (MeasurableSpace.comap Q' ⊤) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * condEntropy μ Q (MeasurableSpace.comap Q' ⊤) := by
          simp [nsmul_eq_mul]

/-- Symmetric cube `[-K, K]^r` in `ℤ^r`. -/
def cubeBox (r K : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun _ : Fin r => Finset.Icc (-(K : ℤ)) (K : ℤ)

lemma cubeBox_mono {r : ℕ} : Monotone (cubeBox r) := by
  intro K₁ K₂ hK v hv
  simp only [cubeBox, Fintype.mem_piFinset, Finset.mem_Icc] at hv ⊢
  intro j
  have h1 := (hv j).1
  have h2 := (hv j).2
  have hK' : (K₁ : ℤ) ≤ (K₂ : ℤ) := Int.ofNat_le.mpr hK
  exact ⟨by linarith, by linarith⟩

/-- Approximation lemma: if `Q` is measurable w.r.t. `⨆ v : Fin r → ℤ, comap (P ∘ T^v) ⊤`,
then for every `ε > 0` there exists `K ≥ 1` such that `H(Q | P_{[-K, K]^r}) < ε`. -/
theorem condEntropy_approx_cube {r : ℕ}
    (α : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : X → ι} {Q : X → κ}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i}))
    (hQ_le : MeasurableSpace.comap Q ⊤ ≤
      ⨆ v : Fin r → ℤ, MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd v) x)) ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧
      condEntropy μ Q
        (MeasurableSpace.comap
          (partitionJoin α ((cubeBox r K).image Multiplicative.ofAdd) P) ⊤) < ε := by
  let m_seq : ℕ → MeasurableSpace X := fun K =>
    MeasurableSpace.comap (partitionJoin α ((cubeBox r K).image Multiplicative.ofAdd) P) ⊤
  have hm_mono : Monotone m_seq := by
    intro K₁ K₂ hK
    simp only [m_seq, comap_partitionJoin]
    refine iSup₂_le fun g hg => ?_
    exact le_iSup₂_of_le g (Finset.image_subset_image (cubeBox_mono hK) hg) le_rfl
  have hm_le : ∀ K, m_seq K ≤ mX := fun K => comap_partitionJoin_le _ hP
  have hsup_eq : (⨆ K : ℕ, m_seq K) =
      ⨆ v : Fin r → ℤ, MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd v) x)) ⊤ := by
    apply le_antisymm
    · refine iSup_le fun K => ?_
      simp only [m_seq, comap_partitionJoin]
      refine iSup₂_le fun g hg => ?_
      rcases Finset.mem_image.mp hg with ⟨v, _, rfl⟩
      exact le_iSup (fun v : Fin r → ℤ =>
        MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd v) x)) ⊤) v
    · refine iSup_le fun v => ?_
      let K : ℕ := Finset.univ.sup fun j : Fin r => (v j).natAbs
      have hvK : v ∈ cubeBox r K := by
        simp only [cubeBox, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        have hle : (v j).natAbs ≤ K :=
          Finset.le_sup (f := fun j : Fin r => (v j).natAbs) (Finset.mem_univ j)
        have hle' : ((v j).natAbs : ℤ) ≤ (K : ℤ) := Int.ofNat_le.mpr hle
        exact ⟨by linarith [neg_abs_le (v j), Int.natCast_natAbs (v j)],
               by linarith [le_abs_self (v j), Int.natCast_natAbs (v j)]⟩
      have hmem : Multiplicative.ofAdd v ∈ (cubeBox r K).image Multiplicative.ofAdd :=
        Finset.mem_image.mpr ⟨v, hvK, rfl⟩
      refine le_trans ?_ (le_iSup m_seq K)
      simp only [m_seq, comap_partitionJoin]
      exact le_iSup₂_of_le (Multiplicative.ofAdd v) hmem le_rfl
  have hQ_meas : ∀ j : κ, MeasurableSet (Q ⁻¹' {j}) := by
    have hsup_le : (⨆ K : ℕ, m_seq K) ≤ mX := iSup_le hm_le
    exact comap_top_le_iff.mp (hQ_le.trans (hsup_eq ▸ hsup_le))
  have htend : Tendsto (fun K => condEntropy μ Q (m_seq K)) atTop
      (nhds (condEntropy μ Q (⨆ K : ℕ, m_seq K))) :=
    condEntropy_tendsto_iSup hQ_meas m_seq hm_mono hm_le
  have hzero : condEntropy μ Q (⨆ K : ℕ, m_seq K) = 0 :=
    condEntropy_eq_zero_of_comap_le (iSup_le hm_le) (hsup_eq.symm ▸ hQ_le)
  rw [hzero] at htend
  have hev : ∀ᶠ K in atTop, condEntropy μ Q (m_seq K) < ε :=
    htend.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  exact ⟨max K₀ 1, le_max_right K₀ 1, hK₀ (max K₀ 1) (le_max_left K₀ 1)⟩

end PartitionJoinHelpers

/-! ### 4. Reverse-lexicographic order and entropy identity (display (20)) -/

section RevLexEntropy

/-- Reverse lexicographic strict order on `ℤ^{d+1}`: `u < v` iff `u j < v j` at the largest
index `j : Fin (d + 1)` where `u j ≠ v j`. -/
def revLexLt {d : ℕ} (u v : Fin (d + 1) → ℤ) : Prop :=
  ∃ j : Fin (d + 1), u j < v j ∧ ∀ k : Fin (d + 1), j < k → u k = v k

lemma revLexLt_irrefl {d : ℕ} (u : Fin (d + 1) → ℤ) : ¬ revLexLt u u := by
  rintro ⟨j, hj, _⟩
  exact lt_irrefl _ hj

lemma revLexLt_trans {d : ℕ} {u v w : Fin (d + 1) → ℤ}
    (huv : revLexLt u v) (hvw : revLexLt v w) : revLexLt u w := by
  rcases huv with ⟨j₁, hj₁, hEq₁⟩
  rcases hvw with ⟨j₂, hj₂, hEq₂⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · refine ⟨j₂, ?_, fun k hk => (hEq₁ k (hlt.trans hk)).trans (hEq₂ k hk)⟩
    rw [hEq₁ j₂ hlt]
    exact hj₂
  · exact ⟨j₁, hj₁.trans hj₂, fun k hk => (hEq₁ k hk).trans (hEq₂ k hk)⟩
  · refine ⟨j₁, ?_, fun k hk => (hEq₁ k hk).trans (hEq₂ k (hgt.trans hk))⟩
    rw [← hEq₂ j₁ hgt]
    exact hj₁

lemma revLexLt_asymm {d : ℕ} {u v : Fin (d + 1) → ℤ} (h : revLexLt u v) : ¬ revLexLt v u :=
  fun h' => revLexLt_irrefl u (revLexLt_trans h h')

lemma revLexLt_trichotomous {d : ℕ} {u v : Fin (d + 1) → ℤ} (hne : u ≠ v) :
    revLexLt u v ∨ revLexLt v u := by
  classical
  let D : Finset (Fin (d + 1)) := Finset.univ.filter fun j => u j ≠ v j
  have hD : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext j
    have : j ∉ D := h ▸ Finset.notMem_empty j
    simpa [D] using this
  let j₀ := D.max' hD
  have hj₀_mem : j₀ ∈ D := Finset.max'_mem D hD
  have hj₀_ne : u j₀ ≠ v j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hEq : ∀ k : Fin (d + 1), j₀ < k → u k = v k := by
    intro k hk
    by_contra hne_k
    have hkD : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne_k⟩
    exact not_le_of_gt hk (Finset.le_max' D k hkD)
  rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
  · exact Or.inl ⟨j₀, hlt, hEq⟩
  · exact Or.inr ⟨j₀, hgt, fun k hk => (hEq k hk).symm⟩

lemma revLexLt_add_right {d : ℕ} (u v w : Fin (d + 1) → ℤ) :
    revLexLt (u + w) (v + w) ↔ revLexLt u v := by
  simp only [revLexLt, Pi.add_apply, add_lt_add_iff_right, add_left_inj]

lemma revLexLt_sub_zero {d : ℕ} (u v : Fin (d + 1) → ℤ) :
    revLexLt (u - v) 0 ↔ revLexLt u v := by
  have := revLexLt_add_right (u - v) 0 v
  simpa using this.symm

lemma revLexLt_of_last_lt {d : ℕ} {u v : Fin (d + 1) → ℤ}
    (h : u (Fin.last d) < v (Fin.last d)) : revLexLt u v :=
  ⟨Fin.last d, h, fun k hk => (not_lt_of_ge (Fin.le_last k) hk).elim⟩

private lemma exists_revLexMax {d : ℕ} (S : Finset (Fin (d + 1) → ℤ)) (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, w ≠ v → revLexLt w v := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a S ha ih =>
    by_cases hSe : S.Nonempty
    · obtain ⟨v, hvS, hvmax⟩ := ih hSe
      have hav : a ≠ v := fun h => ha (h ▸ hvS)
      rcases revLexLt_trichotomous hav with hlt | hgt
      · refine ⟨v, Finset.mem_insert_of_mem hvS, fun w hw hwv => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · exact hlt
        · exact hvmax w hwS hwv
      · refine ⟨a, Finset.mem_insert_self a S, fun w hw hwa => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · exact (hwa rfl).elim
        · by_cases hwv : w = v
          · exact hwv ▸ hgt
          · exact revLexLt_trans (hvmax w hwS hwv) hgt
    · rw [Finset.not_nonempty_iff_eq_empty] at hSe
      subst hSe
      refine ⟨a, Finset.mem_singleton_self a, fun w hw hwa => ?_⟩
      exact (hwa (Finset.mem_singleton.mp hw)).elim

variable {X : Type*} {m : MeasurableSpace X} {mX : MeasurableSpace X}
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Chain rule for `partitionJoin` in reverse-lexicographic order. -/
theorem condEntropy_partitionJoin_revLex {d : ℕ}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    (S : Finset (Fin (d + 1) → ℤ))
    {ι : Type*} [Fintype ι] {P : X → ι} (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i}))
    (hm : m ≤ mX) :
    condEntropy μ (partitionJoin α (S.image Multiplicative.ofAdd) P) m =
      ∑ v ∈ S, condEntropy μ (fun x => P (α.act (Multiplicative.ofAdd v) x))
        (m ⊔ ⨆ (w ∈ S) (_ : revLexLt w v),
          MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd w) x)) ⊤) := by
  classical
  suffices ∀ n : ℕ, ∀ S : Finset (Fin (d + 1) → ℤ), S.card = n →
      condEntropy μ (partitionJoin α (S.image Multiplicative.ofAdd) P) m =
        ∑ v ∈ S, condEntropy μ (fun x => P (α.act (Multiplicative.ofAdd v) x))
          (m ⊔ ⨆ (w ∈ S) (_ : revLexLt w v),
            MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd w) x)) ⊤) by
    exact this S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard
    by_cases hSe : S.Nonempty
    · obtain ⟨vmax, hvmaxS, hvmax⟩ := exists_revLexMax S hSe
      let S' := S.erase vmax
      have hS'_card : S'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hvmaxS
      have hS_eq : insert vmax S' = S := Finset.insert_erase hvmaxS
      have hnotmem : vmax ∉ S' := Finset.notMem_erase vmax S
      have himg_eq : S.image Multiplicative.ofAdd =
          insert (Multiplicative.ofAdd vmax) (S'.image Multiplicative.ofAdd) := by
        rw [← hS_eq, Finset.image_insert]
      have hPmax : ∀ i : ι,
          MeasurableSet ((fun x => P (α.act (Multiplicative.ofAdd vmax) x)) ⁻¹' {i}) :=
        fun i => (α.act (Multiplicative.ofAdd vmax)).measurable (hP i)
      have hPS' : ∀ f : (S'.image Multiplicative.ofAdd) → ι,
          MeasurableSet ((partitionJoin α (S'.image Multiplicative.ofAdd) P) ⁻¹' {f}) :=
        measurableSet_preimage_partitionJoin _ hP
      have hcomap_pair :
          MeasurableSpace.comap (partitionJoin α (S.image Multiplicative.ofAdd) P) ⊤ =
          MeasurableSpace.comap
            (fun x => (P (α.act (Multiplicative.ofAdd vmax) x),
              partitionJoin α (S'.image Multiplicative.ofAdd) P x)) ⊤ := by
        rw [himg_eq, comap_partitionJoin, comap_prod_top, comap_partitionJoin]
        apply le_antisymm
        · refine iSup₂_le fun g hg => ?_
          rcases Finset.mem_insert.mp hg with rfl | hg'
          · exact le_sup_left
          · exact le_trans
              (le_iSup₂ (f := fun g (_ : g ∈ S'.image Multiplicative.ofAdd) =>
                MeasurableSpace.comap (fun x => P (α.act g x)) ⊤) g hg')
              le_sup_right
        · refine sup_le (le_iSup₂_of_le _ (Finset.mem_insert_self _ _) le_rfl) ?_
          exact iSup₂_le fun g hg => le_iSup₂_of_le g (Finset.mem_insert_of_mem hg) le_rfl
      have hpair_meas : ∀ p : ι × ((S'.image Multiplicative.ofAdd) → ι),
          MeasurableSet ((fun x => (P (α.act (Multiplicative.ofAdd vmax) x),
            partitionJoin α (S'.image Multiplicative.ofAdd) P x)) ⁻¹' {p}) := fun ⟨i, f⟩ => by
        have heq : (fun x => (P (α.act (Multiplicative.ofAdd vmax) x),
            partitionJoin α (S'.image Multiplicative.ofAdd) P x)) ⁻¹' {(i, f)} =
            (fun x => P (α.act (Multiplicative.ofAdd vmax) x)) ⁻¹' {i} ∩
            (partitionJoin α (S'.image Multiplicative.ofAdd) P) ⁻¹' {f} := by ext x; simp
        rw [heq]; exact (hPmax i).inter (hPS' f)
      have hcomap_S' :
          MeasurableSpace.comap (partitionJoin α (S'.image Multiplicative.ofAdd) P) ⊤ =
          ⨆ (w ∈ S) (_ : revLexLt w vmax),
            MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd w) x)) ⊤ := by
        rw [comap_partitionJoin]
        apply le_antisymm
        · refine iSup₂_le fun g hg => ?_
          rcases Finset.mem_image.mp hg with ⟨w, hwS', rfl⟩
          have hwS : w ∈ S := Finset.mem_of_mem_erase hwS'
          have hwne : w ≠ vmax := (Finset.mem_erase.mp hwS').1
          exact le_iSup₂_of_le w hwS (le_iSup_of_le (hvmax w hwS hwne) le_rfl)
        · refine iSup₂_le fun w hwS => iSup_le fun hlt => ?_
          have hwne : w ≠ vmax := fun h => revLexLt_irrefl vmax (h ▸ hlt)
          have hwS' : w ∈ S' := Finset.mem_erase.mpr ⟨hwne, hwS⟩
          exact le_iSup₂_of_le (Multiplicative.ofAdd w) (Finset.mem_image.mpr ⟨w, hwS', rfl⟩) le_rfl
      have hchain :
          condEntropy μ (partitionJoin α (S.image Multiplicative.ofAdd) P) m =
            condEntropy μ (partitionJoin α (S'.image Multiplicative.ofAdd) P) m +
            condEntropy μ (fun x => P (α.act (Multiplicative.ofAdd vmax) x))
              (m ⊔ ⨆ (w ∈ S) (_ : revLexLt w vmax),
                MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd w) x)) ⊤) := by
        rw [condEntropy_congr_comap (measurableSet_preimage_partitionJoin _ hP) hpair_meas hm
          hcomap_pair, condEntropy_chain_rule hPmax hPS' hm, hcomap_S']
      rw [hchain, ih S'.card hS'_card S' rfl]
      rw [← hS_eq, Finset.sum_insert hnotmem, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun v hvS' => ?_
      congr 2
      apply le_antisymm
      · refine iSup₂_le fun w hwS' => iSup_le fun hlt => ?_
        exact le_iSup₂_of_le w (Finset.mem_insert_of_mem hwS') (le_iSup_of_le hlt le_rfl)
      · refine iSup₂_le fun w hwS => iSup_le fun hlt => ?_
        rcases Finset.mem_insert.mp hwS with hweq | hwS'
        · rw [hweq] at hlt
          have hvS : v ∈ S := Finset.mem_of_mem_erase hvS'
          have hvne : v ≠ vmax := (Finset.mem_erase.mp hvS').1
          exact (revLexLt_asymm (hvmax v hvS hvne) hlt).elim
        · exact le_iSup₂_of_le w hwS' (le_iSup_of_le hlt le_rfl)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSe
      subst hSe
      simp only [Finset.image_empty, Finset.sum_empty]
      refine condEntropy_eq_zero_of_comap_le hm ?_
      rw [comap_partitionJoin]
      simp

/-- Shifted reverse-lexicographic chain rule for Shannon entropy of a finite join `P_S`. -/
theorem shannonEntropy_partitionJoin_revLex {d : ℕ}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    (S : Finset (Fin (d + 1) → ℤ))
    {ι : Type*} [Fintype ι] {P : X → ι} (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    shannonEntropy μ (partitionJoin α (S.image Multiplicative.ofAdd) P) =
      ∑ v ∈ S, condEntropy μ P
        (⨆ (u ∈ S.image (fun w => w - v)) (_ : revLexLt u 0),
          MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤) := by
  classical
  rw [← condEntropy_bot (measurableSet_preimage_partitionJoin _ hP),
      condEntropy_partitionJoin_revLex α S hP bot_le]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [bot_sup_eq]
  have hshift_eq :
      (⨆ (w ∈ S) (_ : revLexLt w v),
        MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd w) x)) ⊤) =
      MeasurableSpace.comap (α.act (Multiplicative.ofAdd v))
        (⨆ (u ∈ S.image (fun w => w - v)) (_ : revLexLt u 0),
          MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤) := by
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    apply le_antisymm
    · refine iSup₂_le fun w hwS => iSup_le fun hlt => ?_
      have hu_mem : w - v ∈ S.image (fun w => w - v) := Finset.mem_image.mpr ⟨w, hwS, rfl⟩
      have hu_lt : revLexLt (w - v) 0 := (revLexLt_sub_zero w v).mpr hlt
      have hfn : (fun x => P (α.act (Multiplicative.ofAdd w) x)) =
          (fun x => P (α.act (Multiplicative.ofAdd (w - v)) x)) ∘
            (α.act (Multiplicative.ofAdd v)) := by
        ext x
        simp only [Function.comp_apply, ← α.act_mul, ← ofAdd_add, sub_add_cancel]
      rw [hfn]
      exact le_iSup₂_of_le (w - v) hu_mem (le_iSup_of_le hu_lt le_rfl)
    · refine iSup₂_le fun u hu => iSup_le fun hlt => ?_
      rcases Finset.mem_image.mp hu with ⟨w, hwS, rfl⟩
      have hwlt : revLexLt w v := (revLexLt_sub_zero w v).mp hlt
      have hfn : (fun x => P (α.act (Multiplicative.ofAdd (w - v)) x)) ∘
            (α.act (Multiplicative.ofAdd v)) =
          (fun x => P (α.act (Multiplicative.ofAdd w) x)) := by
        ext x
        simp only [Function.comp_apply, ← α.act_mul, ← ofAdd_add, sub_add_cancel]
      rw [hfn]
      exact le_iSup₂_of_le w hwS (le_iSup_of_le hwlt le_rfl)
  rw [hshift_eq]
  have hm_le : (⨆ (u ∈ S.image (fun w => w - v)) (_ : revLexLt u 0),
      MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤) ≤ mX := by
    refine iSup₂_le fun u _ => iSup_le fun _ => comap_top_le_iff.mpr fun i => ?_
    exact (α.act (Multiplicative.ofAdd u)).measurable (hP i)
  exact condEntropy_measurePreserving (α.mp (Multiplicative.ofAdd v)) hP hm_le

/-! #### Box cardinality and interior box lemmas -/

/-- Interior Følner box `B_{N,K} = [-(N-K), N-K]^d × [K, N-K-1]` for `N ≥ 2K`. -/
def lexInteriorBox (d N K : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  Fintype.piFinset fun j : Fin (d + 1) =>
    if j.1 = d then Finset.Ico (K : ℤ) ((N : ℤ) - (K : ℤ))
    else Finset.Icc (-((N : ℤ) - (K : ℤ))) ((N : ℤ) - (K : ℤ))

lemma card_lexFolnerBox (d N : ℕ) :
    (lexFolnerBox d N).card = (2 * N + 1) ^ d * N := by
  unfold lexFolnerBox
  rw [Fintype.card_piFinset, Fin.prod_univ_castSucc]
  have hlast : (Fin.last d).1 = d := rfl
  simp only [hlast, ↓reduceIte, Int.card_Ico, sub_zero, Int.toNat_natCast]
  congr 1
  have hprev : ∀ j : Fin d,
      (if (j.castSucc : Fin (d + 1)).1 = d then Finset.Ico (0 : ℤ) (N : ℤ)
       else Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    intro j
    have hj : (j.castSucc : Fin (d + 1)).1 ≠ d := ne_of_lt j.isLt
    simp only [hj, ↓reduceIte, Int.card_Icc]
    omega
  simp_rw [hprev]
  rw [Finset.prod_const, Finset.card_fin]

lemma card_lexInteriorBox (d N K : ℕ) (hNK : 2 * K ≤ N) :
    (lexInteriorBox d N K).card = (2 * (N - K) + 1) ^ d * (N - 2 * K) := by
  unfold lexInteriorBox
  rw [Fintype.card_piFinset, Fin.prod_univ_castSucc]
  have hlast : (Fin.last d).1 = d := rfl
  simp only [hlast, ↓reduceIte, Int.card_Ico]
  have hlast_card : ((N : ℤ) - (K : ℤ) - (K : ℤ)).toNat = N - 2 * K := by omega
  rw [hlast_card]
  congr 1
  have hprev : ∀ j : Fin d,
      (if (j.castSucc : Fin (d + 1)).1 = d then
         Finset.Ico (K : ℤ) ((N : ℤ) - (K : ℤ))
       else Finset.Icc (-((N : ℤ) - (K : ℤ))) ((N : ℤ) - (K : ℤ))).card =
       2 * (N - K) + 1 := by
    intro j
    have hj : (j.castSucc : Fin (d + 1)).1 ≠ d := ne_of_lt j.isLt
    simp only [hj, ↓reduceIte, Int.card_Icc]
    omega
  simp_rw [hprev]
  rw [Finset.prod_const, Finset.card_fin]

lemma lexInteriorBox_subset (d N K : ℕ) :
    lexInteriorBox d N K ⊆ lexFolnerBox d N := by
  intro v hv
  simp only [lexInteriorBox, lexFolnerBox, Fintype.mem_piFinset] at hv ⊢
  intro j
  specialize hv j
  split_ifs at hv ⊢ with hj
  · simp only [Finset.mem_Ico] at hv ⊢
    omega
  · simp only [Finset.mem_Icc] at hv ⊢
    omega

lemma cubeBox_subset_sub_of_mem_interior {d N K : ℕ} {v u : Fin (d + 1) → ℤ}
    (hv : v ∈ lexInteriorBox d N K) (hu : u ∈ cubeBox (d + 1) K) :
    u ∈ (lexFolnerBox d N).image (fun w => w - v) := by
  refine Finset.mem_image.mpr ⟨u + v, ?_, add_sub_cancel_right u v⟩
  simp only [lexInteriorBox, cubeBox, lexFolnerBox, Fintype.mem_piFinset] at hv hu ⊢
  intro j
  specialize hv j
  specialize hu j
  simp only [Finset.mem_Icc] at hu
  split_ifs at hv ⊢ with hj
  · simp only [Finset.mem_Ico, Pi.add_apply] at hv ⊢
    omega
  · simp only [Finset.mem_Icc, Pi.add_apply] at hv ⊢
    omega

private lemma tendsto_one_sub_const_div (c : ℝ) :
    Tendsto (fun N : ℕ => 1 - c / (N : ℝ)) atTop (nhds 1) := by
  have h0 : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.sub h0

private lemma tendsto_one_add_const_div (c : ℝ) :
    Tendsto (fun N : ℕ => 1 + c / (N : ℝ)) atTop (nhds 1) := by
  have h0 : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.add h0

private lemma tendsto_card_interior_div_card_lexFolnerBox (d K : ℕ) :
    Tendsto (fun N : ℕ =>
      ((lexInteriorBox d N K).card : ℝ) / ((lexFolnerBox d N).card : ℝ))
      atTop (nhds 1) := by
  have h1 : Tendsto (fun N : ℕ => 1 - (2 * K : ℝ) / (2 * (N : ℝ) + 1)) atTop (nhds 1) := by
    have hden : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  have h2 : Tendsto (fun N : ℕ => 1 - (2 * K : ℝ) / (N : ℝ)) atTop (nhds 1) :=
    tendsto_one_sub_const_div (2 * K : ℝ)
  have hprod : Tendsto (fun N : ℕ =>
      (1 - (2 * K : ℝ) / (2 * (N : ℝ) + 1)) ^ d * (1 - (2 * K : ℝ) / (N : ℝ)))
      atTop (nhds 1) := by
    simpa using (h1.pow d).mul h2
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * K + 1)] with N hN
  have hNK : 2 * K ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  rw [card_lexInteriorBox d N K hNK, card_lexFolnerBox d N]
  push_cast [Nat.cast_sub (by omega : K ≤ N), Nat.cast_sub hNK]
  rw [mul_div_mul_comm, ← div_pow]
  congr 1
  · congr 1
    field_simp [h2Npos.ne']
    ring
  · field_simp [hNpos.ne']

private lemma tendsto_card_lexFolnerBox_shift_div (d K : ℕ) :
    Tendsto (fun N : ℕ =>
      ((lexFolnerBox d (N + 2 * K)).card : ℝ) / ((lexFolnerBox d N).card : ℝ))
      atTop (nhds 1) := by
  have h1 : Tendsto (fun N : ℕ => 1 + (4 * K : ℝ) / (2 * (N : ℝ) + 1)) atTop (nhds 1) := by
    have hden : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
  have h2 : Tendsto (fun N : ℕ => 1 + (2 * K : ℝ) / (N : ℝ)) atTop (nhds 1) :=
    tendsto_one_add_const_div (2 * K : ℝ)
  have hprod : Tendsto (fun N : ℕ =>
      (1 + (4 * K : ℝ) / (2 * (N : ℝ) + 1)) ^ d * (1 + (2 * K : ℝ) / (N : ℝ)))
      atTop (nhds 1) := by
    simpa using (h1.pow d).mul h2
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  rw [card_lexFolnerBox d (N + 2 * K), card_lexFolnerBox d N]
  push_cast
  rw [mul_div_mul_comm, ← div_pow]
  congr 1
  · congr 1
    field_simp [h2Npos.ne']
    ring
  · field_simp [hNpos.ne']

/-- The reverse-lexicographic past σ-algebra `P_lex_minus = ⋁_{u <_{lex} 0} T^{-u} P`. -/
def revLexPast {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    {ι : Type*} (P : X → ι) : MeasurableSpace X :=
  ⨆ (u : Fin (d + 1) → ℤ) (_ : revLexLt u 0),
    MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤

/-- **Display (20) of Lemma 9**: Reverse-lexicographic entropy identity on `lexFolnerBox d N`. -/
theorem lemma9_lex_entropy_eq {d : ℕ}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    {ι : Type*} [Fintype ι] {P : X → ι}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    Tendsto (fun N : ℕ =>
      shannonEntropy μ (partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) P) /
        ((lexFolnerBox d N).card : ℝ))
      atTop (nhds (condEntropy μ P (revLexPast α P))) := by
  have hPast_le : revLexPast α P ≤ mX := by
    refine iSup₂_le fun u _ => comap_top_le_iff.mpr fun i => ?_
    exact (α.act (Multiplicative.ofAdd u)).measurable (hP i)
  -- Truncated past σ-algebras `m_K = ⋁_{u ∈ [-K, K]^{d+1}, u <_{lex} 0} T^{-u} P`
  let mK : ℕ → MeasurableSpace X := fun K =>
    ⨆ (u ∈ cubeBox (d + 1) K) (_ : revLexLt u 0),
      MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤
  have hmK_mono : Monotone mK := by
    intro K₁ K₂ hK
    refine iSup₂_le fun u hu => iSup_le fun hlt => ?_
    exact le_iSup₂_of_le u (cubeBox_mono hK hu) (le_iSup_of_le hlt le_rfl)
  have hmK_le : ∀ K, mK K ≤ mX := fun K => by
    refine iSup₂_le fun u _ => iSup_le fun _ => comap_top_le_iff.mpr fun i => ?_
    exact (α.act (Multiplicative.ofAdd u)).measurable (hP i)
  have hmK_sup : (⨆ K : ℕ, mK K) = revLexPast α P := by
    apply le_antisymm
    · refine iSup_le fun K => iSup₂_le fun u _ => iSup_le fun hlt => ?_
      exact le_iSup₂_of_le u hlt le_rfl
    · refine iSup₂_le fun u hlt => ?_
      let K : ℕ := Finset.univ.sup fun j : Fin (d + 1) => (u j).natAbs
      have huK : u ∈ cubeBox (d + 1) K := by
        simp only [cubeBox, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        have hle : (u j).natAbs ≤ K :=
          Finset.le_sup (f := fun j : Fin (d + 1) => (u j).natAbs) (Finset.mem_univ j)
        have hle' : ((u j).natAbs : ℤ) ≤ (K : ℤ) := Int.ofNat_le.mpr hle
        exact ⟨by linarith [neg_abs_le (u j), Int.natCast_natAbs (u j)],
               by linarith [le_abs_self (u j), Int.natCast_natAbs (u j)]⟩
      exact le_trans
        (le_iSup₂_of_le u huK
          (le_iSup (fun _ : revLexLt u 0 =>
            MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤) hlt))
        (le_iSup mK K)
  have htend_mK : Tendsto (fun K => condEntropy μ P (mK K)) atTop
      (nhds (condEntropy μ P (revLexPast α P))) := by
    rw [← hmK_sup]
    exact condEntropy_tendsto_iSup hP mK hmK_mono hmK_le
  -- Lower bound for all `N ≥ 1`
  have hlower : ∀ N : ℕ, 1 ≤ N →
      condEntropy μ P (revLexPast α P) ≤
        shannonEntropy μ (partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) P) /
          ((lexFolnerBox d N).card : ℝ) := by
    intro N hN
    have hcard_pos : (0 : ℝ) < ((lexFolnerBox d N).card : ℝ) := by
      rw [card_lexFolnerBox]
      positivity
    rw [le_div_iff₀ hcard_pos, shannonEntropy_partitionJoin_revLex α (lexFolnerBox d N) hP]
    calc
      condEntropy μ P (revLexPast α P) * ((lexFolnerBox d N).card : ℝ)
          = ∑ _v ∈ lexFolnerBox d N, condEntropy μ P (revLexPast α P) := by
            simp [mul_comm]
      _ ≤ ∑ v ∈ lexFolnerBox d N, condEntropy μ P
            (⨆ (u ∈ (lexFolnerBox d N).image (fun w => w - v)) (_ : revLexLt u 0),
              MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤) := by
            refine Finset.sum_le_sum fun v _ => condEntropy_anti hP ?_ hPast_le
            refine iSup₂_le fun u _ => iSup_le fun hlt => le_iSup₂_of_le u hlt le_rfl
  -- Upper bound for fixed `K` and `N ≥ 2*K + 1`
  have hupper : ∀ K N : ℕ, 2 * K + 1 ≤ N →
      shannonEntropy μ (partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) P) /
          ((lexFolnerBox d N).card : ℝ) ≤
        condEntropy μ P (mK K) +
          (1 - ((lexInteriorBox d N K).card : ℝ) / ((lexFolnerBox d N).card : ℝ)) *
            shannonEntropy μ P := by
    intro K N hN
    have hNpos : 0 < N := by omega
    have hcard_pos : (0 : ℝ) < ((lexFolnerBox d N).card : ℝ) := by
      rw [card_lexFolnerBox]
      positivity
    rw [div_le_iff₀ hcard_pos, shannonEntropy_partitionJoin_revLex α (lexFolnerBox d N) hP]
    classical
    let B := lexFolnerBox d N
    let I := lexInteriorBox d N K
    have hIsub : I ⊆ B := lexInteriorBox_subset d N K
    have hsplit :
        ∑ v ∈ B, condEntropy μ P
            (⨆ (u ∈ B.image (fun w => w - v)) (_ : revLexLt u 0),
              MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤) =
          (∑ v ∈ I, condEntropy μ P
            (⨆ (u ∈ B.image (fun w => w - v)) (_ : revLexLt u 0),
              MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤)) +
          (∑ v ∈ B \ I, condEntropy μ P
            (⨆ (u ∈ B.image (fun w => w - v)) (_ : revLexLt u 0),
              MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤)) :=
      (Finset.sum_sdiff hIsub).symm.trans (add_comm _ _)
    rw [hsplit]
    have hI_le :
        ∑ v ∈ I, condEntropy μ P
            (⨆ (u ∈ B.image (fun w => w - v)) (_ : revLexLt u 0),
              MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤) ≤
          (I.card : ℝ) * condEntropy μ P (mK K) := by
      calc
        ∑ v ∈ I, condEntropy μ P
            (⨆ (u ∈ B.image (fun w => w - v)) (_ : revLexLt u 0),
              MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤)
            ≤ ∑ _v ∈ I, condEntropy μ P (mK K) := by
              refine Finset.sum_le_sum fun v hvI => condEntropy_anti hP ?_ ?_
              · refine iSup₂_le fun u huK => iSup_le fun hlt => ?_
                exact le_iSup₂_of_le u (cubeBox_subset_sub_of_mem_interior hvI huK)
                  (le_iSup_of_le hlt le_rfl)
              · refine iSup₂_le fun u _ => iSup_le fun _ => comap_top_le_iff.mpr fun i => ?_
                exact (α.act (Multiplicative.ofAdd u)).measurable (hP i)
        _ = (I.card : ℝ) * condEntropy μ P (mK K) := by simp
    have hbdry_le :
        ∑ v ∈ B \ I, condEntropy μ P
            (⨆ (u ∈ B.image (fun w => w - v)) (_ : revLexLt u 0),
              MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤) ≤
          ((B \ I).card : ℝ) * shannonEntropy μ P := by
      calc
        ∑ v ∈ B \ I, condEntropy μ P
            (⨆ (u ∈ B.image (fun w => w - v)) (_ : revLexLt u 0),
              MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd u) x)) ⊤)
            ≤ ∑ _v ∈ B \ I, shannonEntropy μ P := by
              refine Finset.sum_le_sum fun v _ => condEntropy_le_shannonEntropy hP ?_
              refine iSup₂_le fun u _ => iSup_le fun _ => comap_top_le_iff.mpr fun i => ?_
              exact (α.act (Multiplicative.ofAdd u)).measurable (hP i)
        _ = ((B \ I).card : ℝ) * shannonEntropy μ P := by simp
    have hI_card_le : (I.card : ℝ) ≤ (B.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hIsub)
    have hnn_mK : 0 ≤ condEntropy μ P (mK K) := condEntropy_nonneg hP (hmK_le K)
    have hI_mul : (I.card : ℝ) * condEntropy μ P (mK K) ≤
        (B.card : ℝ) * condEntropy μ P (mK K) :=
      mul_le_mul_of_nonneg_right hI_card_le hnn_mK
    have hsdiff_card : ((B \ I).card : ℝ) = (B.card : ℝ) - (I.card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, Nat.cast_sub (Finset.card_le_card hIsub)]
    have hring :
        (condEntropy μ P (mK K) + (1 - (I.card : ℝ) / (B.card : ℝ)) * shannonEntropy μ P) *
            (B.card : ℝ) =
          (B.card : ℝ) * condEntropy μ P (mK K) +
            ((B.card : ℝ) - (I.card : ℝ)) * shannonEntropy μ P := by
      have hBne : (B.card : ℝ) ≠ 0 := hcard_pos.ne'
      field_simp [hBne]
    rw [hring, ← hsdiff_card]
    linarith
  -- Combine lower and upper bounds using ε-N argument
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hevK : ∀ᶠ K in atTop,
      condEntropy μ P (mK K) < condEntropy μ P (revLexPast α P) + ε / 2 :=
    htend_mK.eventually (gt_mem_nhds (by linarith))
  obtain ⟨K, hK⟩ := hevK.exists
  have hbdry_tend : Tendsto (fun N : ℕ =>
      (1 - ((lexInteriorBox d N K).card : ℝ) / ((lexFolnerBox d N).card : ℝ)) *
        shannonEntropy μ P) atTop (nhds 0) := by
    have hsub : Tendsto (fun N : ℕ =>
        1 - ((lexInteriorBox d N K).card : ℝ) / ((lexFolnerBox d N).card : ℝ))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_card_interior_div_card_lexFolnerBox d K)
    simpa using hsub.mul_const (shannonEntropy μ P)
  have hevN : ∀ᶠ N in atTop,
      (1 - ((lexInteriorBox d N K).card : ℝ) / ((lexFolnerBox d N).card : ℝ)) *
        shannonEntropy μ P < ε / 2 :=
    hbdry_tend.eventually (gt_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at hevN
  obtain ⟨N₀, hN₀⟩ := hevN
  refine ⟨max N₀ (2 * K + 1), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (by omega : 1 ≤ 2 * K + 1) (le_trans (le_max_right _ _) hN)
  have hN2 : 2 * K + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN3 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hlo := hlower N hN1
  have hhi := hupper K N hN2
  have hlt := hN₀ N hN3
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Corollary: `dynEntropyZr α P = condEntropy μ P (revLexPast α P)`. -/
theorem dynEntropyZr_eq_condEntropy_revLexPast {d : ℕ}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    {ι : Type*} [Fintype ι] {P : X → ι}
    (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    dynEntropyZr α P = condEntropy μ P (revLexPast α P) := by
  unfold dynEntropyZr
  have htend : Tendsto (fun N : ℕ =>
      let B := (lexFolnerBox d N).image Multiplicative.ofAdd
      if B.card = 0 then (0 : ℝ)
      else shannonEntropy μ (partitionJoin α B P) / (B.card : ℝ))
      atTop (nhds (condEntropy μ P (revLexPast α P))) := by
    refine (lemma9_lex_entropy_eq α hP).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hinj : Function.Injective (Multiplicative.ofAdd : (Fin (d + 1) → ℤ) → _) :=
      Multiplicative.ofAdd.injective
    have hcard_eq : ((lexFolnerBox d N).image Multiplicative.ofAdd).card =
        (lexFolnerBox d N).card := Finset.card_image_of_injective _ hinj
    have hne : (lexFolnerBox d N).card ≠ 0 := by
      rw [card_lexFolnerBox]
      positivity
    simp only [hcard_eq, hne, ↓reduceIte]
  exact htend.limsup_eq

end RevLexEntropy

/-! ### 5. Unimodular change of basis and Lemma 9 (half-space tail containment) -/

section HalfSpaceTailPinsker

/-- Unimodular change of basis on `ℤ^{d+1}`: any surjective homomorphism `φ : ℤ^{d+1} → ℤ`
can be mapped to the last coordinate `v ↦ v (Fin.last d)` by an automorphism of `ℤ^{d+1}`. -/
lemma exists_addEquiv_last_eq {d : ℕ}
    (φ : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ)))
    (hφ : Function.Surjective φ) :
    ∃ e : (Fin (d + 1) → ℤ) ≃+ (Fin (d + 1) → ℤ),
      ∀ v : Fin (d + 1) → ℤ, e v (Fin.last d) = φ (Multiplicative.ofAdd v) := by
  let φAdd : (Fin (d + 1) → ℤ) →+ ℤ :=
    { toFun := fun v => φ (Multiplicative.ofAdd v)
      map_zero' := by
        have h := φ.map_mul' 1 1
        simp only [mul_one] at h
        have h0 : φ 1 = 0 := by linarith
        simpa [ofAdd_zero] using h0
      map_add' := fun u v => by
        simpa [ofAdd_add] using φ.map_mul' (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) }
  let φL : (Fin (d + 1) → ℤ) →ₗ[ℤ] ℤ := φAdd.toIntLinearMap
  obtain ⟨g₀, hg₀⟩ := hφ 1
  let e₀ : Fin (d + 1) → ℤ := Multiplicative.toAdd g₀
  have he₀ : φL e₀ = 1 := by
    change φ (Multiplicative.ofAdd (Multiplicative.toAdd g₀)) = 1
    simpa using hg₀
  let e1 : (Fin (d + 1) → ℤ) ≃ₗ[ℤ] (LinearMap.ker φL × ℤ) :=
    { toFun := fun v =>
        (⟨v - φL v • e₀, by
          rw [LinearMap.mem_ker, map_sub, map_smul, he₀, smul_eq_mul, mul_one, sub_self]⟩,
         φL v)
      invFun := fun p => p.1.1 + p.2 • e₀
      map_add' := fun u v => by
        apply Prod.ext
        · apply Subtype.ext
          change (u + v) - φL (u + v) • e₀ = (u - φL u • e₀) + (v - φL v • e₀)
          rw [map_add, add_smul]
          abel
        · exact map_add φL u v
      map_smul' := fun c v => by
        have hsm : φL (c • v) = c * φL v := by rw [map_smul, smul_eq_mul]
        apply Prod.ext
        · apply Subtype.ext
          change c • v - φL (c • v) • e₀ = c • (v - φL v • e₀)
          rw [hsm, smul_sub, mul_smul]
        · exact hsm
      left_inv := fun v => by simp
      right_inv := fun ⟨⟨u, hu⟩, k⟩ => by
        rw [LinearMap.mem_ker] at hu
        have hsum : φL (u + k • e₀) = k := by
          rw [map_add, map_smul, hu, he₀, smul_eq_mul, zero_add, mul_one]
        apply Prod.ext
        · apply Subtype.ext
          change (u + k • e₀) - φL (u + k • e₀) • e₀ = u
          rw [hsum, add_sub_cancel_right]
        · exact hsum }
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin (d + 1))) (LinearMap.ker φL)
  let snocEquiv : ((Fin n → ℤ) × ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun v => (Fin.init v, v (Fin.last n))
      map_add' := fun p q => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      map_smul' := fun c p => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      left_inv := fun ⟨u, k⟩ => by
        ext i
        · simp [Fin.init_snoc]
        · simp [Fin.snoc_last]
      right_inv := fun v => Fin.snoc_init_self v }
  let e_lin : (Fin (d + 1) → ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ) :=
    e1.trans ((b.equivFun.prodCongr (LinearEquiv.refl ℤ ℤ)).trans snocEquiv)
  have hcard : d + 1 = n + 1 := by
    have hEq := ((Pi.basisFun ℤ (Fin (d + 1))).map e_lin).indexEquiv
      (Pi.basisFun ℤ (Fin (n + 1)))
    simpa using Fintype.card_eq.mpr ⟨hEq⟩
  have hnd : n = d := Nat.succ.inj hcard.symm
  subst hnd
  refine ⟨e_lin.toAddEquiv, fun v => ?_⟩
  change Fin.snoc (α := fun _ => ℤ) (b.equivFun ⟨v - φL v • e₀, _⟩) (φL v) (Fin.last n) =
    φ (Multiplicative.ofAdd v)
  rw [Fin.snoc_last]
  rfl

/-- Reindex a `ℤ^{d+1}`-action by an additive automorphism `e` of `ℤ^{d+1}`:
`(reindexAction α e).act (ofAdd v) = α.act (ofAdd (e.symm v))`. -/
def reindexAction {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    (e : (Fin (d + 1) → ℤ) ≃+ (Fin (d + 1) → ℤ)) :
    AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ where
  act g := α.act (Multiplicative.ofAdd (e.symm (Multiplicative.toAdd g)))
  act_one x := by simp [α.act_one]
  act_mul g h x := by
    simp only [toAdd_mul, map_add, ofAdd_add]
    exact α.act_mul _ _ x
  mp g := α.mp _

/-- Last-coordinate homomorphism `v ↦ v (Fin.last d)` on `Multiplicative (Fin (d + 1) → ℤ)`. -/
def lastCoordHom (d : ℕ) : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ)) where
  toFun g := Multiplicative.toAdd g (Fin.last d)
  map_mul' g h := by simp

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- Zero `ℤ^{d+1}`-dynamical entropy is preserved under unimodular reindexing of coordinates. -/
theorem dynEntropyZr_eq_zero_of_reindex {d : ℕ}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    (e : (Fin (d + 1) → ℤ) ≃+ (Fin (d + 1) → ℤ))
    {κ : Type*} [Fintype κ] {Q : X → κ}
    (hQ : ∀ j : κ, MeasurableSet (Q ⁻¹' {j}))
    (h0 : dynEntropyZr (reindexAction α e) Q = 0) :
    dynEntropyZr α Q = 0 := by
  classical
  let eL : (Fin (d + 1) → ℤ) →ₗ[ℤ] (Fin (d + 1) → ℤ) := e.toAddMonoidHom.toIntLinearMap
  let C : ℕ := 1 + Finset.univ.sup fun i : Fin (d + 1) =>
    ∑ j : Fin (d + 1), (e (Pi.single j 1) i).natAbs
  have hCpos : 1 ≤ C := Nat.le_add_right 1 _
  have hnorm_bound : ∀ N : ℕ, ∀ v ∈ lexFolnerBox d N, ∀ i : Fin (d + 1),
      |e v i| ≤ (C : ℤ) * (N : ℤ) := by
    intro N v hv i
    have hv_decomp : v = ∑ j : Fin (d + 1), v j • Pi.single j (1 : ℤ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hev : e v i = ∑ j : Fin (d + 1), v j * e (Pi.single j 1) i := by
      have h1 : e v = eL v := rfl
      rw [h1]
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, eL]
      rfl
    have hv_le : ∀ j : Fin (d + 1), |v j| ≤ (N : ℤ) := by
      intro j
      simp only [lexFolnerBox, Fintype.mem_piFinset] at hv
      specialize hv j
      split_ifs at hv with hj
      · simp only [Finset.mem_Ico] at hv
        rw [abs_le]; omega
      · simp only [Finset.mem_Icc] at hv
        rw [abs_le]; omega
    have hsum_le : ∑ j : Fin (d + 1), |e (Pi.single j 1) i| ≤ (C : ℤ) := by
      have hsup : ∑ j : Fin (d + 1), (e (Pi.single j 1) i).natAbs ≤ C :=
        le_trans (Finset.le_sup (f := fun i : Fin (d + 1) =>
          ∑ j : Fin (d + 1), (e (Pi.single j 1) i).natAbs) (Finset.mem_univ i))
          (Nat.le_add_left _ 1)
      have hsup' : ((∑ j : Fin (d + 1), (e (Pi.single j 1) i).natAbs : ℕ) : ℤ) ≤ (C : ℤ) :=
        Int.ofNat_le.mpr hsup
      simpa [Nat.cast_sum, Int.natCast_natAbs] using hsup'
    calc
      |e v i| = |∑ j : Fin (d + 1), v j * e (Pi.single j 1) i| := by rw [hev]
      _ ≤ ∑ j : Fin (d + 1), |v j * e (Pi.single j 1) i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (d + 1), |v j| * |e (Pi.single j 1) i| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin (d + 1), (N : ℤ) * |e (Pi.single j 1) i| :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hv_le j) (abs_nonneg _)
      _ = (N : ℤ) * ∑ j : Fin (d + 1), |e (Pi.single j 1) i| := (Finset.mul_sum _ _ _).symm
      _ ≤ (N : ℤ) * (C : ℤ) := mul_le_mul_of_nonneg_left hsum_le (Int.natCast_nonneg N)
      _ = (C : ℤ) * (N : ℤ) := mul_comm _ _
  -- Pointwise comparison: for `N ≥ 1`, `H(Q_{B_N}) / |B_N| ≤ (2*C + 3)^{d+1} * H'(Q_{B_{2CN+1}}) / |B_{2CN+1}|`
  have hbound : ∀ N : ℕ, 1 ≤ N →
      shannonEntropy μ (partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) Q) /
          ((lexFolnerBox d N).card : ℝ) ≤
        ((2 * C + 3 : ℝ) ^ (d + 1)) *
          (shannonEntropy μ
            (partitionJoin (reindexAction α e)
              ((lexFolnerBox d (2 * C * N + 1)).image Multiplicative.ofAdd) Q) /
            ((lexFolnerBox d (2 * C * N + 1)).card : ℝ)) := by
    intro N hN
    let M : ℕ := 2 * C * N + 1
    let s₀ : Fin (d + 1) → ℤ := fun j => if j.1 = d then (C : ℤ) * (N : ℤ) else 0
    have hshift_in : ∀ v ∈ lexFolnerBox d N, e v + s₀ ∈ lexFolnerBox d M := by
      intro v hv
      simp only [lexFolnerBox, Fintype.mem_piFinset]
      intro j
      have hjb := hnorm_bound N v hv j
      rw [abs_le] at hjb
      have hCN : (0 : ℤ) ≤ (C : ℤ) * (N : ℤ) := by positivity
      split_ifs with hj
      · simp only [Finset.mem_Ico, Pi.add_apply, s₀, hj, ↓reduceIte, M]
        push_cast
        constructor <;> linarith
      · simp only [Finset.mem_Icc, Pi.add_apply, s₀, hj, ↓reduceIte, add_zero, M]
        push_cast
        constructor <;> linarith
    have hH_le :
        shannonEntropy μ (partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) Q) ≤
          shannonEntropy μ (partitionJoin (reindexAction α e)
            ((lexFolnerBox d M).image Multiplicative.ofAdd) Q) := by
      have hshift_H :
          shannonEntropy μ (partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) Q) =
          shannonEntropy μ
            ((partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) Q) ∘
              α.act (Multiplicative.ofAdd (e.symm s₀))) :=
        (shannonEntropy_measurePreserving (α.mp (Multiplicative.ofAdd (e.symm s₀)))
          (measurableSet_preimage_partitionJoin _ hQ)).symm
      rw [hshift_H]
      have hmeas_lhs : ∀ f : ((lexFolnerBox d N).image Multiplicative.ofAdd) → κ,
          MeasurableSet (((partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) Q) ∘
            α.act (Multiplicative.ofAdd (e.symm s₀))) ⁻¹' {f}) :=
        fun f => (α.act _).measurable (measurableSet_preimage_partitionJoin _ hQ f)
      refine shannonEntropy_mono_comap hmeas_lhs
        (measurableSet_preimage_partitionJoin (α := reindexAction α e) _ hQ) ?_
      rw [← MeasurableSpace.comap_comp, comap_partitionJoin, comap_partitionJoin]
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine iSup₂_le fun g hg => ?_
      rcases Finset.mem_image.mp hg with ⟨v, hvB, rfl⟩
      have hw : e v + s₀ ∈ lexFolnerBox d M := hshift_in v hvB
      have hact_eq : (fun x => Q (α.act (Multiplicative.ofAdd v) x)) ∘
            α.act (Multiplicative.ofAdd (e.symm s₀)) =
          fun x => Q ((reindexAction α e).act (Multiplicative.ofAdd (e v + s₀)) x) := by
        ext x
        simp only [Function.comp_apply, reindexAction, toAdd_ofAdd, map_add,
          AddEquiv.symm_apply_apply, ← α.act_mul, ← ofAdd_add]
      rw [hact_eq]
      exact le_iSup₂_of_le (Multiplicative.ofAdd (e v + s₀))
        (Finset.mem_image.mpr ⟨e v + s₀, hw, rfl⟩) le_rfl
    have hcard_ratio : ((lexFolnerBox d M).card : ℝ) ≤
        ((2 * C + 3 : ℝ) ^ (d + 1)) * ((lexFolnerBox d N).card : ℝ) := by
      rw [card_lexFolnerBox d M, card_lexFolnerBox d N]
      have h1 : 2 * M + 1 ≤ (2 * C + 3) * (2 * N + 1) := by
        dsimp only [M]
        nlinarith
      have h2 : M ≤ (2 * C + 3) * N := by
        dsimp only [M]
        nlinarith
      have hnat : (2 * M + 1) ^ d * M ≤ (2 * C + 3) ^ (d + 1) * ((2 * N + 1) ^ d * N) := by
        calc
          (2 * M + 1) ^ d * M
              ≤ ((2 * C + 3) * (2 * N + 1)) ^ d * ((2 * C + 3) * N) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left h1 d) h2
          _ = (2 * C + 3) ^ (d + 1) * ((2 * N + 1) ^ d * N) := by
                rw [mul_pow]
                ring
      exact_mod_cast hnat
    have hBN_pos : (0 : ℝ) < ((lexFolnerBox d N).card : ℝ) := by
      rw [card_lexFolnerBox]; positivity
    have hBM_pos : (0 : ℝ) < ((lexFolnerBox d M).card : ℝ) := by
      rw [card_lexFolnerBox]; positivity
    have hHM_nn : 0 ≤ shannonEntropy μ (partitionJoin (reindexAction α e)
        ((lexFolnerBox d M).image Multiplicative.ofAdd) Q) :=
      shannonEntropy_nonneg (measurableSet_preimage_partitionJoin (α := reindexAction α e) _ hQ)
    calc
      shannonEntropy μ (partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) Q) /
          ((lexFolnerBox d N).card : ℝ)
          ≤ shannonEntropy μ (partitionJoin (reindexAction α e)
              ((lexFolnerBox d M).image Multiplicative.ofAdd) Q) /
            ((lexFolnerBox d N).card : ℝ) :=
            div_le_div_of_nonneg_right hH_le hBN_pos.le
      _ = (((lexFolnerBox d M).card : ℝ) / ((lexFolnerBox d N).card : ℝ)) *
            (shannonEntropy μ (partitionJoin (reindexAction α e)
              ((lexFolnerBox d M).image Multiplicative.ofAdd) Q) /
              ((lexFolnerBox d M).card : ℝ)) := by
            field_simp [hBN_pos.ne', hBM_pos.ne']
      _ ≤ ((2 * C + 3 : ℝ) ^ (d + 1)) *
            (shannonEntropy μ (partitionJoin (reindexAction α e)
              ((lexFolnerBox d M).image Multiplicative.ofAdd) Q) /
              ((lexFolnerBox d M).card : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hHM_nn hBM_pos.le)
            rw [div_le_iff₀ hBN_pos]
            exact hcard_ratio
  -- Squeeze to 0 using `lemma9_lex_entropy_eq` on `reindexAction α e`
  have htend_e : Tendsto (fun M : ℕ =>
      shannonEntropy μ (partitionJoin (reindexAction α e)
        ((lexFolnerBox d M).image Multiplicative.ofAdd) Q) /
        ((lexFolnerBox d M).card : ℝ)) atTop (nhds 0) := by
    have hlim := lemma9_lex_entropy_eq (reindexAction α e) hQ
    have heq0 : condEntropy μ Q (revLexPast (reindexAction α e) Q) = 0 := by
      rw [← dynEntropyZr_eq_condEntropy_revLexPast (reindexAction α e) hQ, h0]
    rwa [heq0] at hlim
  have hsubseq : Tendsto (fun N : ℕ => 2 * C * N + 1) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by nlinarith⟩
  have hrhs_tend : Tendsto (fun N : ℕ =>
      ((2 * C + 3 : ℝ) ^ (d + 1)) *
        (shannonEntropy μ (partitionJoin (reindexAction α e)
          ((lexFolnerBox d (2 * C * N + 1)).image Multiplicative.ofAdd) Q) /
          ((lexFolnerBox d (2 * C * N + 1)).card : ℝ))) atTop (nhds 0) := by
    simpa using (htend_e.comp hsubseq).const_mul ((2 * C + 3 : ℝ) ^ (d + 1))
  have hα_tend : Tendsto (fun N : ℕ =>
      shannonEntropy μ (partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) Q) /
        ((lexFolnerBox d N).card : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N _
      exact div_nonneg (shannonEntropy_nonneg (measurableSet_preimage_partitionJoin _ hQ))
        (Nat.cast_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact hbound N hN
  have hα_lim := lemma9_lex_entropy_eq α hQ
  have heq : condEntropy μ Q (revLexPast α Q) = 0 := tendsto_nhds_unique hα_lim hα_tend
  rw [dynEntropyZr_eq_condEntropy_revLexPast α hQ, heq]

/-- **Core Lemma 9 in last-coordinate basis**: if `comap Q ⊤ ≤ halfSpaceTail α (lastCoordHom d) P`,
then `dynEntropyZr α Q = 0`. -/
theorem lemma9_last_coord_dynEntropyZr_eq_zero {d : ℕ}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : X → ι} (hP : Measurable P)
    {Q : X → κ} (hQ_tail : MeasurableSpace.comap Q ⊤ ≤ halfSpaceTail α (lastCoordHom d) P) :
    dynEntropyZr α Q = 0 := by
  classical
  have hι_top : (‹MeasurableSpace ι› : MeasurableSpace ι) = ⊤ := measurableSpace_eq_top_of_fintype
  have hP_meas : ∀ i : ι, MeasurableSet (P ⁻¹' {i}) := fun i =>
    measurableSet_preimage_singleton_of_measurable hP i
  have hH_le : ∀ m : ℤ, halfSpaceSigma α (lastCoordHom d) P m ≤ mX := fun m => by
    refine iSup₂_le fun g _ => ?_
    rw [hι_top]
    exact comap_top_le_iff.mpr fun i => (α.act g).measurable (hP_meas i)
  have hQ_le_all : MeasurableSpace.comap Q ⊤ ≤
      ⨆ v : Fin (d + 1) → ℤ,
        MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd v) x)) ⊤ := by
    refine hQ_tail.trans ((iInf_le _ (0 : ℤ)).trans ?_)
    refine iSup₂_le fun g _ => ?_
    rw [hι_top]
    have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := (ofAdd_toAdd g).symm
    conv_lhs => rw [hg]
    exact le_iSup (fun v : Fin (d + 1) → ℤ =>
      MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd v) x)) ⊤)
      (Multiplicative.toAdd g)
  have hQ_meas : ∀ j : κ, MeasurableSet (Q ⁻¹' {j}) :=
    comap_top_le_iff.mp (hQ_tail.trans ((iInf_le _ (0 : ℤ)).trans (hH_le 0)))
  -- Show `dynEntropyZr α Q ≤ ε` for every `ε > 0`.
  have hle_eps : ∀ ε : ℝ, 0 < ε → dynEntropyZr α Q ≤ ε := by
    intro ε hε
    obtain ⟨K, hK1, hKε⟩ := condEntropy_approx_cube α hP_meas hQ_le_all hε
    let Cbox := (cubeBox (d + 1) K).image Multiplicative.ofAdd
    let Q' : X → (Cbox → ι) := partitionJoin α Cbox P
    have hQ'_meas : ∀ f : Cbox → ι, MeasurableSet (Q' ⁻¹' {f}) :=
      measurableSet_preimage_partitionJoin Cbox hP_meas
    -- For every `N ≥ 1`, prove the key inequality
    have hN_ineq : ∀ N : ℕ, 1 ≤ N →
        shannonEntropy μ (partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) Q) /
            ((lexFolnerBox d N).card : ℝ) +
          condEntropy μ P (revLexPast α P) ≤
        (shannonEntropy μ
            (partitionJoin α ((lexFolnerBox d (N + 2 * K)).image Multiplicative.ofAdd) P) /
            ((lexFolnerBox d (N + 2 * K)).card : ℝ)) *
          (((lexFolnerBox d (N + 2 * K)).card : ℝ) / ((lexFolnerBox d N).card : ℝ)) + ε := by
      intro N hN
      let BN := lexFolnerBox d N
      let BNg := BN.image Multiplicative.ofAdd
      have hBN_card_eq : BNg.card = BN.card :=
        Finset.card_image_of_injective _ Multiplicative.ofAdd.injective
      have hBN_pos : (0 : ℝ) < (BN.card : ℝ) := by
        rw [card_lexFolnerBox]; positivity
      have hBM_pos : (0 : ℝ) < ((lexFolnerBox d (N + 2 * K)).card : ℝ) := by
        rw [card_lexFolnerBox]; positivity
      -- Step A: `comap Q_{B_N} ⊤ ≤ H_{-1}(P)`
      have hQBN_le_Hm1 :
          MeasurableSpace.comap (partitionJoin α BNg Q) ⊤ ≤
            halfSpaceSigma α (lastCoordHom d) P (-1) := by
        rw [comap_partitionJoin]
        refine iSup₂_le fun g hg => ?_
        rcases Finset.mem_image.mp hg with ⟨v, hvB, rfl⟩
        have hv_last : v (Fin.last d) ≤ (N : ℤ) - 1 := by
          simp only [BN, lexFolnerBox, Fintype.mem_piFinset] at hvB
          have h := hvB (Fin.last d)
          have hld : (Fin.last d).1 = d := rfl
          simp only [hld, ↓reduceIte, Finset.mem_Ico] at h
          omega
        have hcomp : MeasurableSpace.comap (fun x => Q (α.act (Multiplicative.ofAdd v) x)) ⊤ =
            MeasurableSpace.comap (α.act (Multiplicative.ofAdd v)) (MeasurableSpace.comap Q ⊤) :=
          (MeasurableSpace.comap_comp).symm
        rw [hcomp]
        refine le_trans (MeasurableSpace.comap_mono (hQ_tail.trans (iInf_le _ (-(N : ℤ))))) ?_
        simp only [halfSpaceSigma, MeasurableSpace.comap_iSup]
        refine iSup₂_le fun h hh => ?_
        rw [MeasurableSpace.comap_comp]
        have hact : (fun x => P (α.act h x)) ∘ α.act (Multiplicative.ofAdd v) =
            fun x => P (α.act (h * Multiplicative.ofAdd v) x) := by
          ext x; simp [α.act_mul]
        rw [hact]
        have hφ_le : lastCoordHom d (h * Multiplicative.ofAdd v) ≤ -1 := by
          rw [(lastCoordHom d).map_mul']
          change lastCoordHom d h + v (Fin.last d) ≤ -1
          linarith
        exact le_iSup₂_of_le (h * Multiplicative.ofAdd v) hφ_le le_rfl
      -- Step B (display (21)): `H(Q_{B_N}) + H(P_{B_N} | H_{-1}(P)) ≤ H(P_{B_N}, Q_{B_N})`
      have h21 :
          shannonEntropy μ (partitionJoin α BNg Q) +
            condEntropy μ (partitionJoin α BNg P) (halfSpaceSigma α (lastCoordHom d) P (-1)) ≤
          shannonEntropy μ (fun x => (partitionJoin α BNg P x, partitionJoin α BNg Q x)) := by
        rw [shannonEntropy_prod (measurableSet_preimage_partitionJoin BNg hP_meas)
          (measurableSet_preimage_partitionJoin BNg hQ_meas)]
        have hanti := condEntropy_anti (μ := μ)
          (measurableSet_preimage_partitionJoin (α := α) BNg hP_meas)
          hQBN_le_Hm1 (hH_le (-1))
        linarith
      -- Step C (display (22)): `H(P_{B_N} | H_{-1}(P)) ≥ |B_N| * H(P | P_lex_minus)`
      have h22 :
          (BN.card : ℝ) * condEntropy μ P (revLexPast α P) ≤
            condEntropy μ (partitionJoin α BNg P) (halfSpaceSigma α (lastCoordHom d) P (-1)) := by
        rw [condEntropy_partitionJoin_revLex α BN hP_meas (hH_le (-1))]
        calc
          (BN.card : ℝ) * condEntropy μ P (revLexPast α P)
              = ∑ _v ∈ BN, condEntropy μ P (revLexPast α P) := by simp
          _ ≤ ∑ v ∈ BN, condEntropy μ (fun x => P (α.act (Multiplicative.ofAdd v) x))
                (halfSpaceSigma α (lastCoordHom d) P (-1) ⊔
                  ⨆ (w ∈ BN) (_ : revLexLt w v),
                    MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd w) x)) ⊤) := by
                refine Finset.sum_le_sum fun v hvB => ?_
                have hv_nn : 0 ≤ v (Fin.last d) := by
                  simp only [BN, lexFolnerBox, Fintype.mem_piFinset] at hvB
                  have h := hvB (Fin.last d)
                  have hld : (Fin.last d).1 = d := rfl
                  simp only [hld, ↓reduceIte, Finset.mem_Ico] at h
                  exact h.1
                have hPast_le : revLexPast α P ≤ mX := by
                  refine iSup₂_le fun u _ => comap_top_le_iff.mpr fun i => ?_
                  exact (α.act (Multiplicative.ofAdd u)).measurable (hP_meas i)
                have hshift_past :
                    condEntropy μ P (revLexPast α P) =
                    condEntropy μ (fun x => P (α.act (Multiplicative.ofAdd v) x))
                      (MeasurableSpace.comap (α.act (Multiplicative.ofAdd v)) (revLexPast α P)) :=
                  (condEntropy_measurePreserving (α.mp (Multiplicative.ofAdd v)) hP_meas
                    hPast_le).symm
                rw [hshift_past]
                refine condEntropy_anti
                  (fun i => (α.act (Multiplicative.ofAdd v)).measurable (hP_meas i)) ?_
                  ((MeasurableSpace.comap_mono hPast_le).trans
                    (α.act (Multiplicative.ofAdd v)).measurable.comap_le)
                have hcomap_past :
                    MeasurableSpace.comap (α.act (Multiplicative.ofAdd v)) (revLexPast α P) =
                    ⨆ (w : Fin (d + 1) → ℤ) (_ : revLexLt w v),
                      MeasurableSpace.comap (fun x => P (α.act (Multiplicative.ofAdd w) x)) ⊤ := by
                  simp only [revLexPast, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
                  apply le_antisymm
                  · refine iSup₂_le fun u hlt => ?_
                    have hact : (fun x => P (α.act (Multiplicative.ofAdd u) x)) ∘
                          α.act (Multiplicative.ofAdd v) =
                        fun x => P (α.act (Multiplicative.ofAdd (u + v)) x) := by
                      ext x; simp [← α.act_mul, ← ofAdd_add]
                    rw [hact]
                    have hlt' : revLexLt (u + v) v := by
                      have := (revLexLt_add_right u 0 v).mpr hlt
                      simpa using this
                    exact le_iSup₂_of_le (u + v) hlt' le_rfl
                  · refine iSup₂_le fun w hlt => ?_
                    have hlt' : revLexLt (w - v) 0 := (revLexLt_sub_zero w v).mpr hlt
                    have hact : (fun x => P (α.act (Multiplicative.ofAdd w) x)) =
                        (fun x => P (α.act (Multiplicative.ofAdd (w - v)) x)) ∘
                          α.act (Multiplicative.ofAdd v) := by
                      ext x; simp [← α.act_mul]
                    rw [hact]
                    exact le_iSup₂_of_le (w - v) hlt' le_rfl
                rw [hcomap_past]
                refine sup_le ?_ ?_
                · refine iSup₂_le fun g hg => ?_
                  rw [hι_top]
                  have hlt : revLexLt (Multiplicative.toAdd g) v :=
                    revLexLt_of_last_lt (by
                      change Multiplicative.toAdd g (Fin.last d) ≤ -1 at hg
                      linarith)
                  have hge : g = Multiplicative.ofAdd (Multiplicative.toAdd g) :=
                    (ofAdd_toAdd g).symm
                  conv_lhs => rw [hge]
                  exact le_iSup₂_of_le (Multiplicative.toAdd g) hlt le_rfl
                · refine iSup₂_le fun w _ => iSup_le fun hlt => le_iSup₂_of_le w hlt le_rfl
      -- Step D: RHS bound `H(P_{B_N}, Q_{B_N}) ≤ H(P_{B_{N+2K}}) + |B_N| * ε`
      have hRHS_bound :
          shannonEntropy μ (fun x => (partitionJoin α BNg P x, partitionJoin α BNg Q x)) ≤
            shannonEntropy μ
              (partitionJoin α ((lexFolnerBox d (N + 2 * K)).image Multiplicative.ofAdd) P) +
            (BN.card : ℝ) * ε := by
        have hPBN_le_Q'BN :
            MeasurableSpace.comap (partitionJoin α BNg P) ⊤ ≤
              MeasurableSpace.comap (partitionJoin α BNg Q') ⊤ := by
          rw [comap_partitionJoin, comap_partitionJoin]
          refine iSup₂_le fun g hg => ?_
          have h0C : Multiplicative.ofAdd (0 : Fin (d + 1) → ℤ) ∈ Cbox := by
            refine Finset.mem_image.mpr ⟨0, ?_, rfl⟩
            simp [cubeBox, Fintype.mem_piFinset]
          have hle1 : MeasurableSpace.comap (fun x => P (α.act g x)) ⊤ ≤
              MeasurableSpace.comap (fun x => Q' (α.act g x)) ⊤ := by
            have hcomp : (fun x => P (α.act g x)) =
                (fun f : Cbox → ι => f ⟨Multiplicative.ofAdd 0, h0C⟩) ∘
                  (fun x => Q' (α.act g x)) := by
              ext x
              simp [Q', partitionJoin, ofAdd_zero, α.act_one]
            rw [hcomp, ← MeasurableSpace.comap_comp]
            exact MeasurableSpace.comap_mono le_top
          exact hle1.trans (le_iSup₂_of_le g hg le_rfl)
        have hpair_le :
            shannonEntropy μ (fun x => (partitionJoin α BNg P x, partitionJoin α BNg Q x)) ≤
              shannonEntropy μ (fun x => (partitionJoin α BNg Q x, partitionJoin α BNg Q' x)) := by
          have hmeas1 : ∀ p : (BNg → ι) × (BNg → κ),
              MeasurableSet ((fun x => (partitionJoin α BNg P x, partitionJoin α BNg Q x)) ⁻¹' {p}) :=
            fun ⟨f1, f2⟩ => by
              have heq : (fun x => (partitionJoin α BNg P x, partitionJoin α BNg Q x)) ⁻¹' {(f1, f2)} =
                  (partitionJoin α BNg P) ⁻¹' {f1} ∩ (partitionJoin α BNg Q) ⁻¹' {f2} := by ext x; simp
              rw [heq]
              exact (measurableSet_preimage_partitionJoin BNg hP_meas f1).inter
                (measurableSet_preimage_partitionJoin BNg hQ_meas f2)
          have hmeas2 : ∀ p : (BNg → κ) × (BNg → (Cbox → ι)),
              MeasurableSet ((fun x => (partitionJoin α BNg Q x, partitionJoin α BNg Q' x)) ⁻¹' {p}) :=
            fun ⟨f1, f2⟩ => by
              have heq : (fun x => (partitionJoin α BNg Q x, partitionJoin α BNg Q' x)) ⁻¹' {(f1, f2)} =
                  (partitionJoin α BNg Q) ⁻¹' {f1} ∩ (partitionJoin α BNg Q') ⁻¹' {f2} := by ext x; simp
              rw [heq]
              exact (measurableSet_preimage_partitionJoin BNg hQ_meas f1).inter
                (measurableSet_preimage_partitionJoin BNg hQ'_meas f2)
          refine shannonEntropy_mono_comap hmeas1 hmeas2 ?_
          rw [comap_prod_top, comap_prod_top]
          exact sup_le (hPBN_le_Q'BN.trans le_sup_right) le_sup_left
        have hQ'BN_le_shifted :
            shannonEntropy μ (partitionJoin α BNg Q') ≤
              shannonEntropy μ
                (partitionJoin α ((lexFolnerBox d (N + 2 * K)).image Multiplicative.ofAdd) P) := by
          let sK : Fin (d + 1) → ℤ := fun j => if j.1 = d then (K : ℤ) else 0
          have hshift :
              shannonEntropy μ (partitionJoin α BNg Q') =
              shannonEntropy μ ((partitionJoin α BNg Q') ∘ α.act (Multiplicative.ofAdd sK)) :=
            (shannonEntropy_measurePreserving (α.mp (Multiplicative.ofAdd sK))
              (measurableSet_preimage_partitionJoin BNg hQ'_meas)).symm
          rw [hshift]
          refine shannonEntropy_mono_comap
            (fun f => (α.act _).measurable (measurableSet_preimage_partitionJoin BNg hQ'_meas f))
            (measurableSet_preimage_partitionJoin _ hP_meas) ?_
          rw [← MeasurableSpace.comap_comp, comap_partitionJoin, comap_partitionJoin]
          simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
          refine iSup₂_le fun g hg => ?_
          rcases Finset.mem_image.mp hg with ⟨v, hvB, rfl⟩
          have hQ'_comap :
              MeasurableSpace.comap ((fun x => Q' (α.act (Multiplicative.ofAdd v) x)) ∘
                α.act (Multiplicative.ofAdd sK)) ⊤ =
              MeasurableSpace.comap (α.act (Multiplicative.ofAdd (v + sK)))
                (MeasurableSpace.comap Q' ⊤) := by
            rw [MeasurableSpace.comap_comp]
            congr 1
            ext x
            simp [Function.comp_apply, ofAdd_add, ← α.act_mul]
          rw [hQ'_comap]
          simp only [Q', comap_partitionJoin, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
          refine iSup₂_le fun c hc => ?_
          rcases Finset.mem_image.mp hc with ⟨u, huC, rfl⟩
          have hact : (fun x => P (α.act (Multiplicative.ofAdd u) x)) ∘
                α.act (Multiplicative.ofAdd (v + sK)) =
              fun x => P (α.act (Multiplicative.ofAdd (u + v + sK)) x) := by
            ext x
            simp only [Function.comp_apply, ← α.act_mul, ← ofAdd_add, add_assoc]
          rw [hact]
          have hmem : u + v + sK ∈ lexFolnerBox d (N + 2 * K) := by
            simp only [BN, lexFolnerBox, cubeBox, Fintype.mem_piFinset] at hvB huC ⊢
            intro j
            specialize hvB j
            specialize huC j
            simp only [Finset.mem_Icc] at huC
            split_ifs at hvB ⊢ with hj
            · simp only [Finset.mem_Ico, Pi.add_apply, sK, hj, ↓reduceIte] at hvB ⊢
              push_cast; omega
            · simp only [Finset.mem_Icc, Pi.add_apply, sK, hj, ↓reduceIte, add_zero] at hvB ⊢
              push_cast; omega
          exact le_iSup₂_of_le (Multiplicative.ofAdd (u + v + sK))
            (Finset.mem_image.mpr ⟨u + v + sK, hmem, rfl⟩) le_rfl
        have hsubadd :
            condEntropy μ (partitionJoin α BNg Q) (MeasurableSpace.comap (partitionJoin α BNg Q') ⊤) ≤
              (BN.card : ℝ) * ε := by
          calc
            condEntropy μ (partitionJoin α BNg Q)
                (MeasurableSpace.comap (partitionJoin α BNg Q') ⊤)
                ≤ (BNg.card : ℝ) * condEntropy μ Q (MeasurableSpace.comap Q' ⊤) :=
                  condEntropy_subadd BNg hQ_meas hQ'_meas
            _ = (BN.card : ℝ) * condEntropy μ Q (MeasurableSpace.comap Q' ⊤) := by rw [hBN_card_eq]
            _ ≤ (BN.card : ℝ) * ε := mul_le_mul_of_nonneg_left hKε.le (Nat.cast_nonneg _)
        calc
          shannonEntropy μ (fun x => (partitionJoin α BNg P x, partitionJoin α BNg Q x))
              ≤ shannonEntropy μ (fun x => (partitionJoin α BNg Q x, partitionJoin α BNg Q' x)) :=
                hpair_le
          _ = shannonEntropy μ (partitionJoin α BNg Q') +
                condEntropy μ (partitionJoin α BNg Q)
                  (MeasurableSpace.comap (partitionJoin α BNg Q') ⊤) :=
                shannonEntropy_prod (measurableSet_preimage_partitionJoin BNg hQ_meas)
                  (measurableSet_preimage_partitionJoin BNg hQ'_meas)
          _ ≤ shannonEntropy μ
                (partitionJoin α ((lexFolnerBox d (N + 2 * K)).image Multiplicative.ofAdd) P) +
              (BN.card : ℝ) * ε := add_le_add hQ'BN_le_shifted hsubadd
      -- Combine Steps B, C, D and divide by `|B_N|`
      have hcomb :
          shannonEntropy μ (partitionJoin α BNg Q) +
            (BN.card : ℝ) * condEntropy μ P (revLexPast α P) ≤
          shannonEntropy μ
            (partitionJoin α ((lexFolnerBox d (N + 2 * K)).image Multiplicative.ofAdd) P) +
          (BN.card : ℝ) * ε := by linarith
      have hdiv := div_le_div_of_nonneg_right hcomb hBN_pos.le
      have hLHS_eq :
          (shannonEntropy μ (partitionJoin α BNg Q) +
            (BN.card : ℝ) * condEntropy μ P (revLexPast α P)) / (BN.card : ℝ) =
          shannonEntropy μ (partitionJoin α BNg Q) / (BN.card : ℝ) +
            condEntropy μ P (revLexPast α P) := by
        field_simp [hBN_pos.ne']
      have hRHS_eq :
          (shannonEntropy μ
              (partitionJoin α ((lexFolnerBox d (N + 2 * K)).image Multiplicative.ofAdd) P) +
            (BN.card : ℝ) * ε) / (BN.card : ℝ) =
          (shannonEntropy μ
              (partitionJoin α ((lexFolnerBox d (N + 2 * K)).image Multiplicative.ofAdd) P) /
              ((lexFolnerBox d (N + 2 * K)).card : ℝ)) *
            (((lexFolnerBox d (N + 2 * K)).card : ℝ) / (BN.card : ℝ)) + ε := by
        field_simp [hBN_pos.ne', hBM_pos.ne']
      rw [hLHS_eq, hRHS_eq] at hdiv
      exact hdiv
    -- Take `N → ∞`
    have hLHS_tend : Tendsto (fun N : ℕ =>
        shannonEntropy μ (partitionJoin α ((lexFolnerBox d N).image Multiplicative.ofAdd) Q) /
          ((lexFolnerBox d N).card : ℝ) + condEntropy μ P (revLexPast α P))
        atTop (nhds (condEntropy μ Q (revLexPast α Q) + condEntropy μ P (revLexPast α P))) :=
      (lemma9_lex_entropy_eq α hQ_meas).add tendsto_const_nhds
    have hP_shift : Tendsto (fun N : ℕ =>
        shannonEntropy μ
          (partitionJoin α ((lexFolnerBox d (N + 2 * K)).image Multiplicative.ofAdd) P) /
          ((lexFolnerBox d (N + 2 * K)).card : ℝ))
        atTop (nhds (condEntropy μ P (revLexPast α P))) :=
      (lemma9_lex_entropy_eq α hP_meas).comp (tendsto_add_atTop_nat (2 * K))
    have hRHS_tend : Tendsto (fun N : ℕ =>
        (shannonEntropy μ
            (partitionJoin α ((lexFolnerBox d (N + 2 * K)).image Multiplicative.ofAdd) P) /
            ((lexFolnerBox d (N + 2 * K)).card : ℝ)) *
          (((lexFolnerBox d (N + 2 * K)).card : ℝ) / ((lexFolnerBox d N).card : ℝ)) + ε)
        atTop (nhds (condEntropy μ P (revLexPast α P) + ε)) := by
      simpa using (hP_shift.mul (tendsto_card_lexFolnerBox_shift_div d K)).add tendsto_const_nhds
    have hlim_le :
        condEntropy μ Q (revLexPast α Q) + condEntropy μ P (revLexPast α P) ≤
          condEntropy μ P (revLexPast α P) + ε :=
      le_of_tendsto_of_tendsto hLHS_tend hRHS_tend
        (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact hN_ineq N hN)
    rw [dynEntropyZr_eq_condEntropy_revLexPast α hQ_meas]
    linarith
  have hnn : 0 ≤ dynEntropyZr α Q := by
    rw [dynEntropyZr_eq_condEntropy_revLexPast α hQ_meas]
    refine condEntropy_nonneg hQ_meas ?_
    refine iSup₂_le fun u _ => comap_top_le_iff.mpr fun j => ?_
    exact (α.act (Multiplicative.ofAdd u)).measurable (hQ_meas j)
  by_contra hne
  have hpos : 0 < dynEntropyZr α Q := lt_of_le_of_ne hnn (Ne.symm hne)
  linarith [hle_eps (dynEntropyZr α Q / 2) (half_pos hpos)]

/-- **Lemma 9 (partition form)**: for any surjective homomorphism `φ : ℤ^{d+1} → ℤ` and any
finite measurable partition `P`, every finite partition `Q` measurable w.r.t. `halfSpaceTail α φ P`
has `dynEntropyZr α Q = 0`. -/
theorem lemma9_halfspace_tail_dynEntropyZr_eq_zero {d : ℕ}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    (φ : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ)))
    (hφ : Function.Surjective φ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : X → ι} (hP : Measurable P)
    {Q : X → κ} (hQ_tail : MeasurableSpace.comap Q ⊤ ≤ halfSpaceTail α φ P) :
    dynEntropyZr α Q = 0 := by
  obtain ⟨e, he⟩ := exists_addEquiv_last_eq φ hφ
  have htail_eq : halfSpaceTail α φ P = halfSpaceTail (reindexAction α e) (lastCoordHom d) P := by
    unfold halfSpaceTail halfSpaceSigma
    refine iInf_congr fun m => ?_
    apply le_antisymm
    · refine iSup₂_le fun g hg => ?_
      let g' : Multiplicative (Fin (d + 1) → ℤ) :=
        Multiplicative.ofAdd (e (Multiplicative.toAdd g))
      have hg'_le : lastCoordHom d g' ≤ m := by
        change e (Multiplicative.toAdd g) (Fin.last d) ≤ m
        rw [he, ofAdd_toAdd]
        exact hg
      have hact : (fun x => P (α.act g x)) = fun x => P ((reindexAction α e).act g' x) := by
        ext x
        simp [reindexAction, g']
      rw [hact]
      exact le_iSup₂_of_le g' hg'_le le_rfl
    · refine iSup₂_le fun g' hg' => ?_
      let g : Multiplicative (Fin (d + 1) → ℤ) :=
        Multiplicative.ofAdd (e.symm (Multiplicative.toAdd g'))
      have hg_le : φ g ≤ m := by
        have h1 := he (e.symm (Multiplicative.toAdd g'))
        simp only [AddEquiv.apply_symm_apply] at h1
        change Multiplicative.toAdd g' (Fin.last d) ≤ m at hg'
        exact h1 ▸ hg'
      have hact : (fun x => P ((reindexAction α e).act g' x)) = fun x => P (α.act g x) := rfl
      rw [hact]
      exact le_iSup₂_of_le g hg_le le_rfl
  have hQ_meas : ∀ j : κ, MeasurableSet (Q ⁻¹' {j}) := by
    have hι_top : (‹MeasurableSpace ι› : MeasurableSpace ι) = ⊤ := measurableSpace_eq_top_of_fintype
    have hP_meas : ∀ i : ι, MeasurableSet (P ⁻¹' {i}) := fun i =>
      measurableSet_preimage_singleton_of_measurable hP i
    have hH0 : halfSpaceSigma α φ P 0 ≤ mX := by
      refine iSup₂_le fun g _ => ?_
      rw [hι_top]
      exact comap_top_le_iff.mpr fun i => (α.act g).measurable (hP_meas i)
    exact comap_top_le_iff.mp (hQ_tail.trans ((iInf_le _ (0 : ℤ)).trans hH0))
  have h0' : dynEntropyZr (reindexAction α e) Q = 0 :=
    lemma9_last_coord_dynEntropyZr_eq_zero (reindexAction α e) hP (htail_eq ▸ hQ_tail)
  exact dynEntropyZr_eq_zero_of_reindex α e hQ_meas h0'

/-- **Lemma 9 (`lem:crs`, Half-space tails lie in the full-group Pinsker factor)**:
for any surjective homomorphism `φ : ℤ^{d+1} → ℤ` and any finite measurable partition `P`,
`halfSpaceTail α φ P ≤ pinskerFactorZr α`. -/
theorem lemma9_halfspace_tail_in_pinsker {d : ℕ}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    (φ : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ)))
    (hφ : Function.Surjective φ)
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : X → ι} (hP : Measurable P) :
    halfSpaceTail α φ P ≤ pinskerFactorZr α := by
  classical
  have hι_top : (‹MeasurableSpace ι› : MeasurableSpace ι) = ⊤ := measurableSpace_eq_top_of_fintype
  have hP_meas : ∀ i : ι, MeasurableSet (P ⁻¹' {i}) := fun i =>
    measurableSet_preimage_singleton_of_measurable hP i
  have htail_le_mX : halfSpaceTail α φ P ≤ mX := by
    refine (iInf_le _ (0 : ℤ)).trans (iSup₂_le fun g _ => ?_)
    rw [hι_top]
    exact comap_top_le_iff.mpr fun i => (α.act g).measurable (hP_meas i)
  intro s hs
  let Q : X → Fin 2 := fun x => if x ∈ s then 1 else 0
  have hQ_comap_le : MeasurableSpace.comap Q ⊤ ≤ halfSpaceTail α φ P := by
    rw [comap_top_le_iff]
    intro i
    fin_cases i
    · have heq : Q ⁻¹' {0} = sᶜ := by ext x; simp [Q]
      change MeasurableSet[halfSpaceTail α φ P] (Q ⁻¹' {0})
      rw [heq]; exact hs.compl
    · have heq : Q ⁻¹' {1} = s := by ext x; simp [Q]
      change MeasurableSet[halfSpaceTail α φ P] (Q ⁻¹' {1})
      rw [heq]; exact hs
  have hQ_meas : Measurable Q := by
    rw [measurable_iff_comap_le]
    exact (MeasurableSpace.comap_mono le_top).trans (hQ_comap_le.trans htail_le_mX)
  have hdyn0 : dynEntropyZr α Q = 0 :=
    lemma9_halfspace_tail_dynEntropyZr_eq_zero α φ hφ hP hQ_comap_le
  have hle_pinsker : MeasurableSpace.comap Q ⊤ ≤ pinskerFactorZr α := by
    unfold pinskerFactorZr
    exact le_iSup_of_le 2 (le_iSup_of_le Q (le_iSup_of_le hQ_meas (le_iSup_of_le hdyn0 le_rfl)))
  have hs_eq : s = Q ⁻¹' {1} := by ext x; simp [Q]
  rw [hs_eq]
  exact hle_pinsker _ ⟨{1}, trivial, rfl⟩

end HalfSpaceTailPinsker

end BoxGowers
