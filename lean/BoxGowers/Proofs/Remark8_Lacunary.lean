/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Proofs.Lemma7_Gowers
public import Mathlib.Dynamics.BirkhoffSum.Maximal

/-!
# BoxGowers.Proofs.Remark8_Lacunary — Lacunary Borel–Cantelli and maximal ergodic transfer

Complete Lean 4 formalization of:
- `remark8_lacunary_gowers`: Remark 8 (`rem:lacunary`) for finite-interval
  Gowers uniformity norms `‖ã_N(x, ·)‖_{U^q([1, N])}`.
- `remark8_lacunary_avg`: Remark 8 for weighted multiple ergodic averages `multAvg w (a x) N`.
- `ae_eventually_birkhoff_le` & `ae_tendsto_sup_birkhoff_zero`: unconditional maximal ergodic
  + Borel–Cantelli transfer (via Mathlib's `mul_measureReal_lt_birkhoffAverageSup_le_integral`).
-/

@[expose] public section

open scoped BigOperators ENNReal
open Finset Filter MeasureTheory Topology

namespace BoxGowers

/-! ### Helper lemmas: Tonelli a.e. convergence and lacunary bracketing -/

/-- If `f j ≥ 0` are measurable and integrable with `∑' j, ∫ f j dμ < ∞`, then `f j x → 0`
for `μ`-almost every `x`. -/
lemma ae_tendsto_zero_of_summable_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} (hf_meas : ∀ j, Measurable (f j)) (hf_nonneg : ∀ j x, 0 ≤ f j x)
    (hf_int : ∀ j, Integrable (f j) μ) (hsum : Summable (fun j => ∫ x, f j x ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun j : ℕ => f j x) atTop (nhds 0) := by
  have hlint :
      ∫⁻ x, (∑' j : ℕ, ENNReal.ofReal (f j x)) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun j => (hf_meas j).ennreal_ofReal.aemeasurable)]
    have hEq : ∀ j : ℕ, ∫⁻ x, ENNReal.ofReal (f j x) ∂μ = ENNReal.ofReal (∫ x, f j x ∂μ) :=
      fun j => (ofReal_integral_eq_lintegral_ofReal (hf_int j)
        (ae_of_all _ (hf_nonneg j))).symm
    simp_rw [hEq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (hf_nonneg j)) hsum]
    exact ENNReal.ofReal_ne_top
  have hmeas_sum : AEMeasurable (fun x => ∑' j : ℕ, ENNReal.ofReal (f j x)) μ := by
    fun_prop
  filter_upwards [ae_lt_top' hmeas_sum hlint] with x hx
  have hne : (∑' j : ℕ, ENNReal.ofReal (f j x)) ≠ ⊤ := hx.ne
  have hsummable_toReal : Summable (fun j : ℕ => (ENNReal.ofReal (f j x)).toReal) :=
    ENNReal.summable_toReal hne
  have hsummable : Summable (fun j : ℕ => f j x) := by
    refine hsummable_toReal.congr fun j => ?_
    exact ENNReal.toReal_ofReal (hf_nonneg j x)
  exact hsummable.tendsto_atTop_zero

/-- Lacunary sequence `N_j = ⌊(1 + η)^j⌋`. -/
noncomputable def lacunarySeq (η : ℝ) (j : ℕ) : ℕ :=
  Nat.floor ((1 + η) ^ j)

lemma lacunarySeq_ge_one {η : ℝ} (hη : 0 < η) (j : ℕ) : 1 ≤ lacunarySeq η j := by
  unfold lacunarySeq
  exact Nat.le_floor (by
    push_cast
    exact one_le_pow₀ (by linarith))

lemma lacunarySeq_mono {η : ℝ} (hη : 0 < η) : Monotone (lacunarySeq η) := by
  intro i j hij
  unfold lacunarySeq
  exact Nat.floor_mono (pow_le_pow_right₀ (by linarith) hij)

lemma lacunarySeq_tendsto_atTop {η : ℝ} (hη : 0 < η) :
    Tendsto (lacunarySeq η) atTop atTop := by
  have h1 : Tendsto (fun j : ℕ => (1 + η) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  rw [tendsto_atTop_atTop] at h1 ⊢
  intro b
  obtain ⟨J, hJ⟩ := h1 (b : ℝ)
  exact ⟨J, fun j hj => Nat.le_floor (hJ j hj)⟩

lemma lacunarySeq_bracket {η : ℝ} (hη : 0 < η) (J₀ : ℕ) {N : ℕ}
    (hN : lacunarySeq η J₀ ≤ N) :
    ∃ j : ℕ, J₀ ≤ j ∧ lacunarySeq η j ≤ N ∧ N < lacunarySeq η (j + 1) := by
  classical
  have hex : ∃ k : ℕ, N < lacunarySeq η k := by
    obtain ⟨k, hk⟩ := (tendsto_atTop_atTop.mp (lacunarySeq_tendsto_atTop hη)) (N + 1)
    exact ⟨k, by have := hk k le_rfl; omega⟩
  let k := Nat.find hex
  have hk_gt : N < lacunarySeq η k := Nat.find_spec hex
  have hk_gt_J0 : J₀ < k := by
    by_contra hle
    push Not at hle
    have := lacunarySeq_mono hη hle
    omega
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · have hlt : k - 1 < k := by omega
    have hnot := Nat.find_min hex hlt
    omega
  · have : k - 1 + 1 = k := by omega
    rw [this]; exact hk_gt

lemma lacunarySeq_gap_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {j N : ℕ}
    (hlo : lacunarySeq η j ≤ N) (hhi : N < lacunarySeq η (j + 1)) :
    ((N - lacunarySeq η j : ℕ) : ℝ) / (N : ℝ) ≤ η + 2 / (lacunarySeq η j : ℝ) := by
  have hNj_pos : (0 : ℝ) < (lacunarySeq η j : ℝ) := by
    exact_mod_cast lacunarySeq_ge_one hη0 j
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hNj_pos (by exact_mod_cast hlo)
  have h1 : (N : ℝ) ≤ (lacunarySeq η (j + 1) : ℝ) := by exact_mod_cast hhi.le
  have h2 : (lacunarySeq η (j + 1) : ℝ) ≤ (1 + η) ^ (j + 1) :=
    Nat.floor_le (by positivity)
  have h3 : (1 + η) ^ j < (lacunarySeq η j : ℝ) + 1 := Nat.lt_floor_add_one _
  have h4 : (1 + η) ^ (j + 1) ≤ (1 + η) * ((lacunarySeq η j : ℝ) + 1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h3.le (by linarith)
  have h5 : (N : ℝ) - (lacunarySeq η j : ℝ) ≤ η * (lacunarySeq η j : ℝ) + 2 := by
    nlinarith
  have hsub : ((N - lacunarySeq η j : ℕ) : ℝ) = (N : ℝ) - (lacunarySeq η j : ℝ) := by
    rw [Nat.cast_sub hlo]
  rw [hsub]
  have h6 : (N : ℝ) - (lacunarySeq η j : ℝ) ≤ η * (N : ℝ) + 2 := by
    have : (lacunarySeq η j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlo
    nlinarith
  calc
    ((N : ℝ) - (lacunarySeq η j : ℝ)) / (N : ℝ)
      ≤ (η * (N : ℝ) + 2) / (N : ℝ) := div_le_div_of_nonneg_right h6 hN_pos.le
    _ = η + 2 / (N : ℝ) := by field_simp
    _ ≤ η + 2 / (lacunarySeq η j : ℝ) := by gcongr

/-! ### Measurability of `gowersNorm` and `multAvg` -/

lemma measurable_parityConj (m : ℕ) : Measurable (parityConj m) := by
  unfold parityConj
  split_ifs
  · exact measurable_id
  · exact Complex.continuous_conj.measurable

lemma measurable_gowersNorm_truncSeq {X : Type*} [MeasurableSpace X]
    {a : X → ℤ → ℂ} (ha : ∀ n : ℤ, Measurable (fun x => a x n)) (q N : ℕ) :
    Measurable (fun x => gowersNorm q N (truncSeq N (a x))) := by
  have htrunc : ∀ n : ℤ, Measurable (fun x => truncSeq N (a x) n) := by
    intro n
    unfold truncSeq
    split_ifs
    · exact ha n
    · exact measurable_const
  unfold gowersNorm
  split_ifs with h0 h1
  · exact measurable_const
  · exact (measurable_const.mul (Finset.measurable_sum _ fun n _ => htrunc n)).norm
  · push Not at h0
    simp only [gowersPow, gowersInner, h0.1, h0.2, h1, or_self, ↓reduceIte]
    have hinner : Measurable (fun x =>
        ((1 : ℂ) / (N : ℂ) ^ (q + 1)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ h : Fin q → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ∏ ε : Fin q → Bool,
                parityConj (cubeWeight ε)
                  (truncSeq N (a x) (n + cubeDot ε (fun j => (h j).1)))) := by
      refine measurable_const.mul (Finset.measurable_sum _ fun n _ => ?_)
      refine Finset.measurable_sum _ fun h _ => ?_
      refine Finset.measurable_prod _ fun ε _ => ?_
      exact (measurable_parityConj _).comp (htrunc _)
    exact (Complex.measurable_re.comp hinner).pow_const _

lemma measurable_multAvg {X : Type*} [MeasurableSpace X]
    (w : ℕ → ℂ) {a : X → ℤ → ℂ} (ha : ∀ n : ℤ, Measurable (fun x => a x n)) (N : ℕ) :
    Measurable (fun x => multAvg w (a x) N) := by
  unfold multAvg
  split_ifs
  · exact measurable_const
  · exact measurable_const.mul
      (Finset.measurable_sum _ fun n _ => measurable_const.mul (ha (n : ℤ)))

/-! ### Remark 8 for Gowers uniformity norms and weighted averages -/

/-- **Remark 8 (`rem:lacunary`) for Gowers norms**:
if `∑_j E_μ[‖ã_{N_j}(x, ·)‖_{U^q([1, N_j])}^{2^q}] < ∞` along every lacunary sequence
`N_j = ⌊(1 + η)^j⌋` with rational `η ∈ (0, 1)`, then `‖ã_N(x, ·)‖_{U^q([1, N])} → 0`
for `μ`-almost every `x`. -/
theorem remark8_lacunary_gowers {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ]
    {q : ℕ} (hq : 1 ≤ q)
    {a : X → ℤ → ℂ} (ha_meas : ∀ n : ℤ, Measurable (fun x => a x n))
    (ha_bdd : ∀ x n, ‖a x n‖ ≤ 1)
    (hsum : ∀ η : ℚ, 0 < (η : ℝ) → (η : ℝ) < 1 →
      Summable (fun j : ℕ =>
        ∫ x, (gowersNorm q (Nat.floor ((1 + (η : ℝ)) ^ j))
          (truncSeq (Nat.floor ((1 + (η : ℝ)) ^ j)) (a x))) ^ (2 ^ q) ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (a x))) atTop (nhds 0) := by
  -- Step 1: for each rational `η ∈ (0, 1)`, `gowersNorm q (N_j) (truncSeq N_j (a x)) → 0` a.e.
  let Q := { η : ℚ // 0 < (η : ℝ) ∧ (η : ℝ) < 1 }
  have hae_each : ∀ η : Q,
      ∀ᵐ x ∂μ, Tendsto (fun j : ℕ =>
        gowersNorm q (lacunarySeq (η.1 : ℝ) j)
          (truncSeq (lacunarySeq (η.1 : ℝ) j) (a x))) atTop (nhds 0) := by
    intro η
    let f : ℕ → X → ℝ := fun j x =>
      (gowersNorm q (lacunarySeq (η.1 : ℝ) j)
        (truncSeq (lacunarySeq (η.1 : ℝ) j) (a x))) ^ (2 ^ q)
    have hf_meas : ∀ j, Measurable (f j) := fun j =>
      (measurable_gowersNorm_truncSeq ha_meas q (lacunarySeq (η.1 : ℝ) j)).pow_const (2 ^ q)
    have hf_nonneg : ∀ j x, 0 ≤ f j x := fun j x =>
      pow_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _)) _
    have hf_int : ∀ j, Integrable (f j) μ := by
      intro j
      refine Integrable.of_bound (hf_meas j).aestronglyMeasurable
        (((2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ))) ^ (2 ^ q)) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (hf_nonneg j x)]
      have hbd : gowersNorm q (lacunarySeq (η.1 : ℝ) j)
          (truncSeq (lacunarySeq (η.1 : ℝ) j) (a x)) ≤ (2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ)) * 1 :=
        lemma7b_bound (lacunarySeq_ge_one η.2.1 j) hq (IsSupportedOnIcc.truncSeq _ _)
          zero_le_one (fun n => by
            unfold truncSeq; split_ifs
            · exact ha_bdd x n
            · simp)
      rw [mul_one] at hbd
      exact pow_le_pow_left₀ (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _)) hbd (2 ^ q)
    have hf_tendsto := ae_tendsto_zero_of_summable_integral hf_meas hf_nonneg hf_int
      (hsum η.1 η.2.1 η.2.2)
    filter_upwards [hf_tendsto] with x hx
    rw [Metric.tendsto_atTop] at hx ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hx (ε ^ (2 ^ q)) (pow_pos hε _)
    refine ⟨J, fun j hj => ?_⟩
    have h1 := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg j x)] at h1
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _))]
    exact lt_of_pow_lt_pow_left₀ (2 ^ q) hε.le h1
  -- Step 2: intersect over the countable set `Q`
  have hae_all : ∀ᵐ x ∂μ, ∀ η : Q,
      Tendsto (fun j : ℕ =>
        gowersNorm q (lacunarySeq (η.1 : ℝ) j)
          (truncSeq (lacunarySeq (η.1 : ℝ) j) (a x))) atTop (nhds 0) :=
    ae_all_iff.mpr hae_each
  -- Step 3: deterministic lacunary interpolation for each `x`
  filter_upwards [hae_all] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick rational `η ∈ (0, 1)` such that `2^(q + 2^q) * η < (ε / 2)^(2^q)`
  let δ : ℝ := min (1 : ℝ) ((ε / 2) ^ (2 ^ q) / (2 : ℝ) ^ (q + 2 ^ q))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨ηq, hη_pos, hη_lt⟩ := exists_rat_btwn hδ
  have hη1 : (ηq : ℝ) < 1 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_small : (2 : ℝ) ^ (q + 2 ^ q) * (ηq : ℝ) < (ε / 2) ^ (2 ^ q) := by
    have hlt : (ηq : ℝ) < (ε / 2) ^ (2 ^ q) / (2 : ℝ) ^ (q + 2 ^ q) :=
      lt_of_lt_of_le hη_lt (min_le_right _ _)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (q + 2 ^ q) := by positivity
    have := (lt_div_iff₀ hpos).mp hlt
    linarith
  let η : Q := ⟨ηq, hη_pos, hη1⟩
  -- Pick `J₁` so `gowersNorm q N_j < ε / 2` and `2 / N_j ≤ η` for all `j ≥ J₁`
  have hlim := Metric.tendsto_atTop.mp (hx η) (ε / 2) (by linarith)
  obtain ⟨J₁, hJ₁⟩ := hlim
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (ηq : ℝ))
  obtain ⟨J₂, hJ₂⟩ := (tendsto_atTop_atTop.mp (lacunarySeq_tendsto_atTop hη_pos)) K
  let J₀ := max J₁ J₂
  refine ⟨lacunarySeq (ηq : ℝ) J₀, fun N hN => ?_⟩
  obtain ⟨j, hj, hlo, hhi⟩ := lacunarySeq_bracket hη_pos J₀ hN
  have hNj1 : 1 ≤ lacunarySeq (ηq : ℝ) j := lacunarySeq_ge_one hη_pos j
  have hN1 : 1 ≤ N := le_trans hNj1 hlo
  -- Bound main term `gowersNorm q N (truncSeq N_j (a x))`
  have hmain : gowersNorm q N (truncSeq (lacunarySeq (ηq : ℝ) j) (a x)) < ε / 2 := by
    calc
      gowersNorm q N (truncSeq (lacunarySeq (ηq : ℝ) j) (a x))
        ≤ gowersNorm q (lacunarySeq (ηq : ℝ) j) (truncSeq (lacunarySeq (ηq : ℝ) j) (a x)) :=
          gowersNorm_scale_down hNj1 hlo (IsSupportedOnIcc.truncSeq _ _)
      _ < ε / 2 := by
          have := hJ₁ j (le_trans (le_max_left _ _) hj)
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _))] at this
          exact this
  -- Bound gap term `gowersNorm q N (truncSeq N (a x) - truncSeq N_j (a x))`
  have h2div : 2 / (lacunarySeq (ηq : ℝ) j : ℝ) ≤ (ηq : ℝ) := by
    have hgeK : K ≤ lacunarySeq (ηq : ℝ) j := hJ₂ j (le_trans (le_max_right _ _) hj)
    have hgt : 2 / (ηq : ℝ) < (lacunarySeq (ηq : ℝ) j : ℝ) :=
      lt_of_lt_of_le hK (by exact_mod_cast hgeK)
    have hpos : (0 : ℝ) < (lacunarySeq (ηq : ℝ) j : ℝ) := by exact_mod_cast hNj1
    rw [div_le_iff₀ hpos]
    have := (div_lt_iff₀ hη_pos).mp hgt
    linarith
  have hgap_frac : ((N - lacunarySeq (ηq : ℝ) j : ℕ) : ℝ) / (N : ℝ) ≤ 2 * (ηq : ℝ) := by
    have := lacunarySeq_gap_le hη_pos hη1 hlo hhi
    linarith
  have hdiff_l1 :
      ((1 : ℝ) / (N : ℝ)) *
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖truncSeq N (a x) n - truncSeq (lacunarySeq (ηq : ℝ) j) (a x) n‖ ≤
      ((N - lacunarySeq (ηq : ℝ) j : ℕ) : ℝ) / (N : ℝ) := by
    have hsum_le :
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖truncSeq N (a x) n - truncSeq (lacunarySeq (ηq : ℝ) j) (a x) n‖ ≤
        ((N - lacunarySeq (ηq : ℝ) j : ℕ) : ℝ) := by
      let S_hi := Finset.Icc ((lacunarySeq (ηq : ℝ) j : ℤ) + 1) (N : ℤ)
      have hsub : S_hi ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
        intro n hn
        simp only [S_hi, Finset.mem_Icc] at hn ⊢
        omega
      have heq_sum :
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖truncSeq N (a x) n - truncSeq (lacunarySeq (ηq : ℝ) j) (a x) n‖ =
          ∑ n ∈ S_hi,
            ‖truncSeq N (a x) n - truncSeq (lacunarySeq (ηq : ℝ) j) (a x) n‖ := by
        symm
        refine Finset.sum_subset hsub fun n hn hnot => ?_
        simp only [Finset.mem_Icc] at hn
        simp only [S_hi, Finset.mem_Icc] at hnot
        have hle_Nj : n ≤ (lacunarySeq (ηq : ℝ) j : ℤ) := by omega
        simp [truncSeq, hn.1, hn.2, hle_Nj]
      rw [heq_sum]
      calc
        ∑ n ∈ S_hi, ‖truncSeq N (a x) n - truncSeq (lacunarySeq (ηq : ℝ) j) (a x) n‖
          ≤ ∑ _n ∈ S_hi, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            simp only [S_hi, Finset.mem_Icc] at hn
            have h1 : 1 ≤ n ∧ n ≤ (N : ℤ) := ⟨by omega, hn.2⟩
            have h2 : ¬ (n ≤ (lacunarySeq (ηq : ℝ) j : ℤ)) := by omega
            simp [truncSeq, h1, h2]
            exact ha_bdd x n
        _ = (S_hi.card : ℝ) := by simp
        _ = ((N - lacunarySeq (ηq : ℝ) j : ℕ) : ℝ) := by
            have hcard : S_hi.card = N - lacunarySeq (ηq : ℝ) j := by
              simp only [S_hi, Int.card_Icc]
              omega
            rw [hcard]
    calc
      ((1 : ℝ) / (N : ℝ)) *
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖truncSeq N (a x) n - truncSeq (lacunarySeq (ηq : ℝ) j) (a x) n‖
        ≤ ((1 : ℝ) / (N : ℝ)) * ((N - lacunarySeq (ηq : ℝ) j : ℕ) : ℝ) := by
          gcongr
      _ = ((N - lacunarySeq (ηq : ℝ) j : ℕ) : ℝ) / (N : ℝ) := by ring
  have hdiff_pow :
      (gowersNorm q N (truncSeq N (a x) - truncSeq (lacunarySeq (ηq : ℝ) j) (a x))) ^ (2 ^ q) <
        (ε / 2) ^ (2 ^ q) := by
    have hsym := lemma7b_sym_l1 hN1 hq (IsSupportedOnIcc.truncSeq N (a x))
      ((IsSupportedOnIcc.truncSeq (lacunarySeq (ηq : ℝ) j) (a x)).mono hlo) zero_le_one
      (fun n => by unfold truncSeq; split_ifs; exact ha_bdd x n; simp)
      (fun n => by unfold truncSeq; split_ifs; exact ha_bdd x n; simp)
    have hpow2 : (2 : ℝ) ^ q * (2 * 1) ^ (2 ^ q - 1) * (2 * (ηq : ℝ)) =
        (2 : ℝ) ^ (q + 2 ^ q) * (ηq : ℝ) := by
      have hge1 : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by norm_num)
      rw [mul_one, ← pow_add, ← mul_assoc, mul_comm _ (2 : ℝ), ← pow_succ']
      congr 2
      omega
    calc
      (gowersNorm q N (truncSeq N (a x) - truncSeq (lacunarySeq (ηq : ℝ) j) (a x))) ^ (2 ^ q)
        ≤ (2 : ℝ) ^ q * (2 * 1) ^ (2 ^ q - 1) *
            (((1 : ℝ) / (N : ℝ)) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ‖truncSeq N (a x) n - truncSeq (lacunarySeq (ηq : ℝ) j) (a x) n‖) := hsym
      _ ≤ (2 : ℝ) ^ q * (2 * 1) ^ (2 ^ q - 1) * (2 * (ηq : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans hdiff_l1 hgap_frac) (by positivity)
      _ = (2 : ℝ) ^ (q + 2 ^ q) * (ηq : ℝ) := hpow2
      _ < (ε / 2) ^ (2 ^ q) := hη_small
  have hdiff_lt :
      gowersNorm q N (truncSeq N (a x) - truncSeq (lacunarySeq (ηq : ℝ) j) (a x)) < ε / 2 :=
    lt_of_pow_lt_pow_left₀ (2 ^ q) (by linarith) hdiff_pow
  -- Combine via Gowers triangle inequality
  have htri :
      gowersNorm q N (truncSeq N (a x)) ≤
        gowersNorm q N (truncSeq (lacunarySeq (ηq : ℝ) j) (a x)) +
        gowersNorm q N (truncSeq N (a x) - truncSeq (lacunarySeq (ηq : ℝ) j) (a x)) := by
    have heq : truncSeq N (a x) =
        truncSeq (lacunarySeq (ηq : ℝ) j) (a x) +
          (truncSeq N (a x) - truncSeq (lacunarySeq (ηq : ℝ) j) (a x)) := by
      ext n; simp
    conv_lhs => rw [heq]
    exact lemma7a_triangle hN1 hq
      ((IsSupportedOnIcc.truncSeq _ _).mono hlo)
      ((IsSupportedOnIcc.truncSeq _ _).sub ((IsSupportedOnIcc.truncSeq _ _).mono hlo))
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _))]
  linarith

/-- **Remark 8 (`rem:lacunary`) for weighted multiple ergodic averages**:
if `∑_j ∫ ‖multAvg w (a x) N_j‖^2 dμ < ∞` along every lacunary sequence `N_j = ⌊(1 + η)^j⌋`
with rational `η ∈ (0, 1)`, then `multAvg w (a x) N → 0` for `μ`-almost every `x`. -/
theorem remark8_lacunary_avg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ]
    {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ ≤ 1)
    {a : X → ℤ → ℂ} (ha_meas : ∀ n : ℤ, Measurable (fun x => a x n))
    (ha_bdd : ∀ x n, ‖a x n‖ ≤ 1)
    (hsum : ∀ η : ℚ, 0 < (η : ℝ) → (η : ℝ) < 1 →
      Summable (fun j : ℕ =>
        ∫ x, ‖multAvg w (a x) (Nat.floor ((1 + (η : ℝ)) ^ j))‖ ^ 2 ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (a x) N) atTop (nhds 0) := by
  let Q := { η : ℚ // 0 < (η : ℝ) ∧ (η : ℝ) < 1 }
  have havg_bdd : ∀ (x : X) (N : ℕ), ‖multAvg w (a x) N‖ ≤ 1 := by
    intro x N
    unfold multAvg
    split_ifs with hN0
    · simp
    · have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [norm_mul]
      have h1 : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
      rw [h1]
      calc
        ((1 : ℝ) / (N : ℝ)) * ‖∑ n ∈ Finset.Icc 1 N, w n * a x (n : ℤ)‖
          ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖w n * a x (n : ℤ)‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
            gcongr with n _
            rw [norm_mul]
            calc ‖w n‖ * ‖a x (n : ℤ)‖ ≤ 1 * 1 :=
                  mul_le_mul (hw n) (ha_bdd x _) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = 1 := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            have hsub : N + 1 - 1 = N := by omega
            rw [hsub]
            field_simp
  have hae_each : ∀ η : Q,
      ∀ᵐ x ∂μ, Tendsto (fun j : ℕ => multAvg w (a x) (lacunarySeq (η.1 : ℝ) j)) atTop (nhds 0) := by
    intro η
    let f : ℕ → X → ℝ := fun j x => ‖multAvg w (a x) (lacunarySeq (η.1 : ℝ) j)‖ ^ 2
    have hf_meas : ∀ j, Measurable (f j) := fun j =>
      (measurable_multAvg w ha_meas _).norm.pow_const 2
    have hf_nonneg : ∀ j x, 0 ≤ f j x := fun _ _ => sq_nonneg _
    have hf_int : ∀ j, Integrable (f j) μ := fun j =>
      Integrable.of_bound (hf_meas j).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hf_nonneg j x)]
        have := havg_bdd x (lacunarySeq (η.1 : ℝ) j)
        nlinarith [norm_nonneg (multAvg w (a x) (lacunarySeq (η.1 : ℝ) j))])
    have hf_lim := ae_tendsto_zero_of_summable_integral hf_meas hf_nonneg hf_int
      (hsum η.1 η.2.1 η.2.2)
    filter_upwards [hf_lim] with x hx
    rw [Metric.tendsto_atTop] at hx ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hx (ε ^ 2) (pow_pos hε 2)
    refine ⟨J, fun j hj => ?_⟩
    have h1 := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
  have hae_all : ∀ᵐ x ∂μ, ∀ η : Q,
      Tendsto (fun j : ℕ => multAvg w (a x) (lacunarySeq (η.1 : ℝ) j)) atTop (nhds 0) :=
    ae_all_iff.mpr hae_each
  filter_upwards [hae_all] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 : ℝ) (ε / 8)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  obtain ⟨ηq, hη_pos, hη_lt⟩ := exists_rat_btwn hδ
  have hη1 : (ηq : ℝ) < 1 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_small : 4 * (ηq : ℝ) < ε / 2 := by
    have : (ηq : ℝ) < ε / 8 := lt_of_lt_of_le hη_lt (min_le_right _ _)
    linarith
  let η : Q := ⟨ηq, hη_pos, hη1⟩
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp (hx η) (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (ηq : ℝ))
  obtain ⟨J₂, hJ₂⟩ := (tendsto_atTop_atTop.mp (lacunarySeq_tendsto_atTop hη_pos)) K
  let J₀ := max J₁ J₂
  refine ⟨lacunarySeq (ηq : ℝ) J₀, fun N hN => ?_⟩
  obtain ⟨j, hj, hlo, hhi⟩ := lacunarySeq_bracket hη_pos J₀ hN
  have hNj1 : 1 ≤ lacunarySeq (ηq : ℝ) j := lacunarySeq_ge_one hη_pos j
  have hN1 : 1 ≤ N := le_trans hNj1 hlo
  have hN0 : N ≠ 0 := by omega
  have hNj0 : lacunarySeq (ηq : ℝ) j ≠ 0 := by omega
  -- Bound `‖multAvg w (a x) N - multAvg w (a x) N_j‖ ≤ 2 * (N - N_j) / N`
  have hdiff_le :
      ‖multAvg w (a x) N - multAvg w (a x) (lacunarySeq (ηq : ℝ) j)‖ ≤
        2 * (((N - lacunarySeq (ηq : ℝ) j : ℕ) : ℝ) / (N : ℝ)) := by
    simp only [multAvg, hN0, hNj0, ↓reduceIte]
    let M := lacunarySeq (ηq : ℝ) j
    have hsplit_sum :
        ∑ n ∈ Finset.Icc 1 N, w n * a x (n : ℤ) =
          (∑ n ∈ Finset.Icc 1 M, w n * a x (n : ℤ)) +
          (∑ n ∈ Finset.Icc (M + 1) N, w n * a x (n : ℤ)) := by
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        omega
      have hunion : Finset.Icc 1 M ∪ Finset.Icc (M + 1) N = Finset.Icc 1 N := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      rw [← hunion, Finset.sum_union hdisj]
    have hdecomp :
        ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc 1 N, w n * a x (n : ℤ) -
        ((1 : ℂ) / (M : ℂ)) * ∑ n ∈ Finset.Icc 1 M, w n * a x (n : ℤ) =
        (((1 : ℂ) / (N : ℂ)) - ((1 : ℂ) / (M : ℂ))) *
          (∑ n ∈ Finset.Icc 1 M, w n * a x (n : ℤ)) +
        ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (M + 1) N, w n * a x (n : ℤ) := by
      rw [hsplit_sum]; ring
    rw [hdecomp]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hNj1
    have hMleN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlo
    have h1 :
        ‖(((1 : ℂ) / (N : ℂ)) - ((1 : ℂ) / (M : ℂ))) *
          ∑ n ∈ Finset.Icc 1 M, w n * a x (n : ℤ)‖ ≤
        ((N - M : ℕ) : ℝ) / (N : ℝ) := by
      rw [norm_mul]
      have hcoef :
          ‖((1 : ℂ) / (N : ℂ)) - ((1 : ℂ) / (M : ℂ))‖ =
            ((N - M : ℕ) : ℝ) / ((N : ℝ) * (M : ℝ)) := by
        have hEq : ((1 : ℂ) / (N : ℂ)) - ((1 : ℂ) / (M : ℂ)) =
            (-((((N - M : ℕ) : ℝ) / ((N : ℝ) * (M : ℝ)) : ℝ) : ℂ)) := by
          have hsub : ((N - M : ℕ) : ℂ) = (N : ℂ) - (M : ℂ) := by
            rw [Nat.cast_sub hlo]
          push_cast [hsub]
          have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
          have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
          field_simp
          ring
        rw [hEq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hcoef]
      have hsum1 : ‖∑ n ∈ Finset.Icc 1 M, w n * a x (n : ℤ)‖ ≤ (M : ℝ) := by
        calc
          ‖∑ n ∈ Finset.Icc 1 M, w n * a x (n : ℤ)‖
            ≤ ∑ n ∈ Finset.Icc 1 M, ‖w n * a x (n : ℤ)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [norm_mul]
              calc ‖w n‖ * ‖a x (n : ℤ)‖ ≤ 1 * 1 :=
                    mul_le_mul (hw n) (ha_bdd x _) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          _ = (M : ℝ) := by
              simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
              have : M + 1 - 1 = M := by omega
              rw [this]
      calc
        ((N - M : ℕ) : ℝ) / ((N : ℝ) * (M : ℝ)) *
          ‖∑ n ∈ Finset.Icc 1 M, w n * a x (n : ℤ)‖
          ≤ ((N - M : ℕ) : ℝ) / ((N : ℝ) * (M : ℝ)) * (M : ℝ) := by gcongr
        _ = ((N - M : ℕ) : ℝ) / (N : ℝ) := by field_simp
    have h2 :
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (M + 1) N, w n * a x (n : ℤ)‖ ≤
        ((N - M : ℕ) : ℝ) / (N : ℝ) := by
      rw [norm_mul]
      have hNc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
      rw [hNc]
      have hsum2 : ‖∑ n ∈ Finset.Icc (M + 1) N, w n * a x (n : ℤ)‖ ≤ ((N - M : ℕ) : ℝ) := by
        calc
          ‖∑ n ∈ Finset.Icc (M + 1) N, w n * a x (n : ℤ)‖
            ≤ ∑ n ∈ Finset.Icc (M + 1) N, ‖w n * a x (n : ℤ)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc (M + 1) N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [norm_mul]
              calc ‖w n‖ * ‖a x (n : ℤ)‖ ≤ 1 * 1 :=
                    mul_le_mul (hw n) (ha_bdd x _) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          _ = ((N - M : ℕ) : ℝ) := by
              simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
              have : N + 1 - (M + 1) = N - M := by omega
              rw [this]
      calc
        ((1 : ℝ) / (N : ℝ)) * ‖∑ n ∈ Finset.Icc (M + 1) N, w n * a x (n : ℤ)‖
          ≤ ((1 : ℝ) / (N : ℝ)) * ((N - M : ℕ) : ℝ) := by gcongr
        _ = ((N - M : ℕ) : ℝ) / (N : ℝ) := by ring
    calc
      ‖(((1 : ℂ) / (N : ℂ)) - ((1 : ℂ) / (M : ℂ))) *
          ∑ n ∈ Finset.Icc 1 M, w n * a x (n : ℤ) +
        ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (M + 1) N, w n * a x (n : ℤ)‖
        ≤ ‖(((1 : ℂ) / (N : ℂ)) - ((1 : ℂ) / (M : ℂ))) *
            ∑ n ∈ Finset.Icc 1 M, w n * a x (n : ℤ)‖ +
          ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (M + 1) N, w n * a x (n : ℤ)‖ :=
          norm_add_le _ _
      _ ≤ ((N - M : ℕ) : ℝ) / (N : ℝ) + ((N - M : ℕ) : ℝ) / (N : ℝ) := add_le_add h1 h2
      _ = 2 * (((N - M : ℕ) : ℝ) / (N : ℝ)) := by ring
  have h2div : 2 / (lacunarySeq (ηq : ℝ) j : ℝ) ≤ (ηq : ℝ) := by
    have hgeK : K ≤ lacunarySeq (ηq : ℝ) j := hJ₂ j (le_trans (le_max_right _ _) hj)
    have hgt : 2 / (ηq : ℝ) < (lacunarySeq (ηq : ℝ) j : ℝ) :=
      lt_of_lt_of_le hK (by exact_mod_cast hgeK)
    have hpos : (0 : ℝ) < (lacunarySeq (ηq : ℝ) j : ℝ) := by exact_mod_cast hNj1
    rw [div_le_iff₀ hpos]
    have := (div_lt_iff₀ hη_pos).mp hgt
    linarith
  have hgap : 2 * (((N - lacunarySeq (ηq : ℝ) j : ℕ) : ℝ) / (N : ℝ)) < ε / 2 := by
    have := lacunarySeq_gap_le hη_pos hη1 hlo hhi
    linarith
  have hmain : ‖multAvg w (a x) (lacunarySeq (ηq : ℝ) j)‖ < ε / 2 := by
    have := hJ₁ j (le_trans (le_max_left _ _) hj)
    simpa [dist_zero_right] using this
  rw [dist_zero_right]
  calc
    ‖multAvg w (a x) N‖
      = ‖multAvg w (a x) (lacunarySeq (ηq : ℝ) j) +
          (multAvg w (a x) N - multAvg w (a x) (lacunarySeq (ηq : ℝ) j))‖ := by ring_nf
    _ ≤ ‖multAvg w (a x) (lacunarySeq (ηq : ℝ) j)‖ +
          ‖multAvg w (a x) N - multAvg w (a x) (lacunarySeq (ηq : ℝ) j)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hmain (lt_of_le_of_lt hdiff_le hgap)
    _ = ε := by ring

/-! ### Axiom-free maximal ergodic + Borel–Cantelli transfer -/

/-- Relating `∑_{n=1}^N h(T^n x)` to Mathlib's `birkhoffSum T (h ∘ T) N x`. -/
lemma sum_Icc_zpowMap_eq_birkhoffSum {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (h : X → ℝ) (N : ℕ) (x : X) :
    ∑ n ∈ Finset.Icc (1 : ℕ) N, h (zpowMap T (n : ℤ) x) =
      birkhoffSum T (fun y => h (T y)) N x := by
  unfold birkhoffSum
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_range]
    omega
  · intro n₁ h₁ n₂ h₂ heq
    simp only [Finset.mem_Icc] at h₁ h₂
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨k + 1, ?_, by omega⟩
    simp only [Finset.mem_Icc]
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    unfold zpowMap
    have hpow : ∀ k : ℕ, (T.toEquiv ^ (k : ℤ)) x = (T^[k]) x := by
      intro k
      rw [zpow_natCast]
      change (T.toEquiv ^ k) x = (T^[k]) x
      induction k with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', Function.iterate_succ_apply']
        exact congrArg T ihm
    rw [hpow n]
    have hsucc : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    rw [Function.iterate_succ_apply']

/-- **Maximal ergodic + Borel–Cantelli transfer (uniform `ε`-form)**:
for any measure-preserving measurable automorphism `T` on a finite measure space and any sequence
of nonnegative integrable functions `h j` with `∑_j ∫ h j dμ < ∞`, for `μ`-a.e. `x` the
supremum over `N ≥ 1` of the Birkhoff averages `N⁻¹ ∑_{n=1}^N h_j(T^n x)` tends to `0`. -/
theorem ae_eventually_birkhoff_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {h : ℕ → X → ℝ} (h_nonneg : ∀ j x, 0 ≤ h j x)
    (h_int : ∀ j, Integrable (h j) μ)
    (h_sum : Summable (fun j => ∫ x, h j x ∂μ)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, ∀ j ≥ J, ∀ N : ℕ, 1 ≤ N →
        ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N, h j (zpowMap T (n : ℤ) x) ≤ ε := by
  let g : ℕ → X → ℝ := fun j y => h j (T y)
  have hg_int : ∀ j, Integrable (g j) μ := fun j =>
    (hT.integrable_comp_emb T.measurableEmbedding).mpr (h_int j)
  have hg_eq_int : ∀ j, ∫ x, g j x ∂μ = ∫ x, h j x ∂μ := fun j =>
    hT.integral_comp T.measurableEmbedding (h j)
  -- For each `m : ℕ`, apply maximal ergodic theorem + Borel–Cantelli at level `a = 1 / (m + 1)`
  have hae_level : ∀ m : ℕ,
      ∀ᵐ x ∂μ, ∃ J : ℕ, ∀ j ≥ J, ∀ N : ℕ, 1 ≤ N →
        ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N, h j (zpowMap T (n : ℤ) x) ≤
          1 / ((m : ℝ) + 1) := by
    intro m
    let a : ℝ := 1 / ((m : ℝ) + 1)
    have ha_pos : 0 < a := by positivity
    let E : ℕ → Set X := fun j => {x | (a : EReal) < birkhoffAverageSup T (g j) x}
    have hE_meas_bound : ∀ j : ℕ,
        μ (E j) ≤ ENNReal.ofReal (a⁻¹ * ∫ x, h j x ∂μ) := by
      intro j
      have hmax := mul_measureReal_lt_birkhoffAverageSup_le_integral μ hT (hg_int j) a ha_pos.le
      have hset_le : ∫ x in E j, g j x ∂μ ≤ ∫ x, g j x ∂μ :=
        setIntegral_le_integral (hg_int j) (ae_of_all _ fun x => h_nonneg j (T x))
      have hreal_le : μ.real (E j) ≤ a⁻¹ * ∫ x, h j x ∂μ := by
        have h1 : a * μ.real (E j) ≤ ∫ x, h j x ∂μ := by
          rw [← hg_eq_int j]
          exact le_trans hmax hset_le
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul] at h2
      rw [← ofReal_measureReal (s := E j)]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have htsum_ne_top : (∑' j : ℕ, μ (E j)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE_meas_bound)
      have hsum_scaled : Summable (fun j : ℕ => a⁻¹ * ∫ x, h j x ∂μ) := h_sum.mul_left a⁻¹
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (inv_nonneg.mpr ha_pos.le) (integral_nonneg (h_nonneg j)))
        hsum_scaled]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum_ne_top] with x hx
    rw [Filter.eventually_atTop] at hx
    obtain ⟨J, hJ⟩ := hx
    refine ⟨J, fun j hj N hN => ?_⟩
    have hnot : ¬ ((a : EReal) < birkhoffAverageSup T (g j) x) := hJ j hj
    have hle_sup : birkhoffAverageSup T (g j) x ≤ (a : EReal) := not_lt.mp hnot
    have havg_le : (↑(birkhoffAverage ℝ T (g j) N x) : EReal) ≤ (a : EReal) :=
      le_trans (le_iSup (fun n : ℕ => (↑(birkhoffAverage ℝ T (g j) n x) : EReal)) N) hle_sup
    have havg_real : birkhoffAverage ℝ T (g j) N x ≤ a := EReal.coe_le_coe_iff.mp havg_le
    have hEq :
        ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N, h j (zpowMap T (n : ℤ) x) =
          birkhoffAverage ℝ T (g j) N x := by
      rw [sum_Icc_zpowMap_eq_birkhoffSum, birkhoffAverage]
      simp [g, one_div]
    rw [hEq]
    exact havg_real
  filter_upwards [ae_all_iff.mpr hae_level] with x hx
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨J, hJ⟩ := hx m
  exact ⟨J, fun j hj N hN => le_trans (hJ j hj N hN) hm.le⟩

/-- **Maximal ergodic + Borel–Cantelli transfer (`Tendsto` of `⨆ N` form)**:
for any measure-preserving measurable automorphism `T` on a finite measure space and any sequence
of nonnegative integrable functions `h j` with `∑_j ∫ h j dμ < ∞`, for `μ`-a.e. `x` we have
`⨆ N, (if N = 0 then 0 else N⁻¹ ∑_{n=1}^N h_j(T^n x)) → 0` as `j → ∞`. -/
theorem ae_tendsto_sup_birkhoff_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {h : ℕ → X → ℝ} (h_nonneg : ∀ j x, 0 ≤ h j x)
    (h_int : ∀ j, Integrable (h j) μ)
    (h_sum : Summable (fun j => ∫ x, h j x ∂μ)) :
    ∀ᵐ x ∂μ,
      Tendsto (fun j : ℕ =>
        ⨆ N : ℕ, if N = 0 then (0 : ℝ)
          else ((1 : ℝ) / (N : ℝ)) *
            ∑ n ∈ Finset.Icc (1 : ℕ) N, h j (zpowMap T (n : ℤ) x))
        atTop (nhds 0) := by
  filter_upwards [ae_eventually_birkhoff_le hT h_nonneg h_int h_sum] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := hx (ε / 2) (by linarith)
  refine ⟨J, fun j hj => ?_⟩
  let u : ℕ → ℝ := fun N =>
    if N = 0 then (0 : ℝ)
    else ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N, h j (zpowMap T (n : ℤ) x)
  have hu_le : ∀ N : ℕ, u N ≤ ε / 2 := by
    intro N
    dsimp only [u]
    split_ifs with hN0
    · linarith
    · exact hJ j hj N (by omega)
  have hu_bdd : BddAbove (Set.range u) := ⟨ε / 2, by rintro _ ⟨N, rfl⟩; exact hu_le N⟩
  have hsup_nonneg : 0 ≤ ⨆ N : ℕ, u N := by
    have h0 : u 0 = 0 := by simp [u]
    rw [← h0]
    exact le_ciSup hu_bdd 0
  have hsup_le : (⨆ N : ℕ, u N) ≤ ε / 2 := ciSup_le hu_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith

end BoxGowers
