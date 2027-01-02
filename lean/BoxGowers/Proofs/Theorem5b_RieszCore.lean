/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Proofs.RieszMeasure
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# BoxGowers.Proofs.Theorem5b_RieszCore — Szegő Limit, Kronecker Bound, Zero Entropy & Full Tail

Builds on `BoxGowers.Proofs.RieszMeasure`:
1. Szegő / Schur-complement Toeplitz determinant limit for any symmetric probability measure
   `ν ⟂ₘ volume` on `AddCircle (1 : ℝ)` (in particular `rieszMeasure α hα` for `0 < α < 1/2`):
   `Tendsto (fun L => (1 / (L : ℝ)) * Real.log (Matrix.det (1 + ε⁻¹ • toeplitzCov ν L))) atTop (nhds 0)`.
2. Kronecker product eigenvalue inequality giving:
   `Tendsto (fun L => (1 / (L : ℝ) ^ r) * Real.log (Matrix.det (1 + ε⁻¹ • kroneckerPow (toeplitzCov ν L) r))) atTop (nhds 0)`.
3. Existence of `StationaryGaussianAction` for `σ_dec = ν^{⊗ r}`, Gaussian mutual information
   data-processing bound, zero `ℤ^r`-entropy for all finite measurable partitions, and for `r = 1`,
   zero directional entropy `h(T^v, P) = 0` (`v ≠ 0`) and full half-space tail modulo null sets.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix
open MeasureTheory Filter Topology

namespace BoxGowers

/-! ### 1. Toeplitz covariance matrix, quadratic form, and Schur complement -/

private lemma integrable_finset_sum_core {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd : Integrable (fun x => f a x + ∑ i ∈ s, f i x) μ := hfa.add hfs
    simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_core {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_core s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- `L × L` real Toeplitz covariance matrix `Σ_L(j, k) = Re ∫ e((j - k) θ) dν(θ)`. -/
noncomputable def toeplitzCov (ν : Measure (AddCircle (1 : ℝ))) (L : ℕ) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun j k => (∫ θ : AddCircle (1 : ℝ), AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ ∂ν).re

/-- Weighted `L^2`-energy `Q(ν, ε, f) = ∫ ‖f‖^2 dν + ε ∫ ‖f‖^2 dm_𝕋`. -/
noncomputable def weightedL2Energy (ν : Measure (AddCircle (1 : ℝ))) (ε : ℝ)
    (f : AddCircle (1 : ℝ) → ℂ) : ℝ :=
  (∫ θ, ‖f θ‖ ^ 2 ∂ν) + ε * ∫ θ, ‖f θ‖ ^ 2 ∂volume

private lemma addCircle_volume_eq_haar_core :
    (volume : Measure (AddCircle (1 : ℝ))) = @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

private instance addCircle_one_isProb_core :
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [addCircle_volume_eq_haar_core]
  infer_instance

private lemma integral_fourier_neg_of_symm {ν : Measure (AddCircle (1 : ℝ))}
    (hν_symm : ν.map Neg.neg = ν) (n : ℤ) :
    ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier (-n) θ ∂ν =
      ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂ν := by
  have h1 : ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n (-θ) ∂ν =
      ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂(ν.map Neg.neg) :=
    (integral_map continuous_neg.aemeasurable
      (AddCircle.fourier n).continuous.aestronglyMeasurable).symm
  rw [hν_symm] at h1
  have hfun : (fun θ : AddCircle (1 : ℝ) => AddCircle.fourier (-n) θ) =
      fun θ => AddCircle.fourier n (-θ) := by
    ext θ; simp [AddCircle.fourier_apply]
  rw [hfun, h1]

private lemma integral_fourier_im_eq_zero_of_symm {ν : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure ν] (hν_symm : ν.map Neg.neg = ν) (n : ℤ) :
    (∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂ν).im = 0 := by
  have hint : Integrable (fun θ : AddCircle (1 : ℝ) => AddCircle.fourier n θ) ν :=
    (AddCircle.fourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconj : starRingEnd ℂ (∫ θ, AddCircle.fourier n θ ∂ν) =
      ∫ θ, starRingEnd ℂ (AddCircle.fourier n θ) ∂ν :=
    (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint).symm
  have hneg : ∫ θ, starRingEnd ℂ (AddCircle.fourier n θ) ∂ν =
      ∫ θ, AddCircle.fourier (-n) θ ∂ν := by
    congr 1; ext θ; exact (AddCircle.fourier_neg).symm
  rw [hneg, integral_fourier_neg_of_symm hν_symm] at hconj
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

private lemma toeplitzCov_ofReal_eq {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν_symm : ν.map Neg.neg = ν) (L : ℕ) (j k : Fin L) :
    ((toeplitzCov ν L j k : ℝ) : ℂ) =
      ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ ∂ν := by
  unfold toeplitzCov
  simp only [Matrix.of_apply]
  apply Complex.ext
  · simp
  · exact (integral_fourier_im_eq_zero_of_symm hν_symm ((j : ℤ) - (k : ℤ))).symm

private lemma toeplitzCov_isHermitian {ν : Measure (AddCircle (1 : ℝ))}
    (hν_symm : ν.map Neg.neg = ν) (L : ℕ) :
    (toeplitzCov ν L).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, toeplitzCov, Matrix.of_apply]
  have hsub : ((k : ℤ) - (j : ℤ)) = -((j : ℤ) - (k : ℤ)) := by ring
  rw [hsub, integral_fourier_neg_of_symm hν_symm]

private lemma trig_norm_sq_integral {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    {L : ℕ} (v : Fin L → ℂ) :
    ((∫ θ : AddCircle (1 : ℝ), ‖∑ j : Fin L, v j * AddCircle.fourier (j : ℤ) θ‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ j : Fin L, ∑ k : Fin L,
        starRingEnd ℂ (v j) * v k * ∫ θ, AddCircle.fourier ((k : ℤ) - (j : ℤ)) θ ∂μ := by
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      ((‖∑ j : Fin L, v j * AddCircle.fourier (j : ℤ) θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin L, ∑ k : Fin L,
          starRingEnd ℂ (v j) * v k * AddCircle.fourier ((k : ℤ) - (j : ℤ)) θ := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← AddCircle.fourier_neg]
    have hmul : AddCircle.fourier (-(j : ℤ)) θ * AddCircle.fourier (k : ℤ) θ =
        AddCircle.fourier ((k : ℤ) - (j : ℤ)) θ := by
      rw [← AddCircle.fourier_add, show -(j : ℤ) + (k : ℤ) = (k : ℤ) - (j : ℤ) by ring]
    calc
      starRingEnd ℂ (v j) * AddCircle.fourier (-(j : ℤ)) θ * (v k * AddCircle.fourier (k : ℤ) θ)
          = starRingEnd ℂ (v j) * v k *
              (AddCircle.fourier (-(j : ℤ)) θ * AddCircle.fourier (k : ℤ) θ) := by ring
      _ = starRingEnd ℂ (v j) * v k * AddCircle.fourier ((k : ℤ) - (j : ℤ)) θ := by rw [hmul]
  have hint_lhs : Integrable
      (fun θ : AddCircle (1 : ℝ) => ‖∑ j : Fin L, v j * AddCircle.fourier (j : ℤ) θ‖ ^ 2) μ := by
    have hcont : Continuous (fun θ : AddCircle (1 : ℝ) =>
        ‖∑ j : Fin L, v j * AddCircle.fourier (j : ℤ) θ‖ ^ 2) := by
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hofReal : ((∫ θ : AddCircle (1 : ℝ),
      ‖∑ j : Fin L, v j * AddCircle.fourier (j : ℤ) θ‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∫ θ : AddCircle (1 : ℝ),
        ((‖∑ j : Fin L, v j * AddCircle.fourier (j : ℤ) θ‖ ^ 2 : ℝ) : ℂ) ∂μ :=
    (Complex.ofRealCLM.integral_comp_comm hint_lhs).symm
  rw [hofReal]
  simp_rw [hpt]
  rw [integral_finset_sum_core]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum_core]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
    · intro k _
      exact (Continuous.mul continuous_const (AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro j _
    exact (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _))

private lemma quadForm_eq_weightedL2Energy {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν_symm : ν.map Neg.neg = ν) (ε : ℝ) (L : ℕ) (v : Fin L → ℂ) :
    star v ⬝ᵥ (((toeplitzCov ν L + ε • (1 : Matrix (Fin L) (Fin L) ℝ)).map Complex.ofReal) *ᵥ v) =
      (weightedL2Energy ν ε (fun θ => ∑ j : Fin L, v j * AddCircle.fourier (j : ℤ) θ) : ℂ) := by
  unfold weightedL2Energy
  push_cast
  rw [trig_norm_sq_integral (μ := ν) v, trig_norm_sq_integral (μ := volume) v]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Pi.star_apply, Complex.star_def, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_add, toeplitzCov_ofReal_eq hν_symm,
      show (j : ℤ) - (k : ℤ) = -((k : ℤ) - (j : ℤ)) by ring,
      integral_fourier_neg_of_symm hν_symm, integral_fourier_volume]
  by_cases hjk : j = k
  · subst hjk
    simp only [sub_self, ↓reduceIte, mul_one]
    ring
  · have hne : (k : ℤ) - (j : ℤ) ≠ 0 := by
      intro h0
      have : (k : ℤ) = (j : ℤ) := sub_eq_zero.mp h0
      exact hjk (Fin.ext (by omega)).symm
    simp only [hjk, hne, ↓reduceIte, mul_zero, Complex.ofReal_zero, add_zero]
    ring

/-- For a symmetric finite measure `ν`, `toeplitzCov ν L` is positive semidefinite. -/
theorem toeplitzCov_posSemidef {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν_symm : ν.map Neg.neg = ν) (L : ℕ) :
    (toeplitzCov ν L).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨toeplitzCov_isHermitian hν_symm L, fun x => ?_⟩
  have hq := quadForm_eq_weightedL2Energy hν_symm 0 L (fun j => (x j : ℂ))
  simp only [zero_smul, add_zero, weightedL2Energy, zero_mul, add_zero] at hq
  have hcast : ((star x ⬝ᵥ (toeplitzCov ν L *ᵥ x) : ℝ) : ℂ) =
      star (fun j => (x j : ℂ)) ⬝ᵥ
        ((toeplitzCov ν L).map Complex.ofReal *ᵥ (fun j => (x j : ℂ))) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← hcast] at hq
  have hre := Complex.ofReal_injective hq
  rw [hre]
  exact integral_nonneg fun _ => sq_nonneg _

/-- For `ε > 0`, `toeplitzCov ν L + ε • 1` is positive definite. -/
theorem toeplitzCov_add_smul_posDef {ν : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν_symm : ν.map Neg.neg = ν) {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    (toeplitzCov ν L + ε • (1 : Matrix (Fin L) (Fin L) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hH : (toeplitzCov ν L + ε • (1 : Matrix (Fin L) (Fin L) ℝ)).IsHermitian := by
    have h1 : (ε • (1 : Matrix (Fin L) (Fin L) ℝ)).IsHermitian := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
    exact (toeplitzCov_isHermitian hν_symm L).add h1
  refine ⟨hH, fun x hx => ?_⟩
  have h1 : 0 ≤ star x ⬝ᵥ (toeplitzCov ν L *ᵥ x) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (toeplitzCov_posSemidef hν_symm L)).2 x
  have h2 : 0 < star x ⬝ᵥ ((ε • (1 : Matrix (Fin L) (Fin L) ℝ)) *ᵥ x) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [star_trivial, dotProduct]
    have hsum_pos : 0 < ∑ i : Fin L, x i * x i := by
      have hne : ∃ i : Fin L, x i ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      rcases hne with ⟨i₀, hi₀⟩
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩
    exact mul_pos hε hsum_pos
  have hadd : star x ⬝ᵥ ((toeplitzCov ν L + ε • (1 : Matrix (Fin L) (Fin L) ℝ)) *ᵥ x) =
      star x ⬝ᵥ (toeplitzCov ν L *ᵥ x) +
      star x ⬝ᵥ ((ε • (1 : Matrix (Fin L) (Fin L) ℝ)) *ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  linarith

/-- Determinant ratio `s_k(ε) = det(Σ_{k+1} + ε I) / det(Σ_k + ε I)`. -/
noncomputable def toeplitzDetRatio (ν : Measure (AddCircle (1 : ℝ))) (ε : ℝ) (k : ℕ) : ℝ :=
  (toeplitzCov ν (k + 1) + ε • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)).det /
    (toeplitzCov ν k + ε • (1 : Matrix (Fin k) (Fin k) ℝ)).det

private lemma toeplitzDetRatio_eq_schur {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hν_symm : ν.map Neg.neg = ν) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    let Ak := toeplitzCov ν k + ε • (1 : Matrix (Fin k) (Fin k) ℝ)
    let b : Fin k → ℝ := fun j => toeplitzCov ν (k + 1) (Fin.castSucc j) (Fin.last k)
    toeplitzDetRatio ν ε k = (1 + ε) - b ⬝ᵥ (Ak⁻¹ *ᵥ b) := by
  intro Ak b
  have hAk_pd : Ak.PosDef := toeplitzCov_add_smul_posDef hν_symm hε k
  have hAk_det_pos : 0 < Ak.det := hAk_pd.det_pos
  have hAk_unit : IsUnit Ak.det := hAk_det_pos.ne'.isUnit
  let : Invertible Ak := Matrix.invertibleOfIsUnitDet Ak hAk_unit
  let e : Fin k ⊕ Unit ≃ Fin (k + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last k)
      invFun := fun i =>
        if h : i.1 < k then Sum.inl ⟨i.1, h⟩ else Sum.inr ()
      left_inv := fun s => by
        cases s with
        | inl j => simp [j.2]
        | inr u => cases u; simp
      right_inv := fun i => by
        by_cases h : i.1 < k
        · simp [h]
        · have hi : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hi; simp }
  let A1 := toeplitzCov ν (k + 1) + ε • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
  let B : Matrix (Fin k) Unit ℝ := Matrix.of fun j _ => b j
  let C : Matrix Unit (Fin k) ℝ := Matrix.of fun _ j => b j
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1 + ε
  have hblock : A1.submatrix e e = Matrix.fromBlocks Ak B C D := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, e, Equiv.coe_fn_mk,
          Sum.elim_inl, A1, Ak, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, toeplitzCov, Matrix.of_apply, Fin.val_castSucc]
        have hiff : Fin.castSucc i = Fin.castSucc j ↔ i = j := Fin.castSucc_inj
        simp [hiff]
      | inr u =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, e, Equiv.coe_fn_mk,
          Sum.elim_inl, Sum.elim_inr, A1, B, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Matrix.of_apply, b]
        have hne : Fin.castSucc i ≠ Fin.last k := Fin.castSucc_ne_last i
        simp [hne]
    | inr u =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, e, Equiv.coe_fn_mk,
          Sum.elim_inl, Sum.elim_inr, A1, C, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Matrix.of_apply, b]
        have hne : Fin.last k ≠ Fin.castSucc j := (Fin.castSucc_ne_last j).symm
        simp only [hne, ↓reduceIte, mul_zero, add_zero]
        have hsym := toeplitzCov_isHermitian hν_symm (k + 1)
        have h := congrFun (congrFun hsym (Fin.last k)) (Fin.castSucc j)
        simpa [Matrix.conjTranspose_apply] using h.symm
      | inr v =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, Equiv.coe_fn_mk,
          Sum.elim_inr, A1, D, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Matrix.of_apply, toeplitzCov, sub_self, AddCircle.fourier_zero,
          integral_const, probReal_univ, one_smul, Complex.one_re, ↓reduceIte, mul_one]
  have hdet_eq : A1.det = Ak.det * (D - C * ⅟Ak * B).det := by
    rw [← Matrix.det_submatrix_equiv_self e A1, hblock, Matrix.det_fromBlocks₁₁]
  have hinv : ⅟Ak = Ak⁻¹ := (Matrix.inv_eq_right_inv (mul_invOf_self Ak)).symm
  have hdet_unit : (D - C * ⅟Ak * B).det = (1 + ε) - b ⬝ᵥ (Ak⁻¹ *ᵥ b) := by
    rw [Matrix.det_unique]
    simp only [Matrix.sub_apply, D, Matrix.of_apply, hinv, Matrix.mul_apply, C, B,
      dotProduct, Matrix.mulVec]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  unfold toeplitzDetRatio
  change A1.det / Ak.det = _
  rw [hdet_eq, hdet_unit, mul_div_cancel_left₀ _ hAk_det_pos.ne']

/-- Variational identity for `toeplitzDetRatio`: for every `c : Fin k → ℂ`,
`weightedL2Energy ν ε (1 - ∑_{j=0}^{k-1} c_j e((j - k) θ)) ≥ toeplitzDetRatio ν ε k`,
with equality at `c₀ = Ak⁻¹ *ᵥ b`. -/
private lemma toeplitzDetRatio_le_weightedL2Energy {ν : Measure (AddCircle (1 : ℝ))}
    [IsProbabilityMeasure ν] (hν_symm : ν.map Neg.neg = ν) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (c : Fin k → ℂ) :
    toeplitzDetRatio ν ε k ≤
      weightedL2Energy ν ε (fun θ =>
        1 - ∑ j : Fin k, c j * AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ) := by
  let Ak := toeplitzCov ν k + ε • (1 : Matrix (Fin k) (Fin k) ℝ)
  let b : Fin k → ℝ := fun j => toeplitzCov ν (k + 1) (Fin.castSucc j) (Fin.last k)
  let c₀ : Fin k → ℝ := Ak⁻¹ *ᵥ b
  let w : Fin (k + 1) → ℂ := Fin.snoc (-c) 1
  -- Step 1: Identify `weightedL2Energy` with the quadratic form at `w`.
  have hnorm_eq : ∀ θ : AddCircle (1 : ℝ),
      ‖∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ‖ =
        ‖1 - ∑ j : Fin k, c j * AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ‖ := by
    intro θ
    have hmul : AddCircle.fourier (-(k : ℤ)) θ *
        (∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ) =
        1 - ∑ j : Fin k, c j * AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ := by
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply, one_mul, Fin.val_last,
        Fin.val_castSucc, neg_mul]
      rw [← AddCircle.fourier_add, neg_add_cancel, AddCircle.fourier_zero,
          Finset.sum_neg_distrib, mul_neg, ← sub_eq_neg_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, mul_comm (AddCircle.fourier (-(k : ℤ)) θ), mul_assoc,
          ← AddCircle.fourier_add, show (-(k : ℤ)) + (j : ℤ) = (j : ℤ) - (k : ℤ) by ring]
    have hunit : ‖AddCircle.fourier (-(k : ℤ)) θ‖ = 1 := by
      rw [AddCircle.fourier_apply]; exact Circle.norm_coe _
    calc
      ‖∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ‖
          = ‖AddCircle.fourier (-(k : ℤ)) θ‖ *
              ‖∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ‖ := by rw [hunit, one_mul]
      _ = ‖AddCircle.fourier (-(k : ℤ)) θ *
              (∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ)‖ := (norm_mul _ _).symm
      _ = ‖1 - ∑ j : Fin k, c j * AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ‖ := by rw [hmul]
  have hQ_eq : (weightedL2Energy ν ε (fun θ =>
      1 - ∑ j : Fin k, c j * AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ) : ℂ) =
      star w ⬝ᵥ (((toeplitzCov ν (k + 1) +
        ε • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)).map Complex.ofReal) *ᵥ w) := by
    rw [quadForm_eq_weightedL2Energy hν_symm ε (k + 1) w]
    unfold weightedL2Energy
    simp_rw [hnorm_eq]
  -- Step 2: Complete the square on `star w ⬝ᵥ (A_{k+1} *ᵥ w)`.
  have hAk_pd : Ak.PosDef := toeplitzCov_add_smul_posDef hν_symm hε k
  have hAk_det_ne : Ak.det ≠ 0 := hAk_pd.det_pos.ne'
  have hAk_mul_c₀ : Ak *ᵥ c₀ = b := by
    change Ak *ᵥ (Ak⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ak hAk_det_ne.isUnit, Matrix.one_mulVec]
  have hAk_sym : Akᵀ = Ak := by
    have hH := hAk_pd.1.eq
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  let d : Fin k → ℂ := fun j => c j - (c₀ j : ℂ)
  have hquad_split :
      star w ⬝ᵥ (((toeplitzCov ν (k + 1) +
        ε • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)).map Complex.ofReal) *ᵥ w) =
      (((1 + ε) - b ⬝ᵥ c₀ : ℝ) : ℂ) +
        star d ⬝ᵥ (Ak.map Complex.ofReal *ᵥ d) := by
    let A1 := toeplitzCov ν (k + 1) + ε • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    have hA1_last_last : A1 (Fin.last k) (Fin.last k) = 1 + ε := by
      simp [A1, toeplitzCov]
    have hA1_cast_last : ∀ j : Fin k, A1 (Fin.castSucc j) (Fin.last k) = b j := by
      intro j
      simp [A1, b, Fin.castSucc_ne_last]
    have hA1_last_cast : ∀ j : Fin k, A1 (Fin.last k) (Fin.castSucc j) = b j := by
      intro j
      have hne : Fin.last k ≠ Fin.castSucc j := (Fin.castSucc_ne_last j).symm
      simp only [A1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        hne, ↓reduceIte, mul_zero, add_zero, b]
      have hsym := toeplitzCov_isHermitian hν_symm (k + 1)
      have h := congrFun (congrFun hsym (Fin.last k)) (Fin.castSucc j)
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hA1_cast_cast : ∀ i j : Fin k, A1 (Fin.castSucc i) (Fin.castSucc j) = Ak i j := by
      intro i j
      have hiff : Fin.castSucc i = Fin.castSucc j ↔ i = j := Fin.castSucc_inj
      simp only [A1, Ak, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        toeplitzCov, Matrix.of_apply, Fin.val_castSucc, hiff]
    -- Expand LHS via `Fin.sum_univ_castSucc`.
    have hLHS : star w ⬝ᵥ (A1.map Complex.ofReal *ᵥ w) =
        ((1 + ε : ℝ) : ℂ) -
        (∑ j : Fin k, starRingEnd ℂ (c j) * (b j : ℂ)) -
        (∑ j : Fin k, (b j : ℂ) * c j) +
        (∑ i : Fin k, ∑ j : Fin k, starRingEnd ℂ (c i) * (Ak i j : ℂ) * c j) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, w, Fin.snoc_castSucc,
        Fin.snoc_last, Pi.star_apply, Pi.neg_apply, Complex.star_def, map_neg, map_one,
        Matrix.map_apply, hA1_last_last, hA1_cast_last, hA1_last_cast, hA1_cast_cast,
        mul_one, one_mul]
      have h1 : ∑ i : Fin k, -(starRingEnd ℂ (c i)) *
          ((∑ j : Fin k, (Ak i j : ℂ) * -c j) + (b i : ℂ)) =
          (∑ i : Fin k, ∑ j : Fin k, starRingEnd ℂ (c i) * (Ak i j : ℂ) * c j) -
          (∑ i : Fin k, starRingEnd ℂ (c i) * (b i : ℂ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_add, Finset.mul_sum, sub_eq_add_neg]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by ring
        · ring
      have h2 : ∑ j : Fin k, (b j : ℂ) * -c j = -(∑ j : Fin k, (b j : ℂ) * c j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2]
      ring
    -- Expand `star d ⬝ᵥ (Ak.map ofReal *ᵥ d)`.
    have hbc_eq : ∑ i : Fin k, ∑ j : Fin k, (c₀ i : ℂ) * (Ak i j : ℂ) * c j =
        ∑ j : Fin k, (b j : ℂ) * c j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrow : ∑ i : Fin k, (c₀ i : ℂ) * (Ak i j : ℂ) = (b j : ℂ) := by
        have h1 : ∑ i : Fin k, Ak j i * c₀ i = b j := congrFun hAk_mul_c₀ j
        have h2 : ∑ i : Fin k, c₀ i * Ak i j = b j := by
          rw [← h1]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hij : Ak i j = Ak j i := by
            have := congrFun (congrFun hAk_sym j) i
            simpa [Matrix.transpose_apply] using this
          rw [hij, mul_comm]
        exact_mod_cast h2
      rw [← Finset.sum_mul, hrow]
    have hcb_eq : ∑ i : Fin k, ∑ j : Fin k, starRingEnd ℂ (c i) * (Ak i j : ℂ) * (c₀ j : ℂ) =
        ∑ i : Fin k, starRingEnd ℂ (c i) * (b i : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrow : ∑ j : Fin k, (Ak i j : ℂ) * (c₀ j : ℂ) = (b i : ℂ) := by
        have h1 : ∑ j : Fin k, Ak i j * c₀ j = b i := congrFun hAk_mul_c₀ i
        exact_mod_cast h1
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hrow]
    have hbb_eq : ∑ i : Fin k, ∑ j : Fin k, (c₀ i : ℂ) * (Ak i j : ℂ) * (c₀ j : ℂ) =
        ((b ⬝ᵥ c₀ : ℝ) : ℂ) := by
      have h1 : ∑ i : Fin k, ∑ j : Fin k, c₀ i * Ak i j * c₀ j = b ⬝ᵥ c₀ := by
        calc
          ∑ i : Fin k, ∑ j : Fin k, c₀ i * Ak i j * c₀ j
              = ∑ i : Fin k, c₀ i * (∑ j : Fin k, Ak i j * c₀ j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i : Fin k, c₀ i * b i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [show ∑ j : Fin k, Ak i j * c₀ j = b i from congrFun hAk_mul_c₀ i]
          _ = b ⬝ᵥ c₀ := by
                unfold dotProduct
                refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      exact_mod_cast h1
    have hRHS : star d ⬝ᵥ (Ak.map Complex.ofReal *ᵥ d) =
        (∑ i : Fin k, ∑ j : Fin k, starRingEnd ℂ (c i) * (Ak i j : ℂ) * c j) -
        (∑ i : Fin k, starRingEnd ℂ (c i) * (b i : ℂ)) -
        (∑ j : Fin k, (b j : ℂ) * c j) +
        ((b ⬝ᵥ c₀ : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply, d,
        map_sub, Complex.conj_ofReal]
      have hexp : ∀ i : Fin k, (starRingEnd ℂ (c i) - (c₀ i : ℂ)) *
          ∑ j : Fin k, (Ak i j : ℂ) * (c j - (c₀ j : ℂ)) =
          (∑ j : Fin k, starRingEnd ℂ (c i) * (Ak i j : ℂ) * c j) -
          (∑ j : Fin k, starRingEnd ℂ (c i) * (Ak i j : ℂ) * (c₀ j : ℂ)) -
          (∑ j : Fin k, (c₀ i : ℂ) * (Ak i j : ℂ) * c j) +
          (∑ j : Fin k, (c₀ i : ℂ) * (Ak i j : ℂ) * (c₀ j : ℂ)) := by
        intro i
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          hcb_eq, hbc_eq, hbb_eq]
      rfl
    rw [hLHS, hRHS]
    push_cast
    ring
  rw [toeplitzDetRatio_eq_schur hν_symm hε k]
  have hd_nonneg : 0 ≤ (star d ⬝ᵥ (Ak.map Complex.ofReal *ᵥ d)).re := by
    rw [quadForm_eq_weightedL2Energy hν_symm ε k d, Complex.ofReal_re]
    unfold weightedL2Energy
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg hε.le (integral_nonneg fun _ => sq_nonneg _))
  have hre := congrArg Complex.re (hQ_eq.trans hquad_split)
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  change (1 + ε) - b ⬝ᵥ c₀ ≤ _
  linarith

private lemma toeplitzDetRatio_ge_eps {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hν_symm : ν.map Neg.neg = ν) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ε ≤ toeplitzDetRatio ν ε k := by
  let Ak := toeplitzCov ν k + ε • (1 : Matrix (Fin k) (Fin k) ℝ)
  let b : Fin k → ℝ := fun j => toeplitzCov ν (k + 1) (Fin.castSucc j) (Fin.last k)
  let c₀ : Fin k → ℝ := Ak⁻¹ *ᵥ b
  let w : Fin (k + 1) → ℂ := Fin.snoc (fun j => -(c₀ j : ℂ)) 1
  have hAk_pd : Ak.PosDef := toeplitzCov_add_smul_posDef hν_symm hε k
  have hAk_det_ne : Ak.det ≠ 0 := hAk_pd.det_pos.ne'
  have hAk_mul_c₀ : Ak *ᵥ c₀ = b := by
    change Ak *ᵥ (Ak⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ak hAk_det_ne.isUnit, Matrix.one_mulVec]
  have hAk_sym : Akᵀ = Ak := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hAk_pd.1.eq
  -- Evaluate quadratic form at `w = (-c₀, 1)`: equals `1 + ε - b ⬝ᵥ c₀ = toeplitzDetRatio ν ε k`.
  have hquad_c₀ : ((toeplitzDetRatio ν ε k : ℝ) : ℂ) =
      star w ⬝ᵥ (((toeplitzCov ν (k + 1) +
        ε • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)).map Complex.ofReal) *ᵥ w) := by
    rw [toeplitzDetRatio_eq_schur hν_symm hε k]
    let A1 := toeplitzCov ν (k + 1) + ε • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    have hA1_last_last : A1 (Fin.last k) (Fin.last k) = 1 + ε := by
      simp [A1, toeplitzCov]
    have hA1_cast_last : ∀ j : Fin k, A1 (Fin.castSucc j) (Fin.last k) = b j := fun j => by
      simp [A1, b, Fin.castSucc_ne_last]
    have hA1_last_cast : ∀ j : Fin k, A1 (Fin.last k) (Fin.castSucc j) = b j := by
      intro j
      have hne : Fin.last k ≠ Fin.castSucc j := (Fin.castSucc_ne_last j).symm
      simp only [A1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        hne, ↓reduceIte, mul_zero, add_zero, b]
      have hsym := toeplitzCov_isHermitian hν_symm (k + 1)
      have h := congrFun (congrFun hsym (Fin.last k)) (Fin.castSucc j)
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hA1_cast_cast : ∀ i j : Fin k, A1 (Fin.castSucc i) (Fin.castSucc j) = Ak i j := by
      intro i j
      have hiff : Fin.castSucc i = Fin.castSucc j ↔ i = j := Fin.castSucc_inj
      simp only [A1, Ak, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        toeplitzCov, Matrix.of_apply, Fin.val_castSucc, hiff]
    have hreal : (1 + ε) - b ⬝ᵥ c₀ =
        (1 + ε) - 2 * (b ⬝ᵥ c₀) + ∑ i : Fin k, ∑ j : Fin k, c₀ i * Ak i j * c₀ j := by
      have hsum : ∑ i : Fin k, ∑ j : Fin k, c₀ i * Ak i j * c₀ j = b ⬝ᵥ c₀ := by
        calc
          ∑ i : Fin k, ∑ j : Fin k, c₀ i * Ak i j * c₀ j
              = ∑ i : Fin k, c₀ i * (∑ j : Fin k, Ak i j * c₀ j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i : Fin k, c₀ i * b i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [show ∑ j : Fin k, Ak i j * c₀ j = b i from congrFun hAk_mul_c₀ i]
          _ = b ⬝ᵥ c₀ := by
                unfold dotProduct; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      linarith
    rw [hreal]
    change _ = star w ⬝ᵥ (A1.map Complex.ofReal *ᵥ w)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, w, Fin.snoc_castSucc,
      Fin.snoc_last, Pi.star_apply, Complex.star_def, map_neg, map_one, Complex.conj_ofReal,
      Matrix.map_apply, hA1_last_last, hA1_cast_last, hA1_last_cast, hA1_cast_cast,
      mul_one, one_mul]
    have h1 : ∑ i : Fin k, -(c₀ i : ℂ) * ((∑ j : Fin k, (Ak i j : ℂ) * -(c₀ j : ℂ)) + (b i : ℂ)) =
        (∑ i : Fin k, ∑ j : Fin k, (c₀ i : ℂ) * (Ak i j : ℂ) * (c₀ j : ℂ)) -
        (∑ i : Fin k, (c₀ i : ℂ) * (b i : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_add, Finset.mul_sum, sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by ring
      · ring
    have h2 : ∑ j : Fin k, (b j : ℂ) * -(c₀ j : ℂ) = -(∑ j : Fin k, (b j : ℂ) * (c₀ j : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
    push_cast
    have hbc : ∑ i : Fin k, (c₀ i : ℂ) * (b i : ℂ) = ∑ i : Fin k, (b i : ℂ) * (c₀ i : ℂ) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hbc]
    ring
  rw [quadForm_eq_weightedL2Energy hν_symm ε (k + 1) w] at hquad_c₀
  have hQ_eq := Complex.ofReal_injective hquad_c₀
  rw [hQ_eq]
  unfold weightedL2Energy
  have hnu_nonneg : 0 ≤ ∫ θ, ‖∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ‖ ^ 2 ∂ν :=
    integral_nonneg fun _ => sq_nonneg _
  have hvol_eq : ∫ θ : AddCircle (1 : ℝ),
      ‖∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ‖ ^ 2 ∂volume =
      ∑ j : Fin (k + 1), ‖w j‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [trig_norm_sq_integral (μ := volume) w]
    simp_rw [integral_fourier_volume]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [sub_self, ↓reduceIte, mul_one]
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    · intro l _ hlj
      have hne : (l : ℤ) - (j : ℤ) ≠ 0 := by
        intro h0
        have : (l : ℤ) = (j : ℤ) := sub_eq_zero.mp h0
        exact hlj (Fin.ext (by omega))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [hvol_eq, Fin.sum_univ_castSucc]
  have hlast : ‖w (Fin.last k)‖ ^ 2 = 1 := by simp [w]
  have hrest : 0 ≤ ∑ j : Fin k, ‖w (Fin.castSucc j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hlast]
  nlinarith

private lemma toeplitzDetRatio_antitone {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hν_symm : ν.map Neg.neg = ν) {ε : ℝ} (hε : 0 < ε) :
    Antitone (toeplitzDetRatio ν ε) := by
  refine antitone_nat_of_succ_le fun k => ?_
  let Ak := toeplitzCov ν k + ε • (1 : Matrix (Fin k) (Fin k) ℝ)
  let b : Fin k → ℝ := fun j => toeplitzCov ν (k + 1) (Fin.castSucc j) (Fin.last k)
  let c₀ : Fin k → ℝ := Ak⁻¹ *ᵥ b
  -- Embed `c₀ : Fin k → ℝ` into `c₁ : Fin (k + 1) → ℂ` shifted right by 1 (`0` at index `0`).
  let c₁ : Fin (k + 1) → ℂ := Fin.cons 0 (fun j => (c₀ j : ℂ))
  have hle := toeplitzDetRatio_le_weightedL2Energy hν_symm hε (k + 1) c₁
  have hfun : (fun θ : AddCircle (1 : ℝ) =>
      1 - ∑ j : Fin (k + 1), c₁ j * AddCircle.fourier ((j : ℤ) - ((k + 1 : ℕ) : ℤ)) θ) =
      fun θ => 1 - ∑ j : Fin k, (c₀ j : ℂ) * AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ := by
    ext θ
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [c₁, Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ((j.1 + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (j.1 : ℤ) - (k : ℤ) by push_cast; ring]
  rw [hfun] at hle
  -- Now identify the RHS with `toeplitzDetRatio ν ε k`.
  let w : Fin (k + 1) → ℂ := Fin.snoc (fun j => -(c₀ j : ℂ)) 1
  have hnorm_eq : ∀ θ : AddCircle (1 : ℝ),
      ‖∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ‖ =
        ‖1 - ∑ j : Fin k, (c₀ j : ℂ) * AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ‖ := by
    intro θ
    have hmul : AddCircle.fourier (-(k : ℤ)) θ *
        (∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ) =
        1 - ∑ j : Fin k, (c₀ j : ℂ) * AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ := by
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last, one_mul, Fin.val_last,
        Fin.val_castSucc, neg_mul]
      rw [← AddCircle.fourier_add, neg_add_cancel, AddCircle.fourier_zero,
          Finset.sum_neg_distrib, mul_neg, ← sub_eq_neg_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, mul_comm (AddCircle.fourier (-(k : ℤ)) θ), mul_assoc,
          ← AddCircle.fourier_add, show (-(k : ℤ)) + (j : ℤ) = (j : ℤ) - (k : ℤ) by ring]
    have hunit : ‖AddCircle.fourier (-(k : ℤ)) θ‖ = 1 := by
      rw [AddCircle.fourier_apply]; exact Circle.norm_coe _
    calc
      ‖∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ‖
          = ‖AddCircle.fourier (-(k : ℤ)) θ‖ *
              ‖∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ‖ := by rw [hunit, one_mul]
      _ = ‖AddCircle.fourier (-(k : ℤ)) θ *
              (∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ)‖ := (norm_mul _ _).symm
      _ = ‖1 - ∑ j : Fin k, (c₀ j : ℂ) * AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ‖ := by rw [hmul]
  have hAk_pd : Ak.PosDef := toeplitzCov_add_smul_posDef hν_symm hε k
  have hAk_mul_c₀ : Ak *ᵥ c₀ = b := by
    change Ak *ᵥ (Ak⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ak hAk_pd.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hQ_eq : weightedL2Energy ν ε (fun θ =>
      1 - ∑ j : Fin k, (c₀ j : ℂ) * AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ) =
      toeplitzDetRatio ν ε k := by
    apply Complex.ofReal_injective
    have h1 : weightedL2Energy ν ε (fun θ =>
        1 - ∑ j : Fin k, (c₀ j : ℂ) * AddCircle.fourier ((j : ℤ) - (k : ℤ)) θ) =
        weightedL2Energy ν ε (fun θ => ∑ j : Fin (k + 1), w j * AddCircle.fourier (j : ℤ) θ) := by
      unfold weightedL2Energy; simp_rw [hnorm_eq]
    rw [h1, ← quadForm_eq_weightedL2Energy hν_symm ε (k + 1) w, toeplitzDetRatio_eq_schur hν_symm hε k]
    let A1 := toeplitzCov ν (k + 1) + ε • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    have hA1_last_last : A1 (Fin.last k) (Fin.last k) = 1 + ε := by
      simp [A1, toeplitzCov]
    have hA1_cast_last : ∀ j : Fin k, A1 (Fin.castSucc j) (Fin.last k) = b j := fun j => by
      simp [A1, b, Fin.castSucc_ne_last]
    have hA1_last_cast : ∀ j : Fin k, A1 (Fin.last k) (Fin.castSucc j) = b j := by
      intro j
      have hne : Fin.last k ≠ Fin.castSucc j := (Fin.castSucc_ne_last j).symm
      simp only [A1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        hne, ↓reduceIte, mul_zero, add_zero, b]
      have hsym := toeplitzCov_isHermitian hν_symm (k + 1)
      have h := congrFun (congrFun hsym (Fin.last k)) (Fin.castSucc j)
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hA1_cast_cast : ∀ i j : Fin k, A1 (Fin.castSucc i) (Fin.castSucc j) = Ak i j := by
      intro i j
      have hiff : Fin.castSucc i = Fin.castSucc j ↔ i = j := Fin.castSucc_inj
      simp only [A1, Ak, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        toeplitzCov, Matrix.of_apply, Fin.val_castSucc, hiff]
    have hsum : ∑ i : Fin k, ∑ j : Fin k, c₀ i * Ak i j * c₀ j = b ⬝ᵥ c₀ := by
      calc
        ∑ i : Fin k, ∑ j : Fin k, c₀ i * Ak i j * c₀ j
            = ∑ i : Fin k, c₀ i * (∑ j : Fin k, Ak i j * c₀ j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin k, c₀ i * b i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [show ∑ j : Fin k, Ak i j * c₀ j = b i from congrFun hAk_mul_c₀ i]
        _ = b ⬝ᵥ c₀ := by
              unfold dotProduct; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hreal : (1 + ε) - b ⬝ᵥ c₀ =
        (1 + ε) - 2 * (b ⬝ᵥ c₀) + ∑ i : Fin k, ∑ j : Fin k, c₀ i * Ak i j * c₀ j := by linarith
    rw [hreal]
    change star w ⬝ᵥ (A1.map Complex.ofReal *ᵥ w) = _
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, w, Fin.snoc_castSucc,
      Fin.snoc_last, Pi.star_apply, Complex.star_def, map_neg, map_one, Complex.conj_ofReal,
      Matrix.map_apply, hA1_last_last, hA1_cast_last, hA1_last_cast, hA1_cast_cast,
      mul_one, one_mul]
    have h1 : ∑ i : Fin k, -(c₀ i : ℂ) * ((∑ j : Fin k, (Ak i j : ℂ) * -(c₀ j : ℂ)) + (b i : ℂ)) =
        (∑ i : Fin k, ∑ j : Fin k, (c₀ i : ℂ) * (Ak i j : ℂ) * (c₀ j : ℂ)) -
        (∑ i : Fin k, (c₀ i : ℂ) * (b i : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_add, Finset.mul_sum, sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by ring
      · ring
    have h2 : ∑ j : Fin k, (b j : ℂ) * -(c₀ j : ℂ) = -(∑ j : Fin k, (b j : ℂ) * (c₀ j : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
    push_cast
    have hbc : ∑ i : Fin k, (c₀ i : ℂ) * (b i : ℂ) = ∑ i : Fin k, (b i : ℂ) * (c₀ i : ℂ) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hbc]
    ring
  linarith

private lemma det_toeplitzCov_add_smul_eq_prod {ν : Measure (AddCircle (1 : ℝ))}
    [IsProbabilityMeasure ν] (hν_symm : ν.map Neg.neg = ν) {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    (toeplitzCov ν L + ε • (1 : Matrix (Fin L) (Fin L) ℝ)).det =
      ∏ k : Fin L, toeplitzDetRatio ν ε k.1 := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    unfold toeplitzDetRatio
    have hpos : 0 < (toeplitzCov ν n + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
      (toeplitzCov_add_smul_posDef hν_symm hε n).det_pos
    field_simp [hpos.ne']

/-! ### 2. Analytic polynomial approximation and Szegő limit for `ν ⟂ₘ volume` -/

/-- Power of a strictly-negative-frequency trigonometric polynomial stays strictly negative. -/
private lemma neg_freq_poly_pow (D : ℕ) (a : Fin D → ℂ) :
    ∀ r : ℕ, 1 ≤ r →
      ∃ b : Fin (r * D) → ℂ,
        ∀ θ : AddCircle (1 : ℝ),
          (∑ m : Fin D, a m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ) ^ r =
            ∑ m : Fin (r * D), b m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ := by
  intro r hr
  induction r with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨fun m => a ⟨m.1, by omega⟩, fun θ => ?_⟩
      simp only [Nat.zero_add, pow_one]
      refine Finset.sum_equiv (finCongr (one_mul D).symm) (by simp) fun m _ => ?_
      simp [finCongr]
    | succ m =>
      obtain ⟨b, hb⟩ := ih (Nat.succ_pos m)
      -- Multiply `∑_{i < (m+1)D} b_i e(-(i+1)θ)` by `∑_{j < D} a_j e(-(j+1)θ)`.
      let B : Fin ((m + 2) * D) → ℂ := fun l =>
        ∑ i : Fin ((m + 1) * D), ∑ j : Fin D,
          if i.1 + j.1 + 1 = l.1 then b i * a j else 0
      refine ⟨B, fun θ => ?_⟩
      rw [pow_succ, hb θ, Finset.sum_mul]
      calc
        ∑ i : Fin ((m + 1) * D),
            b i * AddCircle.fourier (-((i.1 + 1 : ℕ) : ℤ)) θ *
              ∑ j : Fin D, a j * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ
            = ∑ i : Fin ((m + 1) * D), ∑ j : Fin D,
                (b i * a j) * AddCircle.fourier (-((i.1 + j.1 + 2 : ℕ) : ℤ)) θ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hadd : AddCircle.fourier (-((i.1 + 1 : ℕ) : ℤ)) θ *
                  AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ =
                  AddCircle.fourier (-((i.1 + j.1 + 2 : ℕ) : ℤ)) θ := by
                rw [← AddCircle.fourier_add,
                    show (-((i.1 + 1 : ℕ) : ℤ)) + (-((j.1 + 1 : ℕ) : ℤ)) =
                      -((i.1 + j.1 + 2 : ℕ) : ℤ) by push_cast; ring]
              calc
                b i * AddCircle.fourier (-((i.1 + 1 : ℕ) : ℤ)) θ *
                    (a j * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ)
                    = (b i * a j) * (AddCircle.fourier (-((i.1 + 1 : ℕ) : ℤ)) θ *
                        AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ) := by ring
                _ = (b i * a j) * AddCircle.fourier (-((i.1 + j.1 + 2 : ℕ) : ℤ)) θ := by rw [hadd]
        _ = ∑ i : Fin ((m + 1) * D), ∑ j : Fin D,
              ∑ l : Fin ((m + 2) * D),
                (if i.1 + j.1 + 1 = l.1 then b i * a j else 0) *
                  AddCircle.fourier (-((l.1 + 1 : ℕ) : ℤ)) θ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              have hlt : i.1 + j.1 + 1 < (m + 2) * D := by
                have hi := i.2; have hj := j.2
                have : (m + 2) * D = (m + 1) * D + D := by ring
                omega
              let l0 : Fin ((m + 2) * D) := ⟨i.1 + j.1 + 1, hlt⟩
              rw [Finset.sum_eq_single l0]
              · have hl0 : l0.1 + 1 = i.1 + j.1 + 2 := by dsimp [l0]
                simp [l0, hl0]
              · intro l _ hne
                have hne' : i.1 + j.1 + 1 ≠ l.1 := fun h => hne (Fin.ext h.symm)
                simp [hne']
              · intro h; exact (h (Finset.mem_univ l0)).elim
        _ = ∑ l : Fin ((m + 2) * D),
              B l * AddCircle.fourier (-((l.1 + 1 : ℕ) : ℤ)) θ := by
              calc
                ∑ i : Fin ((m + 1) * D), ∑ j : Fin D, ∑ l : Fin ((m + 2) * D),
                    (if i.1 + j.1 + 1 = l.1 then b i * a j else 0) *
                      AddCircle.fourier (-((l.1 + 1 : ℕ) : ℤ)) θ
                    = ∑ i : Fin ((m + 1) * D), ∑ l : Fin ((m + 2) * D), ∑ j : Fin D,
                        (if i.1 + j.1 + 1 = l.1 then b i * a j else 0) *
                          AddCircle.fourier (-((l.1 + 1 : ℕ) : ℤ)) θ := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ l : Fin ((m + 2) * D), ∑ i : Fin ((m + 1) * D), ∑ j : Fin D,
                        (if i.1 + j.1 + 1 = l.1 then b i * a j else 0) *
                          AddCircle.fourier (-((l.1 + 1 : ℕ) : ℤ)) θ := Finset.sum_comm
                _ = ∑ l : Fin ((m + 2) * D),
                      B l * AddCircle.fourier (-((l.1 + 1 : ℕ) : ℤ)) θ := by
                      refine Finset.sum_congr rfl fun l _ => ?_
                      simp only [B, Finset.sum_mul]

/-- Partial sum `∑_{r=0}^P (p θ)^r / r!` of `exp(p θ)` for strictly-negative-frequency `p`
has the form `1 - ∑_{m=0}^{N-1} b_m e(-(m+1)θ)`. -/
private lemma exp_partial_sum_neg_freq (D : ℕ) (a : Fin D → ℂ) (P : ℕ) :
    ∃ (N : ℕ) (b : Fin N → ℂ),
      ∀ θ : AddCircle (1 : ℝ),
        (∑ r ∈ Finset.range (P + 1),
          ((r.factorial : ℝ) : ℂ)⁻¹ *
            (∑ m : Fin D, a m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ) ^ r) =
          1 - ∑ m : Fin N, b m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ := by
  let p : AddCircle (1 : ℝ) → ℂ :=
    fun θ => ∑ m : Fin D, a m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ
  have hpow : ∀ r : Fin P, ∃ c : Fin ((r.1 + 1) * D) → ℂ,
      ∀ θ, (p θ) ^ (r.1 + 1) =
        ∑ m : Fin ((r.1 + 1) * D), c m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ :=
    fun r => neg_freq_poly_pow D a (r.1 + 1) (Nat.succ_pos r.1)
  choose c hc using hpow
  let N := P * D
  let b : Fin N → ℂ := fun m =>
    -(∑ r : Fin P,
      if h : m.1 < (r.1 + 1) * D then
        (((r.1 + 1).factorial : ℝ) : ℂ)⁻¹ * c r ⟨m.1, h⟩
      else 0)
  refine ⟨N, b, fun θ => ?_⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, Complex.ofReal_one, inv_one, pow_zero, mul_one]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  have hneg_b : -(∑ m : Fin N, b m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ) =
      ∑ m : Fin N, ∑ r : Fin P,
        (if h : m.1 < (r.1 + 1) * D then
          (((r.1 + 1).factorial : ℝ) : ℂ)⁻¹ * c r ⟨m.1, h⟩
        else 0) * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [b, neg_mul, neg_neg, Finset.sum_mul]
  rw [hneg_b, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hc r θ, Finset.mul_sum]
  have hle : (r.1 + 1) * D ≤ N := Nat.mul_le_mul_right D r.2
  -- Restrict sum over `Fin N` to `Fin ((r.1 + 1) * D)` via `Finset.range`.
  have hsplit : ∑ m : Fin N,
      (if h : m.1 < (r.1 + 1) * D then
        (((r.1 + 1).factorial : ℝ) : ℂ)⁻¹ * c r ⟨m.1, h⟩
      else 0) * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ =
      ∑ m : Fin ((r.1 + 1) * D),
        (((r.1 + 1).factorial : ℝ) : ℂ)⁻¹ * (c r m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ) := by
    let g : ℕ → ℂ := fun m =>
      if h : m < (r.1 + 1) * D then
        (((r.1 + 1).factorial : ℝ) : ℂ)⁻¹ * c r ⟨m, h⟩ *
          AddCircle.fourier (-((m + 1 : ℕ) : ℤ)) θ
      else 0
    have hL : ∑ m : Fin N,
        (if h : m.1 < (r.1 + 1) * D then
          (((r.1 + 1).factorial : ℝ) : ℂ)⁻¹ * c r ⟨m.1, h⟩
        else 0) * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ =
        ∑ m ∈ Finset.range N, g m := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [g]
      split_ifs <;> ring
    have hR : ∑ m : Fin ((r.1 + 1) * D),
        (((r.1 + 1).factorial : ℝ) : ℂ)⁻¹ * (c r m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ) =
        ∑ m ∈ Finset.range ((r.1 + 1) * D), g m := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [g, m.2, ↓reduceDIte]
      ring
    rw [hL, hR]
    symm
    refine Finset.sum_subset (Finset.range_mono hle) fun m _ hm => ?_
    simp only [Finset.mem_range, not_lt] at hm
    simp [g, not_lt.mpr hm]
  exact hsplit.symm

/-- Every element of `Submodule.span ℂ (Set.range AddCircle.fourier)` is a finite linear combination
over `Finset.Icc (-D) D`. -/
private lemma mem_span_fourier_iff_Icc (q : C(AddCircle (1 : ℝ), ℂ))
    (hq : q ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier 1))) :
    ∃ (D : ℕ) (c : ℤ → ℂ),
      ∀ θ : AddCircle (1 : ℝ),
        q θ = ∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), c n * AddCircle.fourier n θ := by
  induction hq using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩
    refine ⟨n.natAbs, fun k => if k = n then 1 else 0, fun θ => ?_⟩
    have hn : n ∈ Finset.Icc (-(n.natAbs : ℤ)) (n.natAbs : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro h; exact (h hn).elim
  | zero =>
    refine ⟨0, fun _ => 0, fun θ => by simp⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨Dx, cx, hx⟩
    rcases ihy with ⟨Dy, cy, hy⟩
    let D := max Dx Dy
    let cx' : ℤ → ℂ := fun n => if n ∈ Finset.Icc (-(Dx : ℤ)) (Dx : ℤ) then cx n else 0
    let cy' : ℤ → ℂ := fun n => if n ∈ Finset.Icc (-(Dy : ℤ)) (Dy : ℤ) then cy n else 0
    refine ⟨D, fun n => cx' n + cy' n, fun θ => ?_⟩
    change x θ + y θ = _
    rw [hx θ, hy θ]
    have hsubx : Finset.Icc (-(Dx : ℤ)) (Dx : ℤ) ⊆ Finset.Icc (-(D : ℤ)) (D : ℤ) := by
      intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    have hsuby : Finset.Icc (-(Dy : ℤ)) (Dy : ℤ) ⊆ Finset.Icc (-(D : ℤ)) (D : ℤ) := by
      intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    have hx' : ∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), cx' n * AddCircle.fourier n θ =
        ∑ n ∈ Finset.Icc (-(Dx : ℤ)) (Dx : ℤ), cx n * AddCircle.fourier n θ := by
      symm
      refine Finset.sum_subset_zero_on_sdiff hsubx (fun n hn => by
        have hnot := (Finset.mem_sdiff.mp hn).2
        simp only [cx', hnot, ↓reduceIte, zero_mul]) (fun n hn => by
        simp only [cx', hn, ↓reduceIte])
    have hy' : ∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), cy' n * AddCircle.fourier n θ =
        ∑ n ∈ Finset.Icc (-(Dy : ℤ)) (Dy : ℤ), cy n * AddCircle.fourier n θ := by
      symm
      refine Finset.sum_subset_zero_on_sdiff hsuby (fun n hn => by
        have hnot := (Finset.mem_sdiff.mp hn).2
        simp only [cy', hnot, ↓reduceIte, zero_mul]) (fun n hn => by
        simp only [cy', hn, ↓reduceIte])
    rw [← hx', ← hy', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  | smul a x _ ihx =>
    rcases ihx with ⟨Dx, cx, hx⟩
    refine ⟨Dx, fun n => a * cx n, fun θ => ?_⟩
    change a * x θ = _
    rw [hx θ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring

private lemma sum_Icc_symm_split (D : ℕ) (f : ℤ → ℂ) :
    ∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), f n =
      f 0 + ∑ m : Fin D, (f ((m.1 + 1 : ℕ) : ℤ) + f (-((m.1 + 1 : ℕ) : ℤ))) := by
  induction D with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert ((k + 1 : ℕ) : ℤ) (insert (-((k + 1 : ℕ) : ℤ))
          (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((k + 1 : ℕ) : ℤ) ∉ insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : -((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- Key singular-measure approximation lemma: for any probability measure `ν ⟂ₘ volume` on
`AddCircle (1 : ℝ)`, any `ε > 0`, and any `δ > 0`, there exist `N : ℕ` and `b : Fin N → ℂ` with
`weightedL2Energy ν ε (1 - ∑_{m=0}^{N-1} b_m e(-(m+1)θ)) < ε + δ`. -/
private lemma exists_neg_freq_poly_energy_lt {ν : Measure (AddCircle (1 : ℝ))}
    [IsProbabilityMeasure ν] (hν_sing : ν ⟂ₘ volume) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (N : ℕ) (b : Fin N → ℂ),
      weightedL2Energy ν ε (fun θ =>
        1 - ∑ m : Fin N, b m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ) < ε + δ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  -- Step 1: Choose `M ≥ 1`, `η ∈ (0, 1)`, `γ > 0` so that
  -- `exp(2 * M * η + 4 * γ) * (exp(-2 * M) + η + ε) < ε + δ / 2`.
  let M : ℝ := max 1 (|Real.log (δ / 16)| / 2 + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := by linarith
  have hMexp : Real.exp (-2 * M) < δ / 16 := by
    have hlog_lt : -2 * M < Real.log (δ / 16) := by
      have h1 : |Real.log (δ / 16)| / 2 + 1 ≤ M := le_max_right _ _
      have h2 := neg_abs_le (Real.log (δ / 16))
      linarith
    calc
      Real.exp (-2 * M) < Real.exp (Real.log (δ / 16)) := Real.exp_lt_exp.mpr hlog_lt
      _ = δ / 16 := Real.exp_log (by positivity)
  have hbase_lt : Real.exp (-2 * M) + min (δ / 16) (1 / 2) + ε < ε + δ / 4 := by
    have h1 : min (δ / 16) (1 / 2) ≤ δ / 16 := min_le_left _ _
    linarith
  have hlim_t : Tendsto (fun t : ℝ => Real.exp t * (Real.exp (-2 * M) + min (δ / 16) (1 / 2) + ε))
      (nhds 0) (nhds (1 * (Real.exp (-2 * M) + min (δ / 16) (1 / 2) + ε))) := by
    have := (Real.continuous_exp.tendsto 0).mul_const (Real.exp (-2 * M) + min (δ / 16) (1 / 2) + ε)
    simpa [Real.exp_zero] using this
  have hmem_t : Set.Iio (ε + δ / 2) ∈ nhds (1 * (Real.exp (-2 * M) + min (δ / 16) (1 / 2) + ε)) :=
    Iio_mem_nhds (by linarith)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp (hlim_t hmem_t)
  let t₀ : ℝ := r₀ / 2
  have ht₀_pos : 0 < t₀ := half_pos hr₀_pos
  have ht₀_bound : Real.exp t₀ * (Real.exp (-2 * M) + min (δ / 16) (1 / 2) + ε) < ε + δ / 2 := by
    apply hr₀
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    dsimp only [t₀]
    linarith
  let η : ℝ := min (min (δ / 16) (1 / 2)) (t₀ / (4 * M))
  have hη_pos : 0 < η := by
    refine lt_min (lt_min (by positivity) (by norm_num)) (div_pos ht₀_pos (by positivity))
  have hη_le1 : η ≤ min (δ / 16) (1 / 2) := min_le_left _ _
  have hη_le2 : 2 * M * η ≤ t₀ / 2 := by
    have h1 : η ≤ t₀ / (4 * M) := min_le_right _ _
    have h4M : 0 < 4 * M := by positivity
    have h2 : η * (4 * M) ≤ t₀ := (le_div_iff₀ h4M).mp h1
    linarith
  let γ : ℝ := t₀ / 8
  have hγ_pos : 0 < γ := by positivity
  have hexp_bound : Real.exp (2 * M * η + 4 * γ) * (Real.exp (-2 * M) + η + ε) < ε + δ / 2 := by
    have h1 : 2 * M * η + 4 * γ ≤ t₀ := by simp only [γ]; linarith
    calc
      Real.exp (2 * M * η + 4 * γ) * (Real.exp (-2 * M) + η + ε)
          ≤ Real.exp t₀ * (Real.exp (-2 * M) + min (δ / 16) (1 / 2) + ε) := by
            gcongr
      _ < ε + δ / 2 := ht₀_bound
  -- Step 2: From `ν ⟂ₘ volume`, find compact `K` and open `U ⊇ K` with `ν Kᶜ < η` and `volume U < η`.
  obtain ⟨S, hS_meas, hS_nu, hS_vol⟩ := hν_sing
  have hSc_meas : MeasurableSet Sᶜ := hS_meas.compl
  have hSc_nu : ν Sᶜ = 1 := by
    have := measure_compl hS_meas (measure_ne_top ν S)
    rw [measure_univ, hS_nu, tsub_zero] at this
    exact this
  have hη_ne : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ :=
    hSc_meas.exists_isCompact_lt_add (measure_ne_top ν Sᶜ) hη_ne
  have hK_vol : (volume : Measure (AddCircle (1 : ℝ))) K = 0 :=
    measure_mono_null hK_sub hS_vol
  obtain ⟨U, hU_sup, hU_open, hU_lt⟩ :=
    K.exists_isOpen_lt_add (μ := (volume : Measure (AddCircle (1 : ℝ))))
      (by simp [hK_vol]) hη_ne
  rw [hK_vol, zero_add] at hU_lt
  have hKc_nu : ν.real Kᶜ ≤ η := by
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    have hcompl_real : ν.real Kᶜ = 1 - ν.real K := by
      rw [probReal_compl_eq_one_sub hK_meas]
    have hK_lt_real : (1 : ℝ) < ν.real K + η := by
      have h1 : ν Sᶜ < ν K + ENNReal.ofReal η := hK_lt
      rw [hSc_nu] at h1
      have h2 := ENNReal.toReal_strict_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν K, ENNReal.ofReal_ne_top⟩) h1
      rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top ν K) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hη_pos.le] at h2
      exact h2
    linarith
  have hU_vol : (volume : Measure (AddCircle (1 : ℝ))).real U ≤ η := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_lt.le
    rwa [ENNReal.toReal_ofReal hη_pos.le] at h2
  -- Step 3: Urysohn continuous function `u₀ : C(AddCircle 1, ℝ)` with `-M ≤ u₀ ≤ 0`,
  -- `u₀ = -M` on `K`, `u₀ = 0` on `Uᶜ`.
  have hdisj : Disjoint Uᶜ K := Set.disjoint_compl_left_iff_subset.mpr hU_sup
  obtain ⟨φ, hφ0, hφ1, hφ_icc⟩ :=
    exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl hK_comp.isClosed hdisj
  let u₀ : C(AddCircle (1 : ℝ), ℝ) :=
    ⟨fun θ => -M * φ θ, continuous_const.mul φ.continuous⟩
  have hu₀_le0 : ∀ θ, u₀ θ ≤ 0 := fun θ => by
    simp only [u₀, ContinuousMap.coe_mk]
    have h0 := (hφ_icc θ).1
    nlinarith
  have hu₀_ge : ∀ θ, -M ≤ u₀ θ := fun θ => by
    simp only [u₀, ContinuousMap.coe_mk]
    have h1 := (hφ_icc θ).2
    nlinarith
  have hu₀_K : ∀ θ ∈ K, u₀ θ = -M := fun θ hθ => by
    have h1 : φ θ = 1 := hφ1 hθ
    simp [u₀, h1]
  have hu₀_Uc : ∀ θ ∉ U, u₀ θ = 0 := fun θ hθ => by
    have h0 : φ θ = 0 := hφ0 hθ
    simp [u₀, h0]
  have hint_u₀_ge : -M * η ≤ ∫ θ, u₀ θ ∂volume := by
    have hle : ∀ θ : AddCircle (1 : ℝ), (-M) * U.indicator (fun _ => (1 : ℝ)) θ ≤ u₀ θ := by
      intro θ
      by_cases hθ : θ ∈ U
      · simp [Set.indicator_of_mem hθ, hu₀_ge θ]
      · simp [Set.indicator_of_notMem hθ, hu₀_Uc θ hθ]
    have hint1 : Integrable (fun θ : AddCircle (1 : ℝ) => (-M) * U.indicator (fun _ => (1 : ℝ)) θ)
        volume :=
      (integrable_const (1 : ℝ)).indicator hU_open.measurableSet |>.const_mul (-M)
    have hint2 : Integrable (fun θ : AddCircle (1 : ℝ) => u₀ θ) volume :=
      u₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      -M * η ≤ (-M) * (volume : Measure (AddCircle (1 : ℝ))).real U := by nlinarith
      _ = ∫ θ : AddCircle (1 : ℝ), (-M) * U.indicator (fun _ => (1 : ℝ)) θ ∂volume := by
            rw [integral_const_mul, integral_indicator_const _ hU_open.measurableSet,
                smul_eq_mul, mul_one]
      _ ≤ ∫ θ, u₀ θ ∂volume := integral_mono hint1 hint2 hle
  -- Step 4: Approximate `u₀` uniformly within `γ` by a real trigonometric polynomial `u`.
  let u₀C : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun θ => (u₀ θ : ℂ), Complex.continuous_ofReal.comp u₀.continuous⟩
  have hdense := AddCircle.span_fourier_closure_eq_top (T := (1 : ℝ))
  have hmem : u₀C ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier 1))).topologicalClosure := by
    rw [hdense]; trivial
  obtain ⟨q, hq_span, hq_dist⟩ := Metric.mem_closure_iff.mp hmem γ hγ_pos
  obtain ⟨D, c, hq_eq⟩ := mem_span_fourier_iff_Icc q hq_span
  let u : AddCircle (1 : ℝ) → ℝ := fun θ => (q θ).re
  have hu_approx : ∀ θ, |u θ - u₀ θ| < γ := by
    intro θ
    have h1 : ‖u₀C θ - q θ‖ ≤ ‖u₀C - q‖ := ContinuousMap.norm_coe_le_norm (u₀C - q) θ
    have h2 : ‖u₀C - q‖ < γ := by rwa [dist_eq_norm] at hq_dist
    have h3 : |u θ - u₀ θ| ≤ ‖u₀C θ - q θ‖ := by
      have hre : (u₀C θ - q θ).re = u₀ θ - u θ := by simp [u₀C, u]
      have habs := Complex.abs_re_le_norm (u₀C θ - q θ)
      rw [hre, abs_sub_comm] at habs
      exact habs
    exact lt_of_le_of_lt (le_trans h3 h1) h2
  -- Symmetrized Fourier coefficients `d n = (c n + conj (c (-n))) / 2` for `u`.
  let d : ℤ → ℂ := fun n => (c n + starRingEnd ℂ (c (-n))) / 2
  have hu_fourier : ∀ θ : AddCircle (1 : ℝ),
      (u θ : ℂ) = ∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), d n * AddCircle.fourier n θ := by
    intro θ
    have hu_def : (u θ : ℂ) = (q θ + starRingEnd ℂ (q θ)) / 2 := by
      simp only [u, Complex.add_conj]; push_cast; ring
    rw [hu_def, hq_eq θ, map_sum]
    have hconj_sum : ∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        starRingEnd ℂ (c n * AddCircle.fourier n θ) =
        ∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
          starRingEnd ℂ (c (-n)) * AddCircle.fourier n θ := by
      refine Finset.sum_nbij' (fun n => -n) (fun n => -n) ?_ ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n _; exact neg_neg n
      · intro n _; exact neg_neg n
      · intro n _
        rw [map_mul, ← AddCircle.fourier_neg, neg_neg]
    rw [hconj_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => by simp only [d]; ring
  -- Mean `ubar = (d 0).re = ∫ u ∂volume`.
  have hd0_eq : d 0 = ((∫ θ, u θ ∂volume : ℝ) : ℂ) := by
    have hint_u : Integrable u (volume : Measure (AddCircle (1 : ℝ))) :=
      (Complex.continuous_re.comp q.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : ((∫ θ, u θ ∂volume : ℝ) : ℂ) = ∫ θ, (u θ : ℂ) ∂volume :=
      (Complex.ofRealCLM.integral_comp_comm hint_u).symm
    rw [h1]
    simp_rw [hu_fourier]
    rw [integral_finset_sum_core]
    · simp_rw [integral_const_mul, integral_fourier_volume]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro n _ hn; simp [hn]
      · intro h; exact (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
    · intro n _
      exact (Continuous.mul continuous_const (AddCircle.fourier n).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hubar_ge : -(M * η + γ) ≤ (d 0).re := by
    have hre : (d 0).re = ∫ θ, u θ ∂volume := by rw [hd0_eq, Complex.ofReal_re]
    rw [hre]
    have hint_u : Integrable u (volume : Measure (AddCircle (1 : ℝ))) :=
      (Complex.continuous_re.comp q.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_lo : Integrable (fun θ => u₀ θ - γ) (volume : Measure (AddCircle (1 : ℝ))) :=
      (u₀.continuous.sub continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ θ, u₀ θ - γ ≤ u θ := fun θ => by
      have := (abs_lt.mp (hu_approx θ)).1; linarith
    have hmono := integral_mono hint_lo hint_u hpt
    rw [integral_sub (u₀.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const γ), integral_const] at hmono
    simp only [probReal_univ, one_smul] at hmono
    linarith
  -- Step 5: Define strictly-negative-frequency polynomial `p(θ) = ∑_{m=0}^{D-1} (2 * d (-(m+1))) e(-(m+1)θ)`
  -- and verify `(p θ).re = u θ - (d 0).re`.
  let a : Fin D → ℂ := fun m => 2 * d (-((m.1 + 1 : ℕ) : ℤ))
  let p : AddCircle (1 : ℝ) → ℂ :=
    fun θ => ∑ m : Fin D, a m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ
  have hp_re : ∀ θ : AddCircle (1 : ℝ), (p θ).re = u θ - (d 0).re := by
    intro θ
    have hd_conj : ∀ n : ℤ, d (-n) = starRingEnd ℂ (d n) := by
      intro n
      simp only [d, neg_neg, map_div₀, map_add, map_ofNat, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      rw [add_comm]
    have hsplit : ∑ n ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), d n * AddCircle.fourier n θ =
        d 0 + ∑ m : Fin D, (d ((m.1 + 1 : ℕ) : ℤ) * AddCircle.fourier ((m.1 + 1 : ℕ) : ℤ) θ +
          d (-((m.1 + 1 : ℕ) : ℤ)) * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ) := by
      simpa [AddCircle.fourier_zero] using
        sum_Icc_symm_split D (fun n => d n * AddCircle.fourier n θ)
    have hu_re := congrArg Complex.re (hu_fourier θ)
    rw [Complex.ofReal_re, hsplit, Complex.add_re, Complex.re_sum] at hu_re
    rw [hu_re, add_sub_cancel_left]
    simp only [p, a, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpair : d ((m.1 + 1 : ℕ) : ℤ) * AddCircle.fourier ((m.1 + 1 : ℕ) : ℤ) θ =
        starRingEnd ℂ (d (-((m.1 + 1 : ℕ) : ℤ)) * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ) := by
      rw [map_mul, ← AddCircle.fourier_neg, neg_neg, ← hd_conj, neg_neg]
    rw [hpair, Complex.add_re, Complex.conj_re]
    have htwo : (2 * d (-((m.1 + 1 : ℕ) : ℤ)) *
        AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ).re =
        2 * (d (-((m.1 + 1 : ℕ) : ℤ)) * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ).re := by
      rw [mul_assoc]
      simp
    rw [htwo]
    ring
  -- Step 6: Bound `weightedL2Energy ν ε (exp ∘ p) < ε + δ / 2`.
  let g : AddCircle (1 : ℝ) → ℂ := fun θ => Complex.exp (p θ)
  have hg_norm_sq : ∀ θ, ‖g θ‖ ^ 2 = Real.exp (2 * (u θ - (d 0).re)) := by
    intro θ
    simp only [g, Complex.norm_exp, hp_re θ, ← Real.exp_natCast_mul, Nat.cast_ofNat]
  have hg_all : ∀ θ, ‖g θ‖ ^ 2 ≤ Real.exp (2 * M * η + 4 * γ) := by
    intro θ
    rw [hg_norm_sq]
    refine Real.exp_le_exp.mpr ?_
    have h1 : u θ < u₀ θ + γ := by have := (abs_lt.mp (hu_approx θ)).2; linarith
    have h2 : u₀ θ ≤ 0 := hu₀_le0 θ
    linarith
  have hg_K : ∀ θ ∈ K, ‖g θ‖ ^ 2 ≤ Real.exp (2 * M * η + 4 * γ) * Real.exp (-2 * M) := by
    intro θ hθ
    rw [hg_norm_sq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : u θ < u₀ θ + γ := by have := (abs_lt.mp (hu_approx θ)).2; linarith
    rw [hu₀_K θ hθ] at h1
    linarith
  have hQ_g_lt : weightedL2Energy ν ε g < ε + δ / 2 := by
    unfold weightedL2Energy
    have hg_cont : Continuous (fun θ => ‖g θ‖ ^ 2) := by
      have hp_cont : Continuous p := by unfold p; fun_prop
      fun_prop
    have hint_nu : Integrable (fun θ => ‖g θ‖ ^ 2) ν :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_vol : Integrable (fun θ => ‖g θ‖ ^ 2) (volume : Measure (AddCircle (1 : ℝ))) :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    -- Bound `∫ ‖g‖^2 dν` by splitting over `K` and `Kᶜ`.
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    have hnu_bound : ∫ θ, ‖g θ‖ ^ 2 ∂ν ≤
        Real.exp (2 * M * η + 4 * γ) * (Real.exp (-2 * M) + η) := by
      rw [← integral_add_compl hK_meas hint_nu]
      have h1 : ∫ θ in K, ‖g θ‖ ^ 2 ∂ν ≤
          Real.exp (2 * M * η + 4 * γ) * Real.exp (-2 * M) := by
        calc
          ∫ θ in K, ‖g θ‖ ^ 2 ∂ν
              ≤ ∫ _ in K, (Real.exp (2 * M * η + 4 * γ) * Real.exp (-2 * M)) ∂ν := by
                refine setIntegral_mono_on hint_nu.integrableOn (integrableOn_const) hK_meas hg_K
          _ = ν.real K * (Real.exp (2 * M * η + 4 * γ) * Real.exp (-2 * M)) := by
                rw [setIntegral_const, smul_eq_mul]
          _ ≤ 1 * (Real.exp (2 * M * η + 4 * γ) * Real.exp (-2 * M)) := by
                gcongr
                exact measureReal_le_one
          _ = Real.exp (2 * M * η + 4 * γ) * Real.exp (-2 * M) := one_mul _
      have h2 : ∫ θ in Kᶜ, ‖g θ‖ ^ 2 ∂ν ≤ Real.exp (2 * M * η + 4 * γ) * η := by
        calc
          ∫ θ in Kᶜ, ‖g θ‖ ^ 2 ∂ν
              ≤ ∫ _ in Kᶜ, Real.exp (2 * M * η + 4 * γ) ∂ν :=
                setIntegral_mono_on hint_nu.integrableOn (integrableOn_const) hK_meas.compl
                  (fun θ _ => hg_all θ)
          _ = ν.real Kᶜ * Real.exp (2 * M * η + 4 * γ) := by
                rw [setIntegral_const, smul_eq_mul]
          _ ≤ η * Real.exp (2 * M * η + 4 * γ) := by gcongr
          _ = Real.exp (2 * M * η + 4 * γ) * η := mul_comm _ _
      linarith
    have hvol_bound : ∫ θ, ‖g θ‖ ^ 2 ∂volume ≤ Real.exp (2 * M * η + 4 * γ) := by
      calc
        ∫ θ, ‖g θ‖ ^ 2 ∂volume
            ≤ ∫ _ : AddCircle (1 : ℝ), Real.exp (2 * M * η + 4 * γ) ∂volume :=
              integral_mono hint_vol (integrable_const _) hg_all
        _ = Real.exp (2 * M * η + 4 * γ) := by simp
    calc
      (∫ θ, ‖g θ‖ ^ 2 ∂ν) + ε * ∫ θ, ‖g θ‖ ^ 2 ∂volume
          ≤ Real.exp (2 * M * η + 4 * γ) * (Real.exp (-2 * M) + η) +
              ε * Real.exp (2 * M * η + 4 * γ) := by
            gcongr
      _ = Real.exp (2 * M * η + 4 * γ) * (Real.exp (-2 * M) + η + ε) := by ring
      _ < ε + δ / 2 := hexp_bound
  -- Step 7: Uniformly approximate `g = exp ∘ p` by partial Taylor sums `g_P`.
  have hp_cont : Continuous p := by unfold p; fun_prop
  obtain ⟨R, hR⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hp_cont.continuousOn
  let R' := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hp_bdd : ∀ θ : AddCircle (1 : ℝ), ‖p θ‖ ≤ R' := fun θ =>
    le_trans (hR θ (Set.mem_univ _)) (le_max_left R 1)
  -- Uniform error `‖g θ - g_P θ‖ ≤ ∑_{r} R'^(r + P + 1) / (r + P + 1)! → 0`.
  have hsum_R : Summable (fun r : ℕ => R' ^ r / (r.factorial : ℝ)) :=
    Real.summable_pow_div_factorial R'
  have hts_R : ∑' r : ℕ, R' ^ r / (r.factorial : ℝ) = Real.exp R' := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have htail_tendsto : Tendsto (fun P : ℕ => ∑' r : ℕ, R' ^ (r + (P + 1)) / ((r + (P + 1)).factorial : ℝ))
      atTop (nhds 0) := by
    have h2 : Tendsto (fun P : ℕ => Real.exp R' - ∑ r ∈ Finset.range (P + 1), R' ^ r / (r.factorial : ℝ))
        atTop (nhds 0) := by
      have hhas := hsum_R.hasSum.tendsto_sum_nat
      rw [hts_R] at hhas
      have hshift := hhas.comp (tendsto_add_atTop_nat 1)
      have hsub := (tendsto_const_nhds (x := Real.exp R')).sub hshift
      simpa [sub_self, Function.comp_def] using hsub
    refine squeeze_zero (fun P => tsum_nonneg fun r => by positivity) (fun P => ?_) h2
    have hsplit := hsum_R.sum_add_tsum_nat_add (P + 1)
    rw [hts_R] at hsplit
    linarith
  -- Choose `P` large enough that `g_P` has `weightedL2Energy ν ε g_P < ε + δ`.
  let M_g : ℝ := Real.exp R'
  have hM_g_pos : 0 < M_g := Real.exp_pos R'
  have hτ_pos : 0 < min 1 (δ / (4 * (1 + ε) * (2 * M_g + 1))) :=
    lt_min zero_lt_one (by positivity)
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp
    (htail_tendsto.eventually (gt_mem_nhds hτ_pos))
  let gP : AddCircle (1 : ℝ) → ℂ := fun θ =>
    ∑ r ∈ Finset.range (P + 1), ((r.factorial : ℝ) : ℂ)⁻¹ * (p θ) ^ r
  have hgP_close : ∀ θ : AddCircle (1 : ℝ),
      ‖g θ - gP θ‖ ≤ ∑' r : ℕ, R' ^ (r + (P + 1)) / ((r + (P + 1)).factorial : ℝ) := by
    intro θ
    have hser : Summable (fun r : ℕ => ((r.factorial : ℝ) : ℂ)⁻¹ * (p θ) ^ r) := by
      refine Summable.of_norm_bounded (g := fun r => R' ^ r / (r.factorial : ℝ)) hsum_R fun r => ?_
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg _), norm_pow, inv_mul_eq_div]
      gcongr
      exact hp_bdd θ
    have hexp_eq : g θ = ∑' r : ℕ, ((r.factorial : ℝ) : ℂ)⁻¹ * (p θ) ^ r := by
      simp only [g, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      congr 1; ext r
      rw [div_eq_inv_mul, Complex.ofReal_natCast]
    have hdiff : g θ - gP θ =
        ∑' r : ℕ, (((r + (P + 1)).factorial : ℝ) : ℂ)⁻¹ * (p θ) ^ (r + (P + 1)) := by
      rw [hexp_eq]
      have hsplit := hser.sum_add_tsum_nat_add (P + 1)
      exact sub_eq_of_eq_add' hsplit.symm
    rw [hdiff]
    have hser_shift : Summable (fun r : ℕ => (((r + (P + 1)).factorial : ℝ) : ℂ)⁻¹ * (p θ) ^ (r + (P + 1))) :=
      (summable_nat_add_iff (P + 1)).mpr hser
    have hsum_R_shift : Summable (fun r : ℕ => R' ^ (r + (P + 1)) / ((r + (P + 1)).factorial : ℝ)) :=
      (summable_nat_add_iff (P + 1)).mpr hsum_R
    refine (norm_tsum_le_tsum_norm hser_shift.norm).trans ?_
    refine hser_shift.norm.tsum_le_tsum (fun r => ?_) hsum_R_shift
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg _), norm_pow, inv_mul_eq_div]
    gcongr
    exact hp_bdd θ
  have hsq_diff : ∀ θ : AddCircle (1 : ℝ),
      ‖gP θ‖ ^ 2 ≤ ‖g θ‖ ^ 2 + δ / (4 * (1 + ε)) := by
    intro θ
    have hdist : ‖g θ - gP θ‖ < min 1 (δ / (4 * (1 + ε) * (2 * M_g + 1))) :=
      lt_of_le_of_lt (hgP_close θ) (hP P le_rfl)
    have hdist1 : ‖g θ - gP θ‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
    have hdist2 : ‖g θ - gP θ‖ ≤ δ / (4 * (1 + ε) * (2 * M_g + 1)) :=
      le_of_lt (lt_of_lt_of_le hdist (min_le_right _ _))
    have hg_le : ‖g θ‖ ≤ M_g := by
      simp only [g, M_g, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm (p θ)).trans (hp_bdd θ))
    have hgP_le : ‖gP θ‖ ≤ ‖g θ‖ + ‖g θ - gP θ‖ := by
      have := norm_sub_le (g θ) (g θ - gP θ)
      simpa using this
    have hdiff_sq : ‖gP θ‖ ^ 2 - ‖g θ‖ ^ 2 ≤ ‖g θ - gP θ‖ * (2 * M_g + 1) := by
      have h1 : ‖gP θ‖ - ‖g θ‖ ≤ ‖g θ - gP θ‖ := by linarith
      have h2 : ‖gP θ‖ + ‖g θ‖ ≤ 2 * M_g + 1 := by linarith
      have h3 : 0 ≤ ‖gP θ‖ + ‖g θ‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have h4 : 0 ≤ ‖g θ - gP θ‖ := norm_nonneg _
      nlinarith
    have hbound : ‖g θ - gP θ‖ * (2 * M_g + 1) ≤ δ / (4 * (1 + ε)) := by
      have hpos : 0 < 2 * M_g + 1 := by positivity
      calc
        ‖g θ - gP θ‖ * (2 * M_g + 1)
            ≤ (δ / (4 * (1 + ε) * (2 * M_g + 1))) * (2 * M_g + 1) := by gcongr
        _ = δ / (4 * (1 + ε)) := by field_simp [hpos.ne']
    linarith
  have hQ_gP_lt : weightedL2Energy ν ε gP < ε + δ := by
    unfold weightedL2Energy at hQ_g_lt ⊢
    have hgP_cont : Continuous (fun θ => ‖gP θ‖ ^ 2) := by
      have : Continuous gP := by unfold gP; fun_prop
      fun_prop
    have hg_cont : Continuous (fun θ => ‖g θ‖ ^ 2) := by
      have : Continuous g := by unfold g; fun_prop
      fun_prop
    have hnu_le : ∫ θ, ‖gP θ‖ ^ 2 ∂ν ≤ (∫ θ, ‖g θ‖ ^ 2 ∂ν) + δ / (4 * (1 + ε)) := by
      calc
        ∫ θ, ‖gP θ‖ ^ 2 ∂ν
            ≤ ∫ θ, (‖g θ‖ ^ 2 + δ / (4 * (1 + ε))) ∂ν :=
              integral_mono
                (hgP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                ((hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
                  (integrable_const _))
                hsq_diff
        _ = (∫ θ, ‖g θ‖ ^ 2 ∂ν) + δ / (4 * (1 + ε)) := by
              rw [integral_add
                (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (integrable_const _), integral_const]
              simp
    have hvol_le : ∫ θ, ‖gP θ‖ ^ 2 ∂volume ≤ (∫ θ, ‖g θ‖ ^ 2 ∂volume) + δ / (4 * (1 + ε)) := by
      calc
        ∫ θ, ‖gP θ‖ ^ 2 ∂volume
            ≤ ∫ θ, (‖g θ‖ ^ 2 + δ / (4 * (1 + ε))) ∂volume :=
              integral_mono
                (hgP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                ((hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
                  (integrable_const _))
                hsq_diff
        _ = (∫ θ, ‖g θ‖ ^ 2 ∂volume) + δ / (4 * (1 + ε)) := by
              rw [integral_add
                (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (integrable_const _), integral_const]
              simp
    have h1eps : (1 + ε) * (δ / (4 * (1 + ε))) = δ / 4 := by
      have : (0 : ℝ) < 1 + ε := by linarith
      field_simp [this.ne']
    calc
      (∫ θ, ‖gP θ‖ ^ 2 ∂ν) + ε * ∫ θ, ‖gP θ‖ ^ 2 ∂volume
          ≤ ((∫ θ, ‖g θ‖ ^ 2 ∂ν) + δ / (4 * (1 + ε))) +
              ε * ((∫ θ, ‖g θ‖ ^ 2 ∂volume) + δ / (4 * (1 + ε))) := by
            gcongr
      _ = ((∫ θ, ‖g θ‖ ^ 2 ∂ν) + ε * ∫ θ, ‖g θ‖ ^ 2 ∂volume) +
            (1 + ε) * (δ / (4 * (1 + ε))) := by ring
      _ = ((∫ θ, ‖g θ‖ ^ 2 ∂ν) + ε * ∫ θ, ‖g θ‖ ^ 2 ∂volume) + δ / 4 := by rw [h1eps]
      _ < ε + δ := by linarith
  obtain ⟨N, b, hb⟩ := exp_partial_sum_neg_freq D a P
  refine ⟨N, b, ?_⟩
  have hfun : (fun θ => 1 - ∑ m : Fin N, b m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ) = gP := by
    ext θ; exact (hb θ).symm
  rwa [hfun]

/-- Cesàro mean of a sequence tending to `0` tends to `0`. -/
private lemma cesaro_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun L : ℕ => (1 / (L : ℝ)) * ∑ k : Fin L, u k.1) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hu (ε / 2) (half_pos hε)
  let B : ℝ := ∑ k ∈ Finset.range K, |u k|
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨max (max K 1) N₀, fun L hL => ?_⟩
  have hLK : K ≤ L := le_trans (le_max_left K 1) (le_trans (le_max_left _ N₀) hL)
  have hL1 : 1 ≤ L := le_trans (le_max_right K 1) (le_trans (le_max_left _ N₀) hL)
  have hLN : N₀ ≤ L := le_trans (le_max_right _ N₀) hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL1)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (one_div_pos.mpr hLpos),
      Fin.sum_univ_eq_sum_range]
  have hsplit : ∑ k ∈ Finset.range L, u k =
      (∑ k ∈ Finset.range K, u k) + ∑ k ∈ Finset.Ico K L, u k := by
    rw [← Finset.sum_range_add_sum_Ico u hLK]
  have habs_le : |∑ k ∈ Finset.range L, u k| ≤ B + (L : ℝ) * (ε / 2) := by
    rw [hsplit]
    calc
      |(∑ k ∈ Finset.range K, u k) + ∑ k ∈ Finset.Ico K L, u k|
          ≤ |∑ k ∈ Finset.range K, u k| + |∑ k ∈ Finset.Ico K L, u k| := abs_add_le _ _
      _ ≤ B + ∑ k ∈ Finset.Ico K L, |u k| :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ B + ∑ _k ∈ Finset.Ico K L, (ε / 2) := by
            gcongr with k hk
            have hkK : K ≤ k := (Finset.mem_Ico.mp hk).1
            simpa [Real.dist_eq] using (hK k hkK).le
      _ = B + ((L - K : ℕ) : ℝ) * (ε / 2) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ B + (L : ℝ) * (ε / 2) := by
            gcongr
            exact_mod_cast Nat.sub_le L K
  have hB_lt : B / (L : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hLpos]
    have h1 : 2 * B / ε < (L : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hLN)
    have h2 : 2 * B < (L : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  calc
    1 / (L : ℝ) * |∑ k ∈ Finset.range L, u k|
        ≤ 1 / (L : ℝ) * (B + (L : ℝ) * (ε / 2)) := by gcongr
    _ = B / (L : ℝ) + ε / 2 := by field_simp [hLpos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- **Szegő determinant limit for singular symmetric measures**:
For any symmetric probability measure `ν ⟂ₘ volume` on `AddCircle (1 : ℝ)` and every `ε > 0`,
`(1 / L) * log det(1 + ε⁻¹ • Σ_L) → 0` as `L → ∞`. -/
theorem szego_log_det_tendsto_zero {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hν_symm : ν.map Neg.neg = ν) (hν_sing : ν ⟂ₘ volume) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L : ℕ =>
      (1 / (L : ℝ)) * Real.log (Matrix.det (1 + ε⁻¹ • toeplitzCov ν L))) atTop (nhds 0) := by
  -- Step 1: `toeplitzDetRatio ν ε k → ε` as `k → ∞`.
  have hratio_tendsto : Tendsto (toeplitzDetRatio ν ε) atTop (nhds ε) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, b, hN_lt⟩ := exists_neg_freq_poly_energy_lt hν_sing hε hδ
    refine ⟨N, fun k hk => ?_⟩
    have hge : ε ≤ toeplitzDetRatio ν ε k := toeplitzDetRatio_ge_eps hν_symm hε k
    have hanti : toeplitzDetRatio ν ε k ≤ toeplitzDetRatio ν ε N :=
      toeplitzDetRatio_antitone hν_symm hε hk
    -- Relate `weightedL2Energy ν ε (1 - ∑_{m=0}^{N-1} b_m e(-(m+1)θ))` to `toeplitzDetRatio ν ε N`.
    let c : Fin N → ℂ := fun j => b ⟨N - 1 - j.1, by omega⟩
    have hle_N := toeplitzDetRatio_le_weightedL2Energy hν_symm hε N c
    have hfun : (fun θ : AddCircle (1 : ℝ) =>
        1 - ∑ j : Fin N, c j * AddCircle.fourier ((j : ℤ) - (N : ℤ)) θ) =
        fun θ => 1 - ∑ m : Fin N, b m * AddCircle.fourier (-((m.1 + 1 : ℕ) : ℤ)) θ := by
      ext θ
      congr 1
      refine Finset.sum_equiv (Fin.revPerm) (by simp) fun j _ => ?_
      simp only [c, Fin.revPerm_apply]
      have hrev : (⟨N - 1 - j.1, by omega⟩ : Fin N) = j.rev := by
        ext; simp only [Fin.val_rev]; omega
      rw [hrev]
      have hj : j.1 < N := j.2
      have hrv : j.rev.1 = N - (j.1 + 1) := Fin.val_rev j
      have hadd : j.rev.1 + 1 = N - j.1 := by omega
      have hcast : ((j.rev.1 + 1 : ℕ) : ℤ) = (N : ℤ) - (j.1 : ℤ) := by
        rw [hadd, Nat.cast_sub (le_of_lt hj)]
      rw [show (j.1 : ℤ) - (N : ℤ) = -((j.rev.1 + 1 : ℕ) : ℤ) by rw [hcast]; ring]
    rw [hfun] at hle_N
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  -- Step 2: `log (toeplitzDetRatio ν ε k / ε) → 0`.
  have hlog_ratio : Tendsto (fun k : ℕ => Real.log (toeplitzDetRatio ν ε k / ε)) atTop (nhds 0) := by
    have hdiv : Tendsto (fun k : ℕ => toeplitzDetRatio ν ε k / ε) atTop (nhds 1) := by
      simpa [div_self hε.ne'] using hratio_tendsto.div_const ε
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
  -- Step 3: Identify `Real.log (det (1 + ε⁻¹ • Σ_L)) = ∑_{k < L} log (toeplitzDetRatio ν ε k / ε)`.
  have hlog_eq : ∀ L : ℕ,
      Real.log (Matrix.det (1 + ε⁻¹ • toeplitzCov ν L)) =
        ∑ k : Fin L, Real.log (toeplitzDetRatio ν ε k.1 / ε) := by
    intro L
    have hscale : (1 : Matrix (Fin L) (Fin L) ℝ) + ε⁻¹ • toeplitzCov ν L =
        ε⁻¹ • (toeplitzCov ν L + ε • (1 : Matrix (Fin L) (Fin L) ℝ)) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hε.ne', one_smul, add_comm]
    rw [hscale, Matrix.det_smul, Fintype.card_fin, det_toeplitzCov_add_smul_eq_prod hν_symm hε L]
    have hprod_eq : (ε⁻¹) ^ L * ∏ k : Fin L, toeplitzDetRatio ν ε k.1 =
        ∏ k : Fin L, (toeplitzDetRatio ν ε k.1 / ε) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          div_eq_inv_mul, inv_pow]
    rw [hprod_eq, Real.log_prod]
    intro k _
    exact (div_pos (lt_of_lt_of_le hε (toeplitzDetRatio_ge_eps hν_symm hε k.1)) hε).ne'
  simp_rw [hlog_eq]
  exact cesaro_tendsto_zero hlog_ratio

/-! ### 3. Kronecker product eigenvalue identity and asymptotic bound -/

/-- The `r`-fold Kronecker power `A^{⊗ r}` indexed by `Fin r → Fin L`. -/
def kroneckerPow {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (r : ℕ) :
    Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ :=
  Matrix.of fun i j => ∏ c : Fin r, A (i c) (j c)

/-- Determinant of `1 + s • A^{⊗ r}` equals `∏_{i : Fin r → Fin L} (1 + s * ∏_c λ_{i c})`,
where `λ` are the eigenvalues of real symmetric `A`. -/
theorem det_one_add_smul_kroneckerPow {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.IsHermitian) (s : ℝ) (r : ℕ) :
    Matrix.det (1 + s • kroneckerPow A r) =
      ∏ i : Fin r → Fin L, (1 + s * ∏ c : Fin r, hA.eigenvalues (i c)) := by
  let U : Matrix (Fin L) (Fin L) ℝ := (hA.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_mul' : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply, Function.comp_def] using h
  let Ur : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ := kroneckerPow U r
  have hUr_orth : Ur * Urᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Ur, kroneckerPow, Matrix.of_apply,
      Matrix.one_apply]
    have hprod_sum : ∑ k : Fin r → Fin L, (∏ c : Fin r, U (i c) (k c)) * (∏ c : Fin r, U (j c) (k c)) =
        ∏ c : Fin r, ∑ kc : Fin L, U (i c) kc * U (j c) kc := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.prod_mul_distrib]
    rw [hprod_sum]
    have hcoord : ∀ c : Fin r, ∑ kc : Fin L, U (i c) kc * U (j c) kc =
        if i c = j c then 1 else 0 := by
      intro c
      have h := congrFun (congrFun hU_mul (i c)) (j c)
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    simp_rw [hcoord]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      have hex : ∃ c : Fin r, i c ≠ j c := by
        by_contra hall
        push Not at hall
        exact hij (funext hall)
      rcases hex with ⟨c₀, hc₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ c₀) (by simp [hc₀])
  have hdiag : kroneckerPow A r =
      Ur * Matrix.diagonal (fun i : Fin r → Fin L => ∏ c : Fin r, hA.eigenvalues (i c)) * Urᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Ur, kroneckerPow,
      Matrix.of_apply, mul_ite, mul_zero]
    have hcollapse : ∀ x : Fin r → Fin L,
        (∑ k : Fin r → Fin L,
          (if k = x then (∏ c : Fin r, U (i c) (k c)) * (∏ c : Fin r, hA.eigenvalues (k c)) else 0)) =
        (∏ c : Fin r, U (i c) (x c)) * (∏ c : Fin r, hA.eigenvalues (x c)) := by
      intro x
      rw [Finset.sum_ite_eq' Finset.univ x]
      simp
    simp_rw [hcollapse]
    have hprod_sum : ∑ x : Fin r → Fin L,
        (∏ c : Fin r, U (i c) (x c)) * (∏ c : Fin r, hA.eigenvalues (x c)) *
          (∏ c : Fin r, U (j c) (x c)) =
        ∏ c : Fin r, ∑ xc : Fin L, U (i c) xc * hA.eigenvalues xc * U (j c) xc := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hprod_sum]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hAij := congrFun (congrFun hspec (i c)) (j c)
    rw [hAij]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun xc _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ xc]
    simp
  have hmat : (1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) + s • kroneckerPow A r =
      Ur * Matrix.diagonal (fun i : Fin r → Fin L => 1 + s * ∏ c : Fin r, hA.eigenvalues (i c)) * Urᵀ := by
    rw [hdiag, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hUr_orth]
    have h1 : Ur * Urᵀ = Ur * (1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) * Urᵀ := by
      rw [Matrix.mul_one]
    nth_rw 1 [h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> simp
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hdet_orth : Ur.det * Urᵀ.det = 1 := by
    rw [← Matrix.det_mul, hUr_orth, Matrix.det_one]
  calc
    Ur.det * (∏ i : Fin r → Fin L, (1 + s * ∏ c : Fin r, hA.eigenvalues (i c))) * Urᵀ.det
        = (Ur.det * Urᵀ.det) *
            (∏ i : Fin r → Fin L, (1 + s * ∏ c : Fin r, hA.eigenvalues (i c))) := by ring
    _ = ∏ i : Fin r → Fin L, (1 + s * ∏ c : Fin r, hA.eigenvalues (i c)) := by
          rw [hdet_orth, one_mul]

/-- Elementary product inequality: `1 + ∏_{c} x_c ≤ ∏_{c} (1 + x_c)` for `x_c ≥ 0` and `r ≥ 1`. -/
private lemma one_add_prod_le_prod_one_add {r : ℕ} (hr : 1 ≤ r) (x : Fin r → ℝ)
    (hx : ∀ c, 0 ≤ x c) :
    1 + ∏ c : Fin r, x c ≤ ∏ c : Fin r, (1 + x c) := by
  induction r with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp
    | succ m =>
      have hL : ∏ c : Fin (m + 2), x c = x 0 * ∏ c : Fin (m + 1), x c.succ := Fin.prod_univ_succ x
      have hR : ∏ c : Fin (m + 2), (1 + x c) = (1 + x 0) * ∏ c : Fin (m + 1), (1 + x c.succ) :=
        Fin.prod_univ_succ (fun c => 1 + x c)
      rw [hL, hR]
      have hih := ih (Nat.succ_pos m) (fun c => x c.succ) (fun c => hx c.succ)
      have h0 : 0 ≤ x 0 := hx 0
      have hp : 0 ≤ ∏ c : Fin (m + 1), x c.succ := Finset.prod_nonneg fun c _ => hx c.succ
      nlinarith

private lemma one_le_prod_of_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- **Kronecker product eigenvalue bound** (the paper, proof of Theorem 5(b)):
for any positive semidefinite `A : Matrix (Fin L) (Fin L) ℝ`, `L ≥ 1`, `r ≥ 1`, `ε ∈ (0, 1]`,
and `δ > 0`:
`(1 / L^r) * log det(1 + ε⁻¹ • A^{⊗ r}) ≤ log(1 + ε⁻¹ δ^r) + (r log(ε⁻¹) / (L log(1 + δ))) log det(1 + A) + (r / L) log det(1 + A)`. -/
theorem kroneckerPow_log_det_le {L r : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r)
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosSemidef)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    (1 / (L : ℝ) ^ r) * Real.log (Matrix.det (1 + ε⁻¹ • kroneckerPow A r)) ≤
      Real.log (1 + ε⁻¹ * δ ^ r) +
        ((r : ℝ) * Real.log ε⁻¹ / ((L : ℝ) * Real.log (1 + δ))) * Real.log (Matrix.det (1 + A)) +
        ((r : ℝ) / (L : ℝ)) * Real.log (Matrix.det (1 + A)) := by
  let lam : Fin L → ℝ := hA.1.eigenvalues
  have hlam : ∀ j : Fin L, 0 ≤ lam j := hA.eigenvalues_nonneg
  have hdet_r := det_one_add_smul_kroneckerPow hA.1 ε⁻¹ r
  have hdet_1 : Matrix.det (1 + A) = ∏ j : Fin L, (1 + lam j) := by
    have h1 := det_one_add_smul_kroneckerPow hA.1 1 1
    have heq : (1 : Matrix (Fin L) (Fin L) ℝ) + A =
        ((1 : Matrix (Fin 1 → Fin L) (Fin 1 → Fin L) ℝ) +
          (1 : ℝ) • kroneckerPow A 1).submatrix (fun j _ => j) (fun j _ => j) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, one_smul,
        kroneckerPow, Matrix.of_apply, Fin.prod_univ_one]
      have hiff : (fun _ : Fin 1 => i) = (fun _ : Fin 1 => j) ↔ i = j :=
        ⟨fun h => congrFun h 0, fun h => by subst h; rfl⟩
      simp [hiff]
    rw [heq]
    let e : Fin L ≃ (Fin 1 → Fin L) :=
      { toFun := fun j _ => j
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun c => by fin_cases c; rfl }
    change Matrix.det (((1 : Matrix (Fin 1 → Fin L) (Fin 1 → Fin L) ℝ) +
      (1 : ℝ) • kroneckerPow A 1).submatrix e e) = _
    rw [Matrix.det_submatrix_equiv_self e, h1]
    refine Finset.prod_equiv e.symm (by simp) fun f _ => by
      simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_one, one_mul, lam]
  have hlog_1 : Real.log (Matrix.det (1 + A)) = ∑ j : Fin L, Real.log (1 + lam j) := by
    rw [hdet_1, Real.log_prod]
    intro j _
    linarith [hlam j]
  have hlog_r : Real.log (Matrix.det (1 + ε⁻¹ • kroneckerPow A r)) =
      ∑ i : Fin r → Fin L, Real.log (1 + ε⁻¹ * ∏ c : Fin r, lam (i c)) := by
    rw [hdet_r, Real.log_prod]
    intro i _
    have hp : 0 ≤ ∏ c : Fin r, lam (i c) := Finset.prod_nonneg fun c _ => hlam (i c)
    have hinv : 0 < ε⁻¹ := inv_pos.mpr hε0
    positivity
  -- Partition `Fin r → Fin L` into `good` (all `lam (i c) ≤ δ`) and `bad` (`∃ c, δ < lam (i c)`).
  classical
  let bad : Finset (Fin r → Fin L) := Finset.univ.filter (fun i => ∃ c : Fin r, δ < lam (i c))
  have hinv_ge1 : 1 ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε1
  have hlog_inv_nonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hinv_ge1
  have hterm_le : ∀ i : Fin r → Fin L,
      Real.log (1 + ε⁻¹ * ∏ c : Fin r, lam (i c)) ≤
        Real.log (1 + ε⁻¹ * δ ^ r) +
        (if i ∈ bad then Real.log ε⁻¹ else 0) +
        ∑ c : Fin r, Real.log (1 + lam (i c)) := by
    intro i
    by_cases hi : i ∈ bad
    · simp only [hi, ↓reduceIte]
      have hprod_le : 1 + ε⁻¹ * ∏ c : Fin r, lam (i c) ≤
          ε⁻¹ * ∏ c : Fin r, (1 + lam (i c)) := by
        have h1 := one_add_prod_le_prod_one_add hr (fun c => lam (i c)) (fun c => hlam (i c))
        have hp : 0 ≤ ∏ c : Fin r, lam (i c) := Finset.prod_nonneg fun c _ => hlam (i c)
        have h2 : 1 + ε⁻¹ * ∏ c : Fin r, lam (i c) ≤ ε⁻¹ * (1 + ∏ c : Fin r, lam (i c)) := by
          nlinarith
        have h3 : ε⁻¹ * (1 + ∏ c : Fin r, lam (i c)) ≤ ε⁻¹ * ∏ c : Fin r, (1 + lam (i c)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε0.le)
        exact le_trans h2 h3
      have hlog_le : Real.log (1 + ε⁻¹ * ∏ c : Fin r, lam (i c)) ≤
          Real.log ε⁻¹ + ∑ c : Fin r, Real.log (1 + lam (i c)) := by
        have hpos : 0 < 1 + ε⁻¹ * ∏ c : Fin r, lam (i c) := by
          have hp : 0 ≤ ∏ c : Fin r, lam (i c) := Finset.prod_nonneg fun c _ => hlam (i c)
          positivity
        calc
          Real.log (1 + ε⁻¹ * ∏ c : Fin r, lam (i c))
              ≤ Real.log (ε⁻¹ * ∏ c : Fin r, (1 + lam (i c))) := Real.log_le_log hpos hprod_le
          _ = Real.log ε⁻¹ + Real.log (∏ c : Fin r, (1 + lam (i c))) :=
                Real.log_mul (inv_ne_zero hε0.ne')
                  (Finset.prod_ne_zero_iff.mpr fun c _ => by linarith [hlam (i c)])
          _ = Real.log ε⁻¹ + ∑ c : Fin r, Real.log (1 + lam (i c)) := by
                rw [Real.log_prod fun c _ => by linarith [hlam (i c)]]
      have hlog_δ_nonneg : 0 ≤ Real.log (1 + ε⁻¹ * δ ^ r) :=
        Real.log_nonneg (by linarith [show 0 ≤ ε⁻¹ * δ ^ r by positivity])
      linarith
    · simp only [hi, ↓reduceIte, add_zero]
      have hall : ∀ c : Fin r, lam (i c) ≤ δ := by
        intro c
        by_contra hlt
        push Not at hlt
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨c, hlt⟩⟩)
      have hprod_le : ∏ c : Fin r, lam (i c) ≤ δ ^ r := by
        have hle_prod : ∀ (s : Finset (Fin r)), ∏ c ∈ s, lam (i c) ≤ ∏ _c ∈ s, δ := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have h1 := hlam (i a)
            have h2 := hall a
            have h3 : 0 ≤ ∏ c ∈ s, lam (i c) := Finset.prod_nonneg fun c _ => hlam (i c)
            nlinarith
        calc
          ∏ c : Fin r, lam (i c) ≤ ∏ _c : Fin r, δ := hle_prod Finset.univ
          _ = δ ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hlog_le : Real.log (1 + ε⁻¹ * ∏ c : Fin r, lam (i c)) ≤ Real.log (1 + ε⁻¹ * δ ^ r) := by
        refine Real.log_le_log ?_ ?_
        · have hp : 0 ≤ ∏ c : Fin r, lam (i c) := Finset.prod_nonneg fun c _ => hlam (i c)
          positivity
        · gcongr
      have hsum_nonneg : 0 ≤ ∑ c : Fin r, Real.log (1 + lam (i c)) :=
        Finset.sum_nonneg fun c _ => Real.log_nonneg (by linarith [hlam (i c)])
      linarith
  -- Sum over `i : Fin r → Fin L`.
  have hsum_le : ∑ i : Fin r → Fin L, Real.log (1 + ε⁻¹ * ∏ c : Fin r, lam (i c)) ≤
      (L : ℝ) ^ r * Real.log (1 + ε⁻¹ * δ ^ r) +
      (bad.card : ℝ) * Real.log ε⁻¹ +
      (r : ℝ) * (L : ℝ) ^ (r - 1) * ∑ j : Fin L, Real.log (1 + lam j) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm_le i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have hconst : ∑ _i : Fin r → Fin L, Real.log (1 + ε⁻¹ * δ ^ r) =
        (L : ℝ) ^ r * Real.log (1 + ε⁻¹ * δ ^ r) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
    have hbad_sum : ∑ i : Fin r → Fin L, (if i ∈ bad then Real.log ε⁻¹ else 0) =
        (bad.card : ℝ) * Real.log ε⁻¹ := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
    have hcoord_sum : ∑ i : Fin r → Fin L, ∑ c : Fin r, Real.log (1 + lam (i c)) =
        (r : ℝ) * (L : ℝ) ^ (r - 1) * ∑ j : Fin L, Real.log (1 + lam j) := by
      rw [Finset.sum_comm]
      have heach : ∀ c : Fin r, ∑ i : Fin r → Fin L, Real.log (1 + lam (i c)) =
          (L : ℝ) ^ (r - 1) * ∑ j : Fin L, Real.log (1 + lam j) := by
        intro c
        have hfib : ∑ i : Fin r → Fin L, Real.log (1 + lam (i c)) =
            ∑ j : Fin L, ∑ i ∈ Finset.univ.filter (fun f : Fin r → Fin L => f c = j),
              Real.log (1 + lam (i c)) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        rw [hfib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hconst_fib : ∑ i ∈ Finset.univ.filter (fun f : Fin r → Fin L => f c = j),
            Real.log (1 + lam (i c)) =
            ((Finset.univ.filter (fun f : Fin r → Fin L => f c = j)).card : ℝ) *
              Real.log (1 + lam j) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
        rw [hconst_fib]
        congr 1
        have hcard : (Finset.univ.filter (fun f : Fin r → Fin L => f c = j)).card = L ^ (r - 1) := by
          have heq : (Finset.univ.filter (fun f : Fin r → Fin L => f c = j)).card =
              Fintype.card ({k : Fin r // k ≠ c} → Fin L) := by
            refine Finset.card_bij (fun f _ k => f k.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro f₁ hf₁ f₂ hf₂ hEq
              funext k
              by_cases hk : k = c
              · subst hk
                rw [(Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2]
              · exact congrFun hEq ⟨k, hk⟩
            · intro g _
              refine ⟨fun k => if hk : k = c then j else g ⟨k, hk⟩, ?_, ?_⟩
              · simp
              · funext ⟨k, hk⟩; simp [hk]
          rw [heq, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
              Fintype.card_subtype_eq c, Fintype.card_fin]
        exact_mod_cast hcard
      simp_rw [heach]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    rw [hconst, hbad_sum, hcoord_sum] at h1
    exact h1
  -- Bound `bad.card` via union bound over `c : Fin r` and Markov on `#{j | δ < lam j}`.
  let bad1 : Finset (Fin L) := Finset.univ.filter (fun j => δ < lam j)
  have hbad_card : (bad.card : ℝ) ≤ (r : ℝ) * (L : ℝ) ^ (r - 1) * (bad1.card : ℝ) := by
    have hsub : bad ⊆ Finset.univ.biUnion (fun c : Fin r =>
        Finset.univ.filter (fun i : Fin r → Fin L => δ < lam (i c))) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨c, hc⟩
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩⟩
    have hle1 : bad.card ≤ ∑ c : Fin r, (Finset.univ.filter (fun i : Fin r → Fin L => δ < lam (i c))).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hle2 : ∀ c : Fin r, (Finset.univ.filter (fun i : Fin r → Fin L => δ < lam (i c))).card =
        L ^ (r - 1) * bad1.card := by
      intro c
      have hpart : (Finset.univ.filter (fun i : Fin r → Fin L => δ < lam (i c))).card =
          ∑ j ∈ bad1, (Finset.univ.filter (fun i : Fin r → Fin L => i c = j)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, bad1]
          constructor
          · intro h; exact ⟨i c, h, rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact hj
        · intro j₁ _ j₂ _ hne
          refine Finset.disjoint_left.mpr fun i hi₁ hi₂ => hne ?_
          rw [← (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2]
      rw [hpart]
      have hfib_card : ∀ j : Fin L,
          (Finset.univ.filter (fun i : Fin r → Fin L => i c = j)).card = L ^ (r - 1) := by
        intro j
        have heq : (Finset.univ.filter (fun i : Fin r → Fin L => i c = j)).card =
            Fintype.card ({k : Fin r // k ≠ c} → Fin L) := by
          refine Finset.card_bij (fun f _ k => f k.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro f₁ hf₁ f₂ hf₂ hEq
            funext k
            by_cases hk : k = c
            · subst hk; rw [(Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2]
            · exact congrFun hEq ⟨k, hk⟩
          · intro g _
            refine ⟨fun k => if hk : k = c then j else g ⟨k, hk⟩, by simp, ?_⟩
            funext ⟨k, hk⟩; simp [hk]
        rw [heq, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
            Fintype.card_subtype_eq c, Fintype.card_fin]
      simp_rw [hfib_card]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    simp_rw [hle2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle1
    have hcast : (bad.card : ℝ) ≤ ((r * (L ^ (r - 1) * bad1.card) : ℕ) : ℝ) := by
      exact_mod_cast hle1
    push_cast at hcast
    linarith
  have hmarkov : (bad1.card : ℝ) * Real.log (1 + δ) ≤ ∑ j : Fin L, Real.log (1 + lam j) := by
    calc
      (bad1.card : ℝ) * Real.log (1 + δ)
          = ∑ _j ∈ bad1, Real.log (1 + δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ bad1, Real.log (1 + lam j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt : δ < lam j := (Finset.mem_filter.mp hj).2
            exact Real.log_le_log (by linarith) (by linarith)
      _ ≤ ∑ j : Fin L, Real.log (1 + lam j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ => Real.log_nonneg (by linarith [hlam j]))
  -- Combine everything and divide by `L ^ r`.
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLr_pos : (0 : ℝ) < (L : ℝ) ^ r := pow_pos hLpos r
  have hlogδ_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hbad1_le : (bad1.card : ℝ) ≤ (∑ j : Fin L, Real.log (1 + lam j)) / Real.log (1 + δ) :=
    (le_div_iff₀ hlogδ_pos).mpr hmarkov
  rw [hlog_r, hlog_1]
  calc
    (1 / (L : ℝ) ^ r) * ∑ i : Fin r → Fin L, Real.log (1 + ε⁻¹ * ∏ c : Fin r, lam (i c))
        ≤ (1 / (L : ℝ) ^ r) *
            ((L : ℝ) ^ r * Real.log (1 + ε⁻¹ * δ ^ r) +
              (bad.card : ℝ) * Real.log ε⁻¹ +
              (r : ℝ) * (L : ℝ) ^ (r - 1) * ∑ j : Fin L, Real.log (1 + lam j)) := by
          gcongr
    _ ≤ (1 / (L : ℝ) ^ r) *
            ((L : ℝ) ^ r * Real.log (1 + ε⁻¹ * δ ^ r) +
              ((r : ℝ) * (L : ℝ) ^ (r - 1) *
                ((∑ j : Fin L, Real.log (1 + lam j)) / Real.log (1 + δ))) * Real.log ε⁻¹ +
              (r : ℝ) * (L : ℝ) ^ (r - 1) * ∑ j : Fin L, Real.log (1 + lam j)) := by
          gcongr
          exact le_trans hbad_card (by gcongr)
    _ = Real.log (1 + ε⁻¹ * δ ^ r) +
          ((r : ℝ) * Real.log ε⁻¹ / ((L : ℝ) * Real.log (1 + δ))) *
            (∑ j : Fin L, Real.log (1 + lam j)) +
          ((r : ℝ) / (L : ℝ)) * (∑ j : Fin L, Real.log (1 + lam j)) := by
          have hLr : (L : ℝ) ^ r = (L : ℝ) ^ (r - 1) * (L : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel hr]
          rw [hLr]
          field_simp [hLpos.ne', hlogδ_pos.ne']

/-- **Kronecker product determinant limit** for any symmetric probability measure `ν ⟂ₘ volume`
on `AddCircle (1 : ℝ)`, every `r ≥ 1`, and every `ε ∈ (0, 1]`:
`(1 / L^r) * log det(1 + ε⁻¹ • (Σ_L)^{⊗ r}) → 0` as `L → ∞`. -/
theorem kroneckerPow_toeplitzCov_log_det_tendsto_zero {ν : Measure (AddCircle (1 : ℝ))}
    [IsProbabilityMeasure ν] (hν_symm : ν.map Neg.neg = ν) (hν_sing : ν ⟂ₘ volume)
    {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Tendsto (fun L : ℕ =>
      (1 / (L : ℝ) ^ r) * Real.log (Matrix.det (1 + ε⁻¹ • kroneckerPow (toeplitzCov ν L) r)))
      atTop (nhds 0) := by
  have h1d : Tendsto (fun L : ℕ =>
      (1 / (L : ℝ)) * Real.log (Matrix.det (1 + toeplitzCov ν L))) atTop (nhds 0) := by
    simpa using szego_log_det_tendsto_zero hν_symm hν_sing zero_lt_one
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose explicit `δ = min 1 (ε * η / 4)` so `Real.log (1 + ε⁻¹ * δ ^ r) ≤ η / 4 < η / 2`.
  let δ : ℝ := min 1 (ε * η / 4)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ ≤ ε * η / 4 := min_le_right _ _
  have hlogδ_lt : Real.log (1 + ε⁻¹ * δ ^ r) < η / 2 := by
    have hpow : δ ^ r ≤ δ := by
      have hr' : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
      rw [hr', pow_succ]
      have h1 : δ ^ (r - 1) ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
      nlinarith
    have hprod : ε⁻¹ * δ ^ r ≤ η / 4 := by
      calc
        ε⁻¹ * δ ^ r ≤ ε⁻¹ * δ := by gcongr
        _ ≤ ε⁻¹ * (ε * η / 4) := by gcongr
        _ = η / 4 := by field_simp [hε0.ne']
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ε⁻¹ * δ ^ r)
    linarith
  have hlog1δ_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hinv_ge1 : 1 ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε1
  have hlog_inv_nonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hinv_ge1
  let K : ℝ := (r : ℝ) * Real.log ε⁻¹ / Real.log (1 + δ) + (r : ℝ)
  have hK_pos : 0 < K := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have h1 : 0 ≤ (r : ℝ) * Real.log ε⁻¹ / Real.log (1 + δ) := by positivity
    linarith
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp h1d) (η / (2 * K)) (by positivity)
  refine ⟨max L₀ 1, fun L hL => ?_⟩
  have hLL₀ : L₀ ≤ L := le_trans (le_max_left _ _) hL
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hbound := kroneckerPow_log_det_le hL1 hr (toeplitzCov_posSemidef hν_symm L) hε0 hε1 hδ_pos
  have hnonneg : 0 ≤ (1 / (L : ℝ) ^ r) *
      Real.log (Matrix.det (1 + ε⁻¹ • kroneckerPow (toeplitzCov ν L) r)) := by
    refine mul_nonneg (by positivity) ?_
    rw [det_one_add_smul_kroneckerPow (toeplitzCov_isHermitian hν_symm L) ε⁻¹ r]
    refine Real.log_nonneg ?_
    refine one_le_prod_of_ge_one Finset.univ _ fun i _ => ?_
    have hp : 0 ≤ ∏ c : Fin r, (toeplitzCov_isHermitian hν_symm L).eigenvalues (i c) :=
      Finset.prod_nonneg fun c _ => (toeplitzCov_posSemidef hν_symm L).eigenvalues_nonneg (i c)
    have : 0 ≤ ε⁻¹ * ∏ c : Fin r, (toeplitzCov_isHermitian hν_symm L).eigenvalues (i c) :=
      mul_nonneg (inv_nonneg.mpr hε0.le) hp
    linarith
  have h1d_L : (1 / (L : ℝ)) * Real.log (Matrix.det (1 + toeplitzCov ν L)) < η / (2 * K) := by
    have hdist := hL₀ L hLL₀
    rw [Real.dist_eq, sub_zero] at hdist
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hrew : ((r : ℝ) * Real.log ε⁻¹ / ((L : ℝ) * Real.log (1 + δ))) *
        Real.log (Matrix.det (1 + toeplitzCov ν L)) +
      ((r : ℝ) / (L : ℝ)) * Real.log (Matrix.det (1 + toeplitzCov ν L)) =
      K * ((1 / (L : ℝ)) * Real.log (Matrix.det (1 + toeplitzCov ν L))) := by
    simp only [K]
    field_simp [hLpos.ne', hlog1δ_pos.ne']
  have hKmul : K * ((1 / (L : ℝ)) * Real.log (Matrix.det (1 + toeplitzCov ν L))) < η / 2 := by
    calc
      K * ((1 / (L : ℝ)) * Real.log (Matrix.det (1 + toeplitzCov ν L)))
          < K * (η / (2 * K)) := mul_lt_mul_of_pos_left h1d_L hK_pos
      _ = η / 2 := by field_simp [hK_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

section RieszEntropy

open scoped NNReal RealInnerProductSpace
open ProbabilityTheory

/-! ### 4. Existence of a Stationary Gaussian `ℤ^r`-Action via Kolmogorov Extension -/

private lemma integrable_finset_sum_p3 {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd : Integrable (fun x => f a x + ∑ i ∈ s, f i x) μ := hfa.add hfs
    simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_p3 {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_p3 s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma torusChar_continuous {r : ℕ} (w : Fin r → ℤ) : Continuous (torusChar w) := by
  unfold torusChar
  have hchar : (fun θ : Torus r => ∏ c : Fin r, (AddCircle.toCircle (w c • θ c) : ℂ)) =
      fun θ : Torus r => ∏ c : Fin r, AddCircle.fourier (w c) (θ c) := by
    ext θ; rfl
  rw [hchar]
  fun_prop

private lemma torusChar_neg_arg {r : ℕ} (w : Fin r → ℤ) (θ : Torus r) :
    torusChar w (-θ) = torusChar (-w) θ := by
  unfold torusChar
  refine Finset.prod_congr rfl fun c _ => ?_
  simp [Pi.neg_apply]

private lemma torusChar_neg_freq {r : ℕ} (w : Fin r → ℤ) (θ : Torus r) :
    torusChar (-w) θ = starRingEnd ℂ (torusChar w θ) := by
  unfold torusChar
  rw [map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  have h1 : (AddCircle.toCircle ((-w) c • θ c) : ℂ) = AddCircle.fourier (-(w c)) (θ c) := rfl
  have h2 : (AddCircle.toCircle (w c • θ c) : ℂ) = AddCircle.fourier (w c) (θ c) := rfl
  rw [h1, h2, AddCircle.fourier_neg]

private lemma torusChar_add {r : ℕ} (u v : Fin r → ℤ) (θ : Torus r) :
    torusChar (u + v) θ = torusChar u θ * torusChar v θ := by
  unfold torusChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  have h1 : (AddCircle.toCircle ((u + v) c • θ c) : ℂ) = AddCircle.fourier (u c + v c) (θ c) := rfl
  have h2 : (AddCircle.toCircle (u c • θ c) : ℂ) = AddCircle.fourier (u c) (θ c) := rfl
  have h3 : (AddCircle.toCircle (v c • θ c) : ℂ) = AddCircle.fourier (v c) (θ c) := rfl
  rw [h1, h2, h3, AddCircle.fourier_add]

private lemma fourierCoeffTorus_neg_of_symm {r : ℕ} {σ : Measure (Torus r)}
    (hσ_symm : σ.map Neg.neg = σ) (w : Fin r → ℤ) :
    fourierCoeffTorus σ (-w) = fourierCoeffTorus σ w := by
  unfold fourierCoeffTorus
  have h1 : ∫ θ : Torus r, torusChar w (-θ) ∂σ =
      ∫ θ : Torus r, torusChar w θ ∂(σ.map Neg.neg) :=
    (integral_map continuous_neg.aemeasurable (torusChar_continuous w).aestronglyMeasurable).symm
  rw [hσ_symm] at h1
  simp_rw [← torusChar_neg_arg]
  exact h1

private lemma fourierCoeffTorus_im_eq_zero_of_symm {r : ℕ} {σ : Measure (Torus r)}
    [IsFiniteMeasure σ] (hσ_symm : σ.map Neg.neg = σ) (w : Fin r → ℤ) :
    (fourierCoeffTorus σ w).im = 0 := by
  unfold fourierCoeffTorus
  have hint : Integrable (torusChar w) σ :=
    (torusChar_continuous w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconj : starRingEnd ℂ (∫ θ, torusChar w θ ∂σ) =
      ∫ θ, starRingEnd ℂ (torusChar w θ) ∂σ :=
    (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint).symm
  have hneg : ∫ θ, starRingEnd ℂ (torusChar w θ) ∂σ = ∫ θ, torusChar (-w) θ ∂σ := by
    congr 1; ext θ; exact (torusChar_neg_freq w θ).symm
  rw [hneg] at hconj
  change starRingEnd ℂ (fourierCoeffTorus σ w) = fourierCoeffTorus σ (-w) at hconj
  rw [fourierCoeffTorus_neg_of_symm hσ_symm] at hconj
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  change (fourierCoeffTorus σ w).im = 0
  linarith

/-- Finite covariance matrix `((fourierCoeffTorus σ (u - v)).re)_{u, v ∈ I}` for a symmetric
spectral measure `σ` on `Torus r`. -/
noncomputable def torusCovMat {r : ℕ} (σ : Measure (Torus r)) (I : Finset (Fin r → ℤ)) :
    Matrix I I ℝ :=
  Matrix.of fun u v => (fourierCoeffTorus σ (u.1 - v.1)).re

lemma torusCovMat_ofReal {r : ℕ} {σ : Measure (Torus r)} [IsFiniteMeasure σ]
    (hσ_symm : σ.map Neg.neg = σ) (I : Finset (Fin r → ℤ)) (u v : I) :
    ((torusCovMat σ I u v : ℝ) : ℂ) = fourierCoeffTorus σ (u.1 - v.1) := by
  unfold torusCovMat
  simp only [Matrix.of_apply]
  apply Complex.ext
  · simp
  · exact (fourierCoeffTorus_im_eq_zero_of_symm hσ_symm (u.1 - v.1)).symm

private lemma torusCovMat_isHermitian {r : ℕ} {σ : Measure (Torus r)}
    (hσ_symm : σ.map Neg.neg = σ) (I : Finset (Fin r → ℤ)) :
    (torusCovMat σ I).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, torusCovMat, Matrix.of_apply]
  rw [show v.1 - u.1 = -(u.1 - v.1) by abel, fourierCoeffTorus_neg_of_symm hσ_symm]

theorem torusCovMat_posSemidef {r : ℕ} {σ : Measure (Torus r)} [IsFiniteMeasure σ]
    (hσ_symm : σ.map Neg.neg = σ) (I : Finset (Fin r → ℤ)) :
    (torusCovMat σ I).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨torusCovMat_isHermitian hσ_symm I, fun x => ?_⟩
  have hpt : ∀ θ : Torus r,
      ((‖∑ u : I, (x u : ℂ) * torusChar u.1 θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ u : I, ∑ v : I, ((x u * x v : ℝ) : ℂ) * torusChar (v.1 - u.1) θ := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← torusChar_neg_freq]
    have hmul : torusChar (-u.1) θ * torusChar v.1 θ = torusChar (v.1 - u.1) θ := by
      rw [← torusChar_add, show -u.1 + v.1 = v.1 - u.1 by abel]
    push_cast
    calc
      (x u : ℂ) * torusChar (-u.1) θ * ((x v : ℂ) * torusChar v.1 θ)
          = (x u : ℂ) * (x v : ℂ) * (torusChar (-u.1) θ * torusChar v.1 θ) := by ring
      _ = (x u : ℂ) * (x v : ℂ) * torusChar (v.1 - u.1) θ := by rw [hmul]
  have hint_lhs : Integrable (fun θ : Torus r => ‖∑ u : I, (x u : ℂ) * torusChar u.1 θ‖ ^ 2) σ := by
    have hcont : Continuous (fun θ : Torus r => ‖∑ u : I, (x u : ℂ) * torusChar u.1 θ‖ ^ 2) := by
      have : ∀ u : I, Continuous (fun θ : Torus r => (x u : ℂ) * torusChar u.1 θ) :=
        fun u => continuous_const.mul (torusChar_continuous u.1)
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hofReal : ((∫ θ : Torus r, ‖∑ u : I, (x u : ℂ) * torusChar u.1 θ‖ ^ 2 ∂σ : ℝ) : ℂ) =
      ∫ θ : Torus r, ((‖∑ u : I, (x u : ℂ) * torusChar u.1 θ‖ ^ 2 : ℝ) : ℂ) ∂σ :=
    (Complex.ofRealCLM.integral_comp_comm hint_lhs).symm
  have hcast : ((star x ⬝ᵥ (torusCovMat σ I *ᵥ x) : ℝ) : ℂ) =
      ((∫ θ : Torus r, ‖∑ u : I, (x u : ℂ) * torusChar u.1 θ‖ ^ 2 ∂σ : ℝ) : ℂ) := by
    rw [hofReal]
    simp_rw [hpt]
    rw [integral_finset_sum_p3]
    · simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_finset_sum_p3]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [integral_const_mul, Complex.ofReal_mul, Complex.ofReal_mul,
            torusCovMat_ofReal hσ_symm I u v,
            show u.1 - v.1 = -(v.1 - u.1) by abel,
            fourierCoeffTorus_neg_of_symm hσ_symm]
        unfold fourierCoeffTorus
        push_cast; ring
      · intro v _
        exact (continuous_const.mul (torusChar_continuous _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · intro u _
      have : ∀ v : I, Continuous (fun θ : Torus r => ((x u * x v : ℝ) : ℂ) * torusChar (v.1 - u.1) θ) :=
        fun v => continuous_const.mul (torusChar_continuous _)
      exact (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _))
  rw [Complex.ofReal_injective hcast]
  exact integral_nonneg fun _ => sq_nonneg _

/-- Finite-dimensional Gaussian projective family associated to a symmetric finite measure `σ`
on `Torus r`. -/
noncomputable def gaussianProjectiveFamily {r : ℕ} (σ : Measure (Torus r))
    (I : Finset (Fin r → ℤ)) : Measure (I → ℝ) :=
  (multivariateGaussian 0 (torusCovMat σ I)).map (MeasurableEquiv.toLp 2 (I → ℝ)).symm

instance gaussianProjectiveFamily_isProb {r : ℕ} (σ : Measure (Torus r))
    (I : Finset (Fin r → ℤ)) : IsProbabilityMeasure (gaussianProjectiveFamily σ I) := by
  unfold gaussianProjectiveFamily
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

theorem isProjectiveMeasureFamily_gaussian {r : ℕ} {σ : Measure (Torus r)}
    [IsFiniteMeasure σ] (hσ_symm : σ.map Neg.neg = σ) :
    IsProjectiveMeasureFamily (α := fun _ : Fin r → ℤ => ℝ) (gaussianProjectiveFamily σ) := by
  intro I J hJI
  conv_rhs => rw [gaussianProjectiveFamily]
  have hrm : Measurable (Finset.restrict₂ (π := fun _ : Fin r → ℤ => ℝ) hJI) :=
    Finset.measurable_restrict₂ hJI
  rw [Measure.map_map hrm (by fun_prop)]
  have hcomp : Finset.restrict₂ (π := fun _ => ℝ) hJI ∘
      (MeasurableEquiv.toLp 2 (I → ℝ)).symm =
      (MeasurableEquiv.toLp 2 (J → ℝ)).symm ∘ EuclideanSpace.restrict₂ hJI := by
    ext x j; rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hmp := measurePreserving_restrict₂_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
    (torusCovMat_posSemidef hσ_symm I) hJI
  have hsub : (torusCovMat σ I).submatrix
      (fun i : J => (⟨i.1, hJI i.2⟩ : I)) (fun i : J => (⟨i.1, hJI i.2⟩ : I)) =
      torusCovMat σ J := by
    ext u v; rfl
  have hzero : (0 : EuclideanSpace ℝ I).restrict₂ hJI = 0 := by ext i; rfl
  rw [hmp.map_eq, hsub, hzero]
  rfl

lemma charFun_map_clm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) (L : E →L[ℝ] F) (t : F) :
    charFun (μ.map L) t = charFun μ (L.adjoint t) := by
  rw [charFun_apply, charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
  congr 1; ext x
  rw [ContinuousLinearMap.adjoint_inner_right L x t]

/-- Canonical Gaussian probability measure on `(Fin r → ℤ) → ℝ` with spectral measure `σ`. -/
noncomputable def stationaryGaussianMeasure {r : ℕ} {σ : Measure (Torus r)}
    [IsFiniteMeasure σ] (hσ_symm : σ.map Neg.neg = σ) : Measure ((Fin r → ℤ) → ℝ) :=
  projectiveLimit (gaussianProjectiveFamily σ) (isProjectiveMeasureFamily_gaussian hσ_symm)

instance stationaryGaussianMeasure_isProb {r : ℕ} {σ : Measure (Torus r)}
    [IsFiniteMeasure σ] (hσ_symm : σ.map Neg.neg = σ) :
    IsProbabilityMeasure (stationaryGaussianMeasure hσ_symm) := by
  unfold stationaryGaussianMeasure
  infer_instance

/-- **Existence of a stationary real Gaussian `ℤ^r`-action** for any symmetric finite Borel
spectral measure `σ` on `Torus r`. -/
noncomputable def mkStationaryGaussianAction {r : ℕ} {σ : Measure (Torus r)}
    [IsFiniteMeasure σ] (hσ_symm : σ.map Neg.neg = σ) :
    StationaryGaussianAction r ((Fin r → ℤ) → ℝ) (stationaryGaussianMeasure hσ_symm) σ := by
  let μ := stationaryGaussianMeasure hσ_symm
  have hlim : IsProjectiveLimit μ (gaussianProjectiveFamily σ) :=
    isProjectiveLimit_projectiveLimit (isProjectiveMeasureFamily_gaussian hσ_symm)
  -- Coordinate shift measurable automorphism `T^w(x)(v) = x(v + w)`.
  let shiftEquiv : Multiplicative (Fin r → ℤ) → (((Fin r → ℤ) → ℝ) ≃ᵐ ((Fin r → ℤ) → ℝ)) :=
    fun g =>
      { toFun := fun x v => x (v + Multiplicative.toAdd g)
        invFun := fun x v => x (v - Multiplicative.toAdd g)
        left_inv := fun x => by ext v; simp
        right_inv := fun x => by ext v; simp
        measurable_toFun := measurable_pi_iff.mpr fun v =>
          measurable_pi_apply (v + Multiplicative.toAdd g)
        measurable_invFun := measurable_pi_iff.mpr fun v =>
          measurable_pi_apply (v - Multiplicative.toAdd g) }
  have hmp : ∀ g : Multiplicative (Fin r → ℤ), MeasurePreserving (shiftEquiv g) μ μ := by
    intro g
    refine ⟨(shiftEquiv g).measurable, ?_⟩
    let w := Multiplicative.toAdd g
    -- Show `μ.map (shiftEquiv g)` is also a projective limit of `gaussianProjectiveFamily σ`.
    have hlim_map : IsProjectiveLimit (μ.map (shiftEquiv g)) (gaussianProjectiveFamily σ) := by
      intro I
      rw [Measure.map_map (Finset.measurable_restrict I) (shiftEquiv g).measurable]
      let J : Finset (Fin r → ℤ) := I.image (fun u => u + w)
      let e : I ≃ J :=
        { toFun := fun u => ⟨u.1 + w, Finset.mem_image_of_mem _ u.2⟩
          invFun := fun v =>
            ⟨v.1 - w, by
              rcases Finset.mem_image.mp v.2 with ⟨u, hu, huv⟩
              simpa [← huv] using hu⟩
          left_inv := fun u => by ext; simp
          right_inv := fun v => by ext; simp }
      let pull : (J → ℝ) → (I → ℝ) := fun y u => y (e u)
      have hcomp : I.restrict ∘ (shiftEquiv g) = pull ∘ J.restrict := by
        ext x u; rfl
      have hpull_meas : Measurable pull :=
        measurable_pi_iff.mpr fun u => measurable_pi_apply (e u)
      rw [hcomp, ← Measure.map_map hpull_meas (Finset.measurable_restrict J), hlim J]
      unfold gaussianProjectiveFamily
      rw [Measure.map_map hpull_meas (by fun_prop)]
      -- Push both sides forward to `EuclideanSpace ℝ I` via `toLp 2` and compare `charFun`.
      have htoLp : ((multivariateGaussian 0 (torusCovMat σ J)).map
          (pull ∘ (MeasurableEquiv.toLp 2 (J → ℝ)).symm)).map (MeasurableEquiv.toLp 2 (I → ℝ)) =
          multivariateGaussian 0 (torusCovMat σ I) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        let L : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I :=
          { toFun := fun y => (WithLp.toLp 2) (fun u : I => y (e u))
            map_add' := fun x y => by ext u; rfl
            map_smul' := fun c x => by ext u; rfl
            cont := by fun_prop }
        have hfun : (MeasurableEquiv.toLp 2 (I → ℝ) ∘ (pull ∘ (MeasurableEquiv.toLp 2 (J → ℝ)).symm)) = L := by
          ext y u; rfl
        rw [hfun]
        have : IsProbabilityMeasure ((multivariateGaussian 0 (torusCovMat σ J)).map L) :=
          ⟨by rw [Measure.map_apply L.continuous.measurable MeasurableSet.univ]; simp⟩
        apply Measure.ext_of_charFun
        funext t
        rw [charFun_map_clm,
            charFun_multivariateGaussian (torusCovMat_posSemidef hσ_symm J),
            charFun_multivariateGaussian (torusCovMat_posSemidef hσ_symm I)]
        -- Compute adjoint `L.adjoint t`: `(L.adjoint t) v = t (e.symm v)`.
        have hadj : ∀ v : J, (L.adjoint t) v = t (e.symm v) := by
          intro v
          have h1 : ⟪L.adjoint t, EuclideanSpace.single v 1⟫ =
              ⟪t, L (EuclideanSpace.single v 1)⟫ :=
            ContinuousLinearMap.adjoint_inner_left L (EuclideanSpace.single v 1) t
          have hL : L (EuclideanSpace.single v 1) = EuclideanSpace.single (e.symm v) 1 := by
            ext u
            simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
              EuclideanSpace.single, PiLp.toLp_apply, PiLp.single_apply, Equiv.eq_symm_apply]
          rw [hL, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right] at h1
          simpa using h1
        have hquad : (L.adjoint t) ⬝ᵥ (torusCovMat σ J *ᵥ (L.adjoint t)) =
            t ⬝ᵥ (torusCovMat σ I *ᵥ t) := by
          simp only [dotProduct, Matrix.mulVec, hadj]
          refine Finset.sum_equiv e.symm (by simp) fun v _ => ?_
          congr 1
          refine Finset.sum_equiv e.symm (by simp) fun v' _ => ?_
          congr 1
          unfold torusCovMat
          simp only [Matrix.of_apply]
          have hv : v.1 = (e.symm v).1 + w := by simp [e]
          have hv' : v'.1 = (e.symm v').1 + w := by simp [e]
          rw [hv, hv', show ((e.symm v).1 + w) - ((e.symm v').1 + w) =
            (e.symm v).1 - (e.symm v').1 by abel]
        simp [hquad]
      have hback := congrArg (Measure.map (MeasurableEquiv.toLp 2 (I → ℝ)).symm) htoLp
      rw [Measure.map_map (by fun_prop) (by fun_prop)] at hback
      have hid : ((MeasurableEquiv.toLp 2 (I → ℝ)).symm ∘ MeasurableEquiv.toLp 2 (I → ℝ)) = id := by
        ext x; simp
      rw [hid, Measure.map_id] at hback
      exact hback
    exact IsProjectiveLimit.unique hlim_map hlim
  -- Build the `StationaryGaussianAction` record.
  refine
    { action :=
        { act := shiftEquiv
          act_one := fun x => by ext v; simp [shiftEquiv]
          act_mul := fun g h x => by
            ext v
            simp only [shiftEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_mul]
            congr 1; abel
          mp := hmp }
      coord := fun v x => x v
      coord_meas := fun v => measurable_pi_apply v
      shift_eq := fun v w x => by simp [shiftEquiv]
      gaussian := ⟨fun I => ?_⟩
      centered := fun v => ?_
      cov_eq := fun u v => ?_
      generates := rfl }
  · -- `HasGaussianLaw (fun ω => I.restrict ω) μ`
    have hmap : μ.map (fun ω => I.restrict ω) = gaussianProjectiveFamily σ I := hlim I
    have hgauss : IsGaussian (gaussianProjectiveFamily σ I) := by
      unfold gaussianProjectiveFamily
      let eL : EuclideanSpace ℝ I →L[ℝ] (I → ℝ) :=
        { toFun := WithLp.ofLp
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          cont := by fun_prop }
      have heq : (multivariateGaussian 0 (torusCovMat σ I)).map
          (MeasurableEquiv.toLp 2 (I → ℝ)).symm =
          (multivariateGaussian 0 (torusCovMat σ I)).map eL := rfl
      rw [heq]
      infer_instance
    have : IsGaussian (μ.map (fun ω => I.restrict ω)) := hmap ▸ hgauss
    exact ⟨(Finset.measurable_restrict I).aemeasurable, this⟩
  · -- `centered`: `∫ x, x v ∂μ = 0`
    let I : Finset (Fin r → ℤ) := {v}
    let vI : I := ⟨v, Finset.mem_singleton_self v⟩
    have h1 : ∫ x, x v ∂μ = ∫ y : I → ℝ, y vI ∂(μ.map I.restrict) := by
      have hm := integral_map (μ := μ) (φ := I.restrict) (f := fun y : I → ℝ => y vI)
        (Finset.measurable_restrict I).aemeasurable
        (measurable_pi_apply vI).aestronglyMeasurable
      exact hm.symm
    rw [h1, hlim I, gaussianProjectiveFamily]
    have hmap2 := integral_map (μ := multivariateGaussian 0 (torusCovMat σ I))
      (φ := (MeasurableEquiv.toLp 2 (I → ℝ)).symm) (f := fun y : I → ℝ => y vI)
      (by fun_prop) (measurable_pi_apply vI).aestronglyMeasurable
    rw [hmap2]
    have h2 : ∫ y : EuclideanSpace ℝ I, y vI ∂multivariateGaussian 0 (torusCovMat σ I) =
        (∫ y : EuclideanSpace ℝ I, y ∂multivariateGaussian 0 (torusCovMat σ I)) vI := by
      let ev : EuclideanSpace ℝ I →L[ℝ] ℝ := EuclideanSpace.proj vI
      exact (ev.integral_comp_comm IsGaussian.integrable_id)
    change ∫ y : EuclideanSpace ℝ I, y vI ∂multivariateGaussian 0 (torusCovMat σ I) = 0
    rw [h2, integral_id_multivariateGaussian]
    rfl
  · -- `cov_eq`: `((∫ x, x u * x v ∂μ : ℝ) : ℂ) = fourierCoeffTorus σ (u - v)`
    classical
    let I : Finset (Fin r → ℤ) := {u, v}
    let uI : I := ⟨u, Finset.mem_insert_self u {v}⟩
    let vI : I := ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
    have h1 : ∫ x, x u * x v ∂μ = ∫ y : I → ℝ, y uI * y vI ∂(μ.map I.restrict) := by
      have hm := integral_map (μ := μ) (φ := I.restrict) (f := fun y : I → ℝ => y uI * y vI)
        (Finset.measurable_restrict I).aemeasurable
        ((measurable_pi_apply uI).mul (measurable_pi_apply vI)).aestronglyMeasurable
      exact hm.symm
    rw [h1, hlim I, gaussianProjectiveFamily]
    have hmap2 := integral_map (μ := multivariateGaussian 0 (torusCovMat σ I))
      (φ := (MeasurableEquiv.toLp 2 (I → ℝ)).symm) (f := fun y : I → ℝ => y uI * y vI)
      (by fun_prop)
      ((measurable_pi_apply uI).mul (measurable_pi_apply vI)).aestronglyMeasurable
    rw [hmap2]
    have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
      (torusCovMat_posSemidef hσ_symm I) uI vI
    have hmu0 : ∀ w : I, ∫ y : EuclideanSpace ℝ I, y w ∂multivariateGaussian 0 (torusCovMat σ I) = 0 := by
      intro w
      let ev : EuclideanSpace ℝ I →L[ℝ] ℝ := EuclideanSpace.proj w
      have := ev.integral_comp_id_comm (μ := multivariateGaussian 0 (torusCovMat σ I)) IsGaussian.integrable_id
      rw [integral_id_multivariateGaussian] at this
      simpa [ev] using this
    have hm2 : ∀ w : I, MemLp (fun y : EuclideanSpace ℝ I => y w) 2
        (multivariateGaussian 0 (torusCovMat σ I)) := fun w => by
      refine (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (torusCovMat σ I))).norm.mono'
        (EuclideanSpace.proj w).continuous.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun y => PiLp.norm_apply_le y w
    rw [covariance_eq_sub (hm2 uI) (hm2 vI), hmu0 uI, hmu0 vI, mul_zero, sub_zero] at hcov
    have heq : ∫ y : EuclideanSpace ℝ I, y uI * y vI ∂multivariateGaussian 0 (torusCovMat σ I) =
        torusCovMat σ I uI vI := hcov
    change ((∫ y : EuclideanSpace ℝ I, y uI * y vI ∂multivariateGaussian 0 (torusCovMat σ I) : ℝ) : ℂ) = _
    rw [heq, torusCovMat_ofReal hσ_symm I uI vI]

/-! ### 5. Discrete Entropy, Subadditivity, Fano's Inequality, and Gaussian Mutual Information -/

/-- Discrete conditional entropy `H(A | B)` of two finite partitions. -/
noncomputable def discCondEntropy {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype ι] [Fintype κ] (A : Ω → ι) (B : Ω → κ) : ℝ :=
  ∑ j : κ, μ.real (B ⁻¹' {j}) *
    ∑ i : ι, Real.negMulLog (μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) / μ.real (B ⁻¹' {j}))

/-- Discrete mutual information `I(A; B)` of two finite partitions. -/
noncomputable def discMutualInfo {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype ι] [Fintype κ] (A : Ω → ι) (B : Ω → κ) : ℝ :=
  ∑ i : ι, ∑ j : κ,
    let p := μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j})
    let q := μ.real (A ⁻¹' {i}) * μ.real (B ⁻¹' {j})
    if p = 0 then 0 else p * Real.log (p / q)

private lemma measureReal_preimage_sum {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [Fintype ι] {A : Ω → ι} (hA : ∀ i, MeasurableSet (A ⁻¹' {i}))
    {s : Set Ω} (hs : MeasurableSet s) :
    ∑ i : ι, μ.real (A ⁻¹' {i} ∩ s) = μ.real s := by
  have hunion : (⋃ i : ι, A ⁻¹' {i} ∩ s) = s := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨A x, rfl, hx⟩⟩
  have hdisj : Pairwise (fun i₁ i₂ : ι => Disjoint (A ⁻¹' {i₁} ∩ s) (A ⁻¹' {i₂} ∩ s)) := by
    intro i₁ i₂ hne
    refine Set.disjoint_left.mpr fun x h1 h2 => hne ?_
    exact (Set.mem_singleton_iff.mp h1.1).symm.trans (Set.mem_singleton_iff.mp h2.1)
  conv_rhs => rw [← hunion, measureReal_iUnion_fintype hdisj (fun i => (hA i).inter hs)]

private lemma shannonEntropy_nonneg {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] (A : Ω → ι) :
    0 ≤ shannonEntropy μ A := by
  unfold shannonEntropy
  refine Finset.sum_nonneg fun i _ => ?_
  exact Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one

private lemma shannonEntropy_le_log_card {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι] {A : Ω → ι}
    (hA : ∀ i, MeasurableSet (A ⁻¹' {i})) :
    shannonEntropy μ A ≤ Real.log (Fintype.card ι : ℝ) := by
  unfold shannonEntropy
  have hsum1 : ∑ i : ι, μ.real (A ⁻¹' {i}) = 1 := by
    simpa [Set.inter_univ, probReal_univ] using measureReal_preimage_sum μ hA MeasurableSet.univ
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  -- Apply `ConcaveOn.le_map_sum` to `Real.negMulLog` with uniform weights `1 / card ι`.
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i : ι => μ.real (A ⁻¹' {i}))
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
    (fun i _ => measureReal_nonneg)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum1, mul_one] at hj
  have hrhs : Real.negMulLog ((Fintype.card ι : ℝ)⁻¹) =
      (Fintype.card ι : ℝ)⁻¹ * Real.log (Fintype.card ι : ℝ) := by
    rw [Real.negMulLog, Real.log_inv]
    ring
  rw [hrhs] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hcard_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul
  exact hmul

/-- Fundamental identity `H(A) = I(A; B) + H(A | B)`. -/
theorem shannonEntropy_eq_discMutualInfo_add_discCondEntropy
    {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype ι] [Fintype κ] {A : Ω → ι} {B : Ω → κ}
    (hA : ∀ i, MeasurableSet (A ⁻¹' {i})) (hB : ∀ j, MeasurableSet (B ⁻¹' {j})) :
    shannonEntropy μ A = discMutualInfo μ A B + discCondEntropy μ A B := by
  unfold shannonEntropy discMutualInfo discCondEntropy
  have hcond_swap : ∑ j : κ, μ.real (B ⁻¹' {j}) *
      ∑ i : ι, Real.negMulLog (μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) / μ.real (B ⁻¹' {j})) =
      ∑ i : ι, ∑ j : κ,
        μ.real (B ⁻¹' {j}) * Real.negMulLog (μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) / μ.real (B ⁻¹' {j})) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hcond_swap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ j : κ,
      (if μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) = 0 then 0
        else μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) *
          Real.log (μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) / (μ.real (A ⁻¹' {i}) * μ.real (B ⁻¹' {j})))) +
      μ.real (B ⁻¹' {j}) *
        Real.negMulLog (μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) / μ.real (B ⁻¹' {j})) =
      -(μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) * Real.log (μ.real (A ⁻¹' {i}))) := by
    intro j
    set pij := μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j})
    set pi := μ.real (A ⁻¹' {i})
    set pj := μ.real (B ⁻¹' {j})
    by_cases hpij : pij = 0
    · simp [hpij, Real.negMulLog_zero]
    · have hpij_pos : 0 < pij := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpij)
      have hpi_pos : 0 < pi := lt_of_lt_of_le hpij_pos (measureReal_mono Set.inter_subset_left)
      have hpj_pos : 0 < pj := lt_of_lt_of_le hpij_pos (measureReal_mono Set.inter_subset_right)
      simp only [hpij, ↓reduceIte, Real.negMulLog]
      rw [Real.log_div hpij_pos.ne' (mul_ne_zero hpi_pos.ne' hpj_pos.ne'),
          Real.log_mul hpi_pos.ne' hpj_pos.ne',
          Real.log_div hpij_pos.ne' hpj_pos.ne']
      field_simp [hpj_pos.ne']
      ring
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
  have hmarg : ∑ j : κ, μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) = μ.real (A ⁻¹' {i}) := by
    have h1 := measureReal_preimage_sum μ hB (hA i)
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => by rw [Set.inter_comm]
  rw [hmarg, Real.negMulLog]
  ring

/-- Chain rule `H(A, B) = H(B) + H(A | B)`. -/
theorem shannonEntropy_prod_eq {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] {A : Ω → ι} {B : Ω → κ}
    (hA : ∀ i, MeasurableSet (A ⁻¹' {i})) (hB : ∀ j, MeasurableSet (B ⁻¹' {j})) :
    shannonEntropy μ (fun ω => (A ω, B ω)) = shannonEntropy μ B + discCondEntropy μ A B := by
  unfold shannonEntropy discCondEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpre : ∀ i : ι, (fun ω => (A ω, B ω)) ⁻¹' {(i, j)} = A ⁻¹' {i} ∩ B ⁻¹' {j} := by
    intro i; ext ω; simp
  simp_rw [hpre]
  set pj := μ.real (B ⁻¹' {j})
  by_cases hpj : pj = 0
  · have hzero : ∀ i : ι, μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) = 0 := fun i =>
      le_antisymm ((measureReal_mono Set.inter_subset_right).trans hpj.le) measureReal_nonneg
    simp [hpj, hzero, Real.negMulLog_zero]
  · have hpj_pos : 0 < pj := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpj)
    have hmarg : ∑ i : ι, μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) = pj :=
      measureReal_preimage_sum μ hA (hB j)
    rw [Finset.mul_sum]
    have hterm : ∀ i : ι,
        Real.negMulLog (μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j})) =
        -(μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) * Real.log pj) +
          pj * Real.negMulLog (μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) / pj) := by
      intro i
      set pij := μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j})
      by_cases hpij : pij = 0
      · simp [hpij, Real.negMulLog_zero]
      · have hpij_pos : 0 < pij := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpij)
        simp only [Real.negMulLog]
        rw [Real.log_div hpij_pos.ne' hpj_pos.ne']
        field_simp [hpj_pos.ne']
        ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hmarg]
    simp [Real.negMulLog]

/-- Conditioning reduces discrete entropy: `H(A | (B, C)) ≤ H(A | B)`. -/
theorem discCondEntropy_mono_right {Ω ι κ γ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] [Fintype γ]
    {A : Ω → ι} {B : Ω → κ} {C : Ω → γ}
    (hA : ∀ i, MeasurableSet (A ⁻¹' {i})) (hB : ∀ j, MeasurableSet (B ⁻¹' {j}))
    (hC : ∀ k, MeasurableSet (C ⁻¹' {k})) :
    discCondEntropy μ A (fun ω => (B ω, C ω)) ≤ discCondEntropy μ A B := by
  unfold discCondEntropy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  set pj := μ.real (B ⁻¹' {j})
  by_cases hpj : pj = 0
  · have hzero : ∀ k : γ, μ.real ((fun ω => (B ω, C ω)) ⁻¹' {(j, k)}) = 0 := fun k => by
      have hsub : (fun ω => (B ω, C ω)) ⁻¹' {(j, k)} ⊆ B ⁻¹' {j} := fun ω h => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
        exact h.1
      exact le_antisymm ((measureReal_mono hsub).trans hpj.le) measureReal_nonneg
    simp [hpj, hzero]
  · have hpj_pos : 0 < pj := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpj)
    -- Swap `k` and `i` sums and apply concavity of `negMulLog` for each `i`.
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpre : ∀ k : γ, (fun ω => (B ω, C ω)) ⁻¹' {(j, k)} = B ⁻¹' {j} ∩ C ⁻¹' {k} := fun k => by
      ext ω; simp
    simp_rw [hpre]
    have hw_sum : ∑ k : γ, μ.real (B ⁻¹' {j} ∩ C ⁻¹' {k}) / pj = 1 := by
      rw [← Finset.sum_div]
      have h1 : ∑ k : γ, μ.real (B ⁻¹' {j} ∩ C ⁻¹' {k}) = pj := by
        have := measureReal_preimage_sum μ hC (hB j)
        dsimp only [pj]
        rw [← this]
        exact Finset.sum_congr rfl fun k _ => by rw [Set.inter_comm]
      rw [h1, div_self hpj_pos.ne']
    have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := fun k : γ => μ.real (B ⁻¹' {j} ∩ C ⁻¹' {k}) / pj)
      (p := fun k : γ => μ.real (A ⁻¹' {i} ∩ (B ⁻¹' {j} ∩ C ⁻¹' {k})) /
        μ.real (B ⁻¹' {j} ∩ C ⁻¹' {k}))
      (fun k _ => div_nonneg measureReal_nonneg hpj_pos.le)
      hw_sum
      (fun k _ => div_nonneg measureReal_nonneg measureReal_nonneg)
    have havg : ∑ k : γ, (μ.real (B ⁻¹' {j} ∩ C ⁻¹' {k}) / pj) •
        (μ.real (A ⁻¹' {i} ∩ (B ⁻¹' {j} ∩ C ⁻¹' {k})) / μ.real (B ⁻¹' {j} ∩ C ⁻¹' {k})) =
        μ.real (A ⁻¹' {i} ∩ B ⁻¹' {j}) / pj := by
      simp only [smul_eq_mul]
      have hterm : ∀ k : γ,
          (μ.real (B ⁻¹' {j} ∩ C ⁻¹' {k}) / pj) *
            (μ.real (A ⁻¹' {i} ∩ (B ⁻¹' {j} ∩ C ⁻¹' {k})) / μ.real (B ⁻¹' {j} ∩ C ⁻¹' {k})) =
          μ.real (C ⁻¹' {k} ∩ (A ⁻¹' {i} ∩ B ⁻¹' {j})) / pj := by
        intro k
        by_cases hjk : μ.real (B ⁻¹' {j} ∩ C ⁻¹' {k}) = 0
        · have hsub : C ⁻¹' {k} ∩ (A ⁻¹' {i} ∩ B ⁻¹' {j}) ⊆ B ⁻¹' {j} ∩ C ⁻¹' {k} :=
            fun ω h => ⟨h.2.2, h.1⟩
          have h0 : μ.real (C ⁻¹' {k} ∩ (A ⁻¹' {i} ∩ B ⁻¹' {j})) = 0 :=
            le_antisymm ((measureReal_mono hsub).trans hjk.le) measureReal_nonneg
          simp [hjk, h0]
        · have heq : A ⁻¹' {i} ∩ (B ⁻¹' {j} ∩ C ⁻¹' {k}) =
              C ⁻¹' {k} ∩ (A ⁻¹' {i} ∩ B ⁻¹' {j}) := by
            ext ω; simp only [Set.mem_inter_iff]; tauto
          rw [heq]
          field_simp [hjk, hpj_pos.ne']
      simp_rw [hterm]
      rw [← Finset.sum_div, measureReal_preimage_sum μ hC ((hA i).inter (hB j))]
    rw [havg] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hpj_pos.le
    rw [Finset.mul_sum] at hmul
    refine le_trans ?_ hmul
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    simp only [smul_eq_mul]
    field_simp [hpj_pos.ne']

lemma discCondEntropy_le_shannonEntropy {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] {A : Ω → ι} {B : Ω → κ}
    (hA : ∀ i, MeasurableSet (A ⁻¹' {i})) (hB : ∀ j, MeasurableSet (B ⁻¹' {j})) :
    discCondEntropy μ A B ≤ shannonEntropy μ A := by
  have h1 := discCondEntropy_mono_right μ (A := A) (B := fun _ : Ω => ()) (C := B) hA
    (fun _ => by simp) hB
  have h2 : discCondEntropy μ A (fun _ : Ω => ()) = shannonEntropy μ A := by
    unfold discCondEntropy shannonEntropy
    simp [probReal_univ]
  have h3 : discCondEntropy μ A (fun ω => ((), B ω)) = discCondEntropy μ A B := by
    unfold discCondEntropy
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpre : (fun ω => ((), B ω)) ⁻¹' {((), j)} = B ⁻¹' {j} := by ext ω; simp
    rw [hpre]
  linarith

lemma discCondEntropy_congr_equiv {Ω ι₁ ι₂ κ₁ κ₂ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (eA : ι₁ ≃ ι₂) (eB : κ₁ ≃ κ₂) (A : Ω → ι₁) (B : Ω → κ₁) :
    discCondEntropy μ (eA ∘ A) (eB ∘ B) = discCondEntropy μ A B := by
  unfold discCondEntropy
  refine Finset.sum_equiv eB.symm (by simp) fun j _ => ?_
  have hBpre : (eB ∘ B) ⁻¹' {j} = B ⁻¹' {eB.symm j} := by
    ext ω; simp [Equiv.eq_symm_apply]
  rw [hBpre]
  congr 1
  refine Finset.sum_equiv eA.symm (by simp) fun i _ => ?_
  have hApre : (eA ∘ A) ⁻¹' {i} = A ⁻¹' {eA.symm i} := by
    ext ω; simp [Equiv.eq_symm_apply]
  rw [hApre]

lemma shannonEntropy_congr_equiv {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) (A : Ω → ι₁) :
    shannonEntropy μ (e ∘ A) = shannonEntropy μ A := by
  unfold shannonEntropy
  refine Finset.sum_equiv e.symm (by simp) fun i _ => ?_
  have hpre : (e ∘ A) ⁻¹' {i} = A ⁻¹' {e.symm i} := by
    ext ω; simp [Equiv.eq_symm_apply]
  rw [hpre]

lemma discCondEntropy_nonneg {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] (A : Ω → ι) (B : Ω → κ) :
    0 ≤ discCondEntropy μ A B := by
  unfold discCondEntropy
  refine Finset.sum_nonneg fun j _ => mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun i _ => ?_)
  refine Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) ?_
  by_cases hj : μ.real (B ⁻¹' {j}) = 0
  · simp [hj]
  · have hpos : 0 < μ.real (B ⁻¹' {j}) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hj)
    exact (div_le_one hpos).mpr (measureReal_mono Set.inter_subset_right)

lemma shannonEntropy_le_of_comp {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] {B : Ω → κ} (f : κ → ι)
    (hB : ∀ j, MeasurableSet (B ⁻¹' {j})) :
    shannonEntropy μ (f ∘ B) ≤ shannonEntropy μ B := by
  classical
  have hA : ∀ i, MeasurableSet ((f ∘ B) ⁻¹' {i}) := fun i => by
    have : (f ∘ B) ⁻¹' {i} = ⋃ j ∈ Finset.univ.filter (fun j => f j = i), B ⁻¹' {j} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => hB j
  have h1 := shannonEntropy_prod_eq μ hA hB
  have h2 := shannonEntropy_prod_eq μ hB hA
  have hswap : shannonEntropy μ (fun ω => ((f ∘ B) ω, B ω)) =
      shannonEntropy μ (fun ω => (B ω, (f ∘ B) ω)) := by
    let e : ι × κ ≃ κ × ι := Equiv.prodComm ι κ
    exact (shannonEntropy_congr_equiv μ e (fun ω => ((f ∘ B) ω, B ω))).symm
  have hcond0 : discCondEntropy μ (f ∘ B) B = 0 := by
    unfold discCondEntropy
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : μ.real (B ⁻¹' {j}) = 0
    · simp [hj]
    · have hpos : 0 < μ.real (B ⁻¹' {j}) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hj)
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hfi : f j = i
      · have hint : (f ∘ B) ⁻¹' {i} ∩ B ⁻¹' {j} = B ⁻¹' {j} := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
            Set.mem_singleton_iff, and_iff_right_iff_imp]
          intro h; rw [h, hfi]
        rw [hint, div_self hpos.ne', Real.negMulLog_one]
      · have hint : (f ∘ B) ⁻¹' {i} ∩ B ⁻¹' {j} = ∅ := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro h1 h2; rw [h2] at h1; exact hfi h1
        rw [hint, measureReal_empty, zero_div, Real.negMulLog_zero]
  have hnn : 0 ≤ discCondEntropy μ B (f ∘ B) := discCondEntropy_nonneg μ B (f ∘ B)
  linarith

lemma shannonEntropy_le_add_discCondEntropy {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] {A : Ω → ι} {B : Ω → κ}
    (hA : ∀ i, MeasurableSet (A ⁻¹' {i})) (hB : ∀ j, MeasurableSet (B ⁻¹' {j})) :
    shannonEntropy μ A ≤ shannonEntropy μ B + discCondEntropy μ A B := by
  have hchain := shannonEntropy_prod_eq μ hA hB
  have hcomp : shannonEntropy μ A ≤ shannonEntropy μ (fun ω => (A ω, B ω)) := by
    simpa [Function.comp_def] using shannonEntropy_le_of_comp μ (B := fun ω => (A ω, B ω)) Prod.fst
      (fun ⟨i, j⟩ => by
        have : (fun ω => (A ω, B ω)) ⁻¹' {(i, j)} = A ⁻¹' {i} ∩ B ⁻¹' {j} := by ext ω; simp
        rw [this]; exact (hA i).inter (hB j))
  linarith

/-- Chain rule for conditional entropy: `H((A, B) | C) = H(B | C) + H(A | (B, C))`. -/
theorem discCondEntropy_prod_left {Ω ι κ γ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] [Fintype γ]
    {A : Ω → ι} {B : Ω → κ} {C : Ω → γ}
    (hA : ∀ i, MeasurableSet (A ⁻¹' {i})) (hB : ∀ j, MeasurableSet (B ⁻¹' {j}))
    (hC : ∀ k, MeasurableSet (C ⁻¹' {k})) :
    discCondEntropy μ (fun ω => (A ω, B ω)) C =
      discCondEntropy μ B C + discCondEntropy μ A (fun ω => (B ω, C ω)) := by
  have hAB : ∀ p : ι × κ, MeasurableSet ((fun ω => (A ω, B ω)) ⁻¹' {p}) := fun ⟨i, j⟩ => by
    have : (fun ω => (A ω, B ω)) ⁻¹' {(i, j)} = A ⁻¹' {i} ∩ B ⁻¹' {j} := by ext ω; simp
    rw [this]; exact (hA i).inter (hB j)
  have hBC : ∀ p : κ × γ, MeasurableSet ((fun ω => (B ω, C ω)) ⁻¹' {p}) := fun ⟨j, k⟩ => by
    have : (fun ω => (B ω, C ω)) ⁻¹' {(j, k)} = B ⁻¹' {j} ∩ C ⁻¹' {k} := by ext ω; simp
    rw [this]; exact (hB j).inter (hC k)
  have h1 := shannonEntropy_prod_eq μ hAB hC
  have h2 := shannonEntropy_prod_eq μ hA hBC
  have h3 := shannonEntropy_prod_eq μ hB hC
  have hassoc : shannonEntropy μ (fun ω => ((A ω, B ω), C ω)) =
      shannonEntropy μ (fun ω => (A ω, (B ω, C ω))) :=
    (shannonEntropy_congr_equiv μ (Equiv.prodAssoc ι κ γ) (fun ω => ((A ω, B ω), C ω))).symm
  linarith

/-- Subadditivity of discrete conditional entropy over any finite index set `S`. -/
theorem discCondEntropy_pi_le_sum {Ω α ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [DecidableEq α] [Fintype ι] [Fintype κ]
    (S : Finset α) (A : α → Ω → ι) (B : α → Ω → κ)
    (hA : ∀ s ∈ S, ∀ i, MeasurableSet (A s ⁻¹' {i}))
    (hB : ∀ s ∈ S, ∀ j, MeasurableSet (B s ⁻¹' {j})) :
    discCondEntropy μ (fun ω (s : S) => A s.1 ω) (fun ω (s : S) => B s.1 ω) ≤
      ∑ s ∈ S, discCondEntropy μ (A s) (B s) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold discCondEntropy
    have hpreA : ∀ f : ↥(∅ : Finset α) → ι, (fun ω (s : ↥(∅ : Finset α)) => A s.1 ω) ⁻¹' {f} = Set.univ := by
      intro f; ext ω; simp [funext_iff]
    have hpreB : ∀ g : ↥(∅ : Finset α) → κ, (fun ω (s : ↥(∅ : Finset α)) => B s.1 ω) ⁻¹' {g} = Set.univ := by
      intro g; ext ω; simp [funext_iff]
    simp [hpreA, hpreB, probReal_univ, Real.negMulLog_one]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    -- Equivalence `(insert a S → X) ≃ X × (S → X)`.
    let eI : (↥(insert a S) → ι) ≃ ι × (S → ι) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a S⟩,
          fun s => f ⟨s.1, Finset.mem_insert_of_mem s.2⟩)
        invFun := fun p s => if h : s.1 = a then p.1 else p.2 ⟨s.1, by
          have hs := s.2; rw [Finset.mem_insert] at hs; exact hs.resolve_left h⟩
        left_inv := fun f => by
          funext s
          by_cases h : s.1 = a
          · simp only [h, ↓reduceDIte]
            congr 1; exact Subtype.ext h.symm
          · simp [h]
        right_inv := fun ⟨x, g⟩ => by
          ext
          · simp
          · rename_i s
            have hne : s.1 ≠ a := fun h => ha (h ▸ s.2)
            simp [hne] }
    let eK : (↥(insert a S) → κ) ≃ κ × (S → κ) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a S⟩,
          fun s => f ⟨s.1, Finset.mem_insert_of_mem s.2⟩)
        invFun := fun p s => if h : s.1 = a then p.1 else p.2 ⟨s.1, by
          have hs := s.2; rw [Finset.mem_insert] at hs; exact hs.resolve_left h⟩
        left_inv := fun f => by
          funext s
          by_cases h : s.1 = a
          · simp only [h, ↓reduceDIte]
            congr 1; exact Subtype.ext h.symm
          · simp [h]
        right_inv := fun ⟨x, g⟩ => by
          ext
          · simp
          · rename_i s
            have hne : s.1 ≠ a := fun h => ha (h ▸ s.2)
            simp [hne] }
    have hcongr := discCondEntropy_congr_equiv μ eI eK
      (fun ω (s : ↥(insert a S)) => A s.1 ω) (fun ω (s : ↥(insert a S)) => B s.1 ω)
    rw [← hcongr]
    have hA_a : ∀ i, MeasurableSet (A a ⁻¹' {i}) := hA a (Finset.mem_insert_self a S)
    have hB_a : ∀ j, MeasurableSet (B a ⁻¹' {j}) := hB a (Finset.mem_insert_self a S)
    have hA_S : ∀ f : S → ι, MeasurableSet ((fun ω (s : S) => A s.1 ω) ⁻¹' {f}) := fun f => by
      have : (fun ω (s : S) => A s.1 ω) ⁻¹' {f} = ⋂ s : S, A s.1 ⁻¹' {f s} := by
        ext ω; simp [funext_iff]
      rw [this]
      exact MeasurableSet.iInter fun s => hA s.1 (Finset.mem_insert_of_mem s.2) (f s)
    have hB_S : ∀ g : S → κ, MeasurableSet ((fun ω (s : S) => B s.1 ω) ⁻¹' {g}) := fun g => by
      have : (fun ω (s : S) => B s.1 ω) ⁻¹' {g} = ⋂ s : S, B s.1 ⁻¹' {g s} := by
        ext ω; simp [funext_iff]
      rw [this]
      exact MeasurableSet.iInter fun s => hB s.1 (Finset.mem_insert_of_mem s.2) (g s)
    have hB_pair : ∀ p : κ × (S → κ),
        MeasurableSet ((fun ω => (B a ω, fun s : S => B s.1 ω)) ⁻¹' {p}) := fun ⟨j, g⟩ => by
      have : (fun ω => (B a ω, fun s : S => B s.1 ω)) ⁻¹' {(j, g)} =
          B a ⁻¹' {j} ∩ (fun ω (s : S) => B s.1 ω) ⁻¹' {g} := by ext ω; simp
      rw [this]; exact (hB_a j).inter (hB_S g)
    have hchain := discCondEntropy_prod_left μ hA_a hA_S hB_pair
    -- Term 1: `H(A_S | (B_a, B_S)) ≤ H(A_S | B_S)`.
    have h1 : discCondEntropy μ (fun ω (s : S) => A s.1 ω)
        (fun ω => (B a ω, fun s : S => B s.1 ω)) ≤
        discCondEntropy μ (fun ω (s : S) => A s.1 ω) (fun ω (s : S) => B s.1 ω) := by
      have hswap := discCondEntropy_congr_equiv μ (Equiv.refl (S → ι)) (Equiv.prodComm κ (S → κ))
        (fun ω (s : S) => A s.1 ω) (fun ω => (B a ω, fun s : S => B s.1 ω))
      rw [← hswap]
      exact discCondEntropy_mono_right μ hA_S hB_S hB_a
    -- Term 2: `H(A_a | (A_S, (B_a, B_S))) ≤ H(A_a | B_a)`.
    have h2 : discCondEntropy μ (A a)
        (fun ω => ((fun s : S => A s.1 ω), (B a ω, fun s : S => B s.1 ω))) ≤
        discCondEntropy μ (A a) (B a) := by
      let eSwap : (S → ι) × (κ × (S → κ)) ≃ κ × ((S → ι) × (S → κ)) :=
        { toFun := fun ⟨x, y, z⟩ => (y, (x, z))
          invFun := fun ⟨y, x, z⟩ => (x, (y, z))
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have hsw := discCondEntropy_congr_equiv μ (Equiv.refl ι) eSwap (A a)
        (fun ω => ((fun s : S => A s.1 ω), (B a ω, fun s : S => B s.1 ω)))
      rw [← hsw]
      exact discCondEntropy_mono_right μ hA_a hB_a fun ⟨f, g⟩ => by
        have : (fun ω => ((fun s : S => A s.1 ω), (fun s : S => B s.1 ω))) ⁻¹' {(f, g)} =
            (fun ω (s : S) => A s.1 ω) ⁻¹' {f} ∩ (fun ω (s : S) => B s.1 ω) ⁻¹' {g} := by
          ext ω; simp
        rw [this]; exact (hA_S f).inter (hB_S g)
    have hih := ih (fun s hs => hA s (Finset.mem_insert_of_mem hs))
      (fun s hs => hB s (Finset.mem_insert_of_mem hs))
    change discCondEntropy μ (fun ω => (A a ω, fun s : S => A s.1 ω))
        (fun ω => (B a ω, fun s : S => B s.1 ω)) ≤ _
    linarith

/-- **Fano's inequality** for finite partitions `A, B : Ω → ι`:
`H(A | B) ≤ negMulLog p + negMulLog (1 - p) + p * log |ι|` where `p = μ.real {ω | A ω ≠ B ω}`. -/
theorem fano_inequality {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A B : Ω → ι} (hA : ∀ i, MeasurableSet (A ⁻¹' {i})) (hB : ∀ j, MeasurableSet (B ⁻¹' {j})) :
    let p := μ.real {ω | A ω ≠ B ω}
    discCondEntropy μ A B ≤
      Real.negMulLog p + Real.negMulLog (1 - p) + p * Real.log (Fintype.card ι : ℝ) := by
  intro p
  let E : Ω → Bool := fun ω => decide (A ω = B ω)
  have hE_true : E ⁻¹' {true} = ⋃ i : ι, A ⁻¹' {i} ∩ B ⁻¹' {i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, E, decide_eq_true_eq, Set.mem_iUnion,
      Set.mem_inter_iff]
    exact ⟨fun h => ⟨A ω, rfl, h.symm⟩, fun ⟨i, h1, h2⟩ => h1.trans h2.symm⟩
  have hE_false : E ⁻¹' {false} = {ω | A ω ≠ B ω} := by
    ext ω; simp [E]
  have hE_meas : ∀ e : Bool, MeasurableSet (E ⁻¹' {e}) := fun e => by
    cases e
    · have : E ⁻¹' {false} = (E ⁻¹' {true})ᶜ := by ext ω; simp [E]
      rw [this, hE_true]
      exact (MeasurableSet.iUnion fun i => (hA i).inter (hB i)).compl
    · rw [hE_true]
      exact MeasurableSet.iUnion fun i => (hA i).inter (hB i)
  -- `H(A | B) ≤ H((E, A) | B) = H(E | B) + H(A | (E, B)) ≤ H(E) + H(A | (E, B))`.
  have h1 : discCondEntropy μ A B ≤ discCondEntropy μ (fun ω => (E ω, A ω)) B := by
    have hch1 := shannonEntropy_prod_eq μ hA hB
    have hEA : ∀ q : Bool × ι, MeasurableSet ((fun ω => (E ω, A ω)) ⁻¹' {q}) := fun ⟨e, i⟩ => by
      have : (fun ω => (E ω, A ω)) ⁻¹' {(e, i)} = E ⁻¹' {e} ∩ A ⁻¹' {i} := by ext ω; simp
      rw [this]; exact (hE_meas e).inter (hA i)
    have hch2 := shannonEntropy_prod_eq μ hEA hB
    have hfac : shannonEntropy μ (fun ω => (A ω, B ω)) ≤
        shannonEntropy μ (fun ω => ((E ω, A ω), B ω)) := by
      simpa [Function.comp_def] using
        shannonEntropy_le_of_comp μ (B := fun ω => ((E ω, A ω), B ω))
          (fun q => (q.1.2, q.2)) (fun ⟨⟨e, i⟩, j⟩ => by
            have : (fun ω => ((E ω, A ω), B ω)) ⁻¹' {((e, i), j)} =
                (E ⁻¹' {e} ∩ A ⁻¹' {i}) ∩ B ⁻¹' {j} := by ext ω; simp
            rw [this]; exact ((hE_meas e).inter (hA i)).inter (hB j))
    linarith
  have h2 := discCondEntropy_prod_left μ hE_meas hA hB
  have h3 := discCondEntropy_le_shannonEntropy μ hE_meas hB
  have hHE : shannonEntropy μ E = Real.negMulLog p + Real.negMulLog (1 - p) := by
    unfold shannonEntropy
    rw [Fintype.sum_bool]
    have hfalse : μ.real (E ⁻¹' {false}) = p := by rw [hE_false]
    have htrue : μ.real (E ⁻¹' {true}) = 1 - p := by
      have hcompl : E ⁻¹' {true} = (E ⁻¹' {false})ᶜ := by ext ω; simp [E]
      rw [hcompl, probReal_compl_eq_one_sub (hE_meas false), hfalse]
    rw [hfalse, htrue, add_comm]
  -- Bound `H(A | (E, B)) ≤ p * log |ι|`.
  have h4 : discCondEntropy μ A (fun ω => (E ω, B ω)) ≤ p * Real.log (Fintype.card ι : ℝ) := by
    unfold discCondEntropy
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    -- `e = true` contributes `0`.
    have htrue_zero : ∑ j : ι, μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(true, j)}) *
        ∑ i : ι, Real.negMulLog (μ.real (A ⁻¹' {i} ∩ (fun ω => (E ω, B ω)) ⁻¹' {(true, j)}) /
          μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(true, j)})) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(true, j)}) = 0
      · simp [hj]
      · have hpos : 0 < μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(true, j)}) :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hj)
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hij : i = j
        · subst hij
          have hint : A ⁻¹' {i} ∩ (fun ω => (E ω, B ω)) ⁻¹' {(true, i)} =
              (fun ω => (E ω, B ω)) ⁻¹' {(true, i)} := by
            ext ω; simp [E]; intro h1 h2; rw [h1, h2]
          rw [hint, div_self hpos.ne', Real.negMulLog_one]
        · have hint : A ⁻¹' {i} ∩ (fun ω => (E ω, B ω)) ⁻¹' {(true, j)} = ∅ := by
            ext ω; simp [E]; intro h1 h2 h3; rw [h1, h3] at h2; exact hij h2
          rw [hint, measureReal_empty, zero_div, Real.negMulLog_zero]
    rw [htrue_zero, zero_add]
    -- For `e = false`, each inner sum is `≤ log |ι|`.
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
    have hinner : ∀ j : ι,
        μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(false, j)}) *
          ∑ i : ι, Real.negMulLog (μ.real (A ⁻¹' {i} ∩ (fun ω => (E ω, B ω)) ⁻¹' {(false, j)}) /
            μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(false, j)})) ≤
        μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(false, j)}) * Real.log (Fintype.card ι : ℝ) := by
      intro j
      set pj := μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(false, j)})
      by_cases hpj : pj = 0
      · simp [hpj]
      · have hpj_pos : 0 < pj := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpj)
        refine mul_le_mul_of_nonneg_left ?_ hpj_pos.le
        have hsum1 : ∑ i : ι, μ.real (A ⁻¹' {i} ∩ (fun ω => (E ω, B ω)) ⁻¹' {(false, j)}) / pj = 1 := by
          rw [← Finset.sum_div]
          have hmeas : MeasurableSet ((fun ω => (E ω, B ω)) ⁻¹' {(false, j)}) := by
            have : (fun ω => (E ω, B ω)) ⁻¹' {(false, j)} = E ⁻¹' {false} ∩ B ⁻¹' {j} := by
              ext ω; simp
            rw [this]; exact (hE_meas false).inter (hB j)
          rw [measureReal_preimage_sum μ hA hmeas, div_self hpj_pos.ne']
        have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
          (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
          (p := fun i : ι => μ.real (A ⁻¹' {i} ∩ (fun ω => (E ω, B ω)) ⁻¹' {(false, j)}) / pj)
          (fun _ _ => by positivity)
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
          (fun i _ => div_nonneg measureReal_nonneg hpj_pos.le)
        simp only [smul_eq_mul, ← Finset.mul_sum, hsum1, mul_one] at hjensen
        have hrhs : Real.negMulLog ((Fintype.card ι : ℝ)⁻¹) =
            (Fintype.card ι : ℝ)⁻¹ * Real.log (Fintype.card ι : ℝ) := by
          rw [Real.negMulLog, Real.log_inv]; ring
        rw [hrhs] at hjensen
        have hmul := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul,
            ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul
        exact hmul
    calc
      ∑ j : ι, μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(false, j)}) *
          ∑ i : ι, Real.negMulLog (μ.real (A ⁻¹' {i} ∩ (fun ω => (E ω, B ω)) ⁻¹' {(false, j)}) /
            μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(false, j)}))
          ≤ ∑ j : ι, μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(false, j)}) *
              Real.log (Fintype.card ι : ℝ) := Finset.sum_le_sum fun j _ => hinner j
      _ = (∑ j : ι, μ.real ((fun ω => (E ω, B ω)) ⁻¹' {(false, j)})) *
            Real.log (Fintype.card ι : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = p * Real.log (Fintype.card ι : ℝ) := by
            congr 1
            have h1 := measureReal_preimage_sum μ hB (hE_meas false)
            dsimp only [p]
            rw [← hE_false, ← h1]
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1; ext ω; simp [and_comm]
  have h2' : discCondEntropy μ (fun ω => (E ω, A ω)) B =
      discCondEntropy μ E B + discCondEntropy μ A (fun ω => (E ω, B ω)) := by
    have hswap1 := discCondEntropy_congr_equiv μ (Equiv.prodComm Bool ι) (Equiv.refl ι)
      (fun ω => (E ω, A ω)) B
    have hswap2 := discCondEntropy_congr_equiv μ (Equiv.refl ι) (Equiv.prodComm Bool ι)
      A (fun ω => (E ω, B ω))
    have hch := discCondEntropy_prod_left μ hA hE_meas hB
    -- `H((A, E) | B) = H(E | B) + H(A | (E, B))` directly!
    simpa [Function.comp_def, Equiv.prodComm] using hswap1.symm.trans hch
  linarith

/-! ### 6. Gaussian Mutual Information Data-Processing Bound -/

/-- Tangent-line inequality `x * log c + (x - c) ≤ x * log x` for `x ≥ 0` and `c > 0`. -/
private lemma mul_log_tangent_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    x * Real.log c + (x - c) ≤ x * Real.log x := by
  by_cases hx0 : x = 0
  · subst hx0; simp; linarith
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have h1 := Real.self_sub_one_le_mul_log (div_nonneg hx hc.le)
    rw [Real.log_div hx_pos.ne' hc.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    have hL : c * (x / c - 1) = x - c := by field_simp [hc.ne']
    have hR : c * (x / c * (Real.log x - Real.log c)) = x * Real.log x - x * Real.log c := by
      field_simp [hc.ne']
    rw [hL, hR] at h2
    linarith

/-- Second moment of 1D centered Gaussian `N(0, v)` equals `v`. -/
private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_sub (IsGaussian.memLp_two_id (μ := gaussianReal 0 v))] at hvar
  change (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) - (∫ x : ℝ, x ∂gaussianReal 0 v) ^ 2 = (v : ℝ) at hvar
  rw [integral_id_gaussianReal] at hvar
  linarith

private lemma gaussian_1d_kl_pt {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) (p : ℝ × ℝ) :
    Real.log (gaussianPDFReal p.1 (Real.toNNReal ε) (p.1 + Real.sqrt ε * p.2) /
      gaussianPDFReal 0 (Real.toNNReal (lam + ε)) (p.1 + Real.sqrt ε * p.2)) =
    (1 / 2 : ℝ) * Real.log (1 + ε⁻¹ * lam) - (1 / 2 : ℝ) * p.2 ^ 2 +
      (p.1 + Real.sqrt ε * p.2) ^ 2 / (2 * (lam + ε)) := by
  unfold gaussianPDFReal
  rw [Real.coe_toNNReal ε hε.le, Real.coe_toNNReal (lam + ε) (by linarith)]
  simp only [sub_zero, add_sub_cancel_left]
  have hsqrt_E : 0 < (√(2 * Real.pi * ε))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hsqrt_V : 0 < (√(2 * Real.pi * (lam + ε)))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hnum_pos : 0 < (√(2 * Real.pi * ε))⁻¹ * Real.exp (-(Real.sqrt ε * p.2) ^ 2 / (2 * ε)) :=
    mul_pos hsqrt_E (Real.exp_pos _)
  have hden_pos : 0 < (√(2 * Real.pi * (lam + ε)))⁻¹ *
      Real.exp (-(p.1 + Real.sqrt ε * p.2) ^ 2 / (2 * (lam + ε))) :=
    mul_pos hsqrt_V (Real.exp_pos _)
  rw [Real.log_div hnum_pos.ne' hden_pos.ne',
      Real.log_mul hsqrt_E.ne' (Real.exp_pos _).ne',
      Real.log_mul hsqrt_V.ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_inv, Real.log_sqrt (by positivity),
      Real.log_sqrt (by positivity), Real.log_exp, Real.log_exp]
  have hratio : Real.log (2 * Real.pi * (lam + ε)) - Real.log (2 * Real.pi * ε) =
      Real.log (1 + ε⁻¹ * lam) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero, hε.ne']; ring
  have hsq : (Real.sqrt ε * p.2) ^ 2 / (2 * ε) = (1 / 2 : ℝ) * p.2 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne']
  rw [neg_div, hsq, neg_div]
  linarith

private lemma gaussian_1d_kl_integrable {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ =>
      Real.log (gaussianPDFReal p.1 (Real.toNNReal ε) (p.1 + Real.sqrt ε * p.2) /
        gaussianPDFReal 0 (Real.toNNReal (lam + ε)) (p.1 + Real.sqrt ε * p.2)))
      ((gaussianReal 0 (Real.toNNReal lam)).prod (gaussianReal 0 1)) := by
  simp_rw [gaussian_1d_kl_pt hlam hε]
  have hU_m2 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 (Real.toNNReal lam)) :=
    IsGaussian.memLp_two_id
  have hZ_m2 : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
  have hU_int : Integrable (fun x : ℝ => x) (gaussianReal 0 (Real.toNNReal lam)) :=
    IsGaussian.integrable_id
  have hZ_int : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := IsGaussian.integrable_id
  have hsq_exp : ∀ p : ℝ × ℝ,
      (p.1 + Real.sqrt ε * p.2) ^ 2 / (2 * (lam + ε)) =
      (p.1 ^ 2 + 2 * Real.sqrt ε * (p.1 * p.2) + ε * p.2 ^ 2) / (2 * (lam + ε)) := fun p => by
    have := Real.sq_sqrt hε.le; ring_nf; rw [this]; ring
  have hI3 : Integrable (fun p : ℝ × ℝ => (p.1 + Real.sqrt ε * p.2) ^ 2 / (2 * (lam + ε)))
      ((gaussianReal 0 (Real.toNNReal lam)).prod (gaussianReal 0 1)) := by
    simp_rw [hsq_exp]
    exact (((hU_m2.integrable_sq.comp_fst (gaussianReal 0 1)).add
      ((hU_int.mul_prod hZ_int).const_mul _)).add
      ((hZ_m2.integrable_sq.comp_snd (gaussianReal 0 (Real.toNNReal lam))).const_mul _)).div_const _
  exact ((integrable_const _).sub
    ((hZ_m2.integrable_sq.comp_snd (gaussianReal 0 (Real.toNNReal lam))).const_mul (1 / 2))).add hI3

/-- 1D Gaussian KL divergence between `N(u, ε)` and `N(0, lam + ε)` integrated over `u ~ N(0, lam)`
equals `(1 / 2) * log (1 + ε⁻¹ * lam)`. -/
private lemma gaussian_1d_kl_integral {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) :
    ∫ p : ℝ × ℝ,
      Real.log (gaussianPDFReal p.1 (Real.toNNReal ε) (p.1 + Real.sqrt ε * p.2) /
        gaussianPDFReal 0 (Real.toNNReal (lam + ε)) (p.1 + Real.sqrt ε * p.2))
      ∂((gaussianReal 0 (Real.toNNReal lam)).prod (gaussianReal 0 1)) =
    (1 / 2 : ℝ) * Real.log (1 + ε⁻¹ * lam) := by
  have hvV_pos : 0 < lam + ε := by linarith
  simp_rw [gaussian_1d_kl_pt hlam hε]
  let μU := gaussianReal 0 (Real.toNNReal lam)
  let μZ := gaussianReal 0 1
  have hU_m2 : MemLp (fun x : ℝ => x) 2 μU := IsGaussian.memLp_two_id
  have hZ_m2 : MemLp (fun z : ℝ => z) 2 μZ := IsGaussian.memLp_two_id
  have hU_int : Integrable (fun x : ℝ => x) μU := IsGaussian.integrable_id
  have hZ_int : Integrable (fun z : ℝ => z) μZ := IsGaussian.integrable_id
  have hU_sq : Integrable (fun x : ℝ => x ^ 2) μU := hU_m2.integrable_sq
  have hZ_sq : Integrable (fun z : ℝ => z ^ 2) μZ := hZ_m2.integrable_sq
  have hI1 : Integrable (fun _ : ℝ × ℝ => (1 / 2 : ℝ) * Real.log (1 + ε⁻¹ * lam)) (μU.prod μZ) :=
    integrable_const _
  have hI2 : Integrable (fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.2 ^ 2) (μU.prod μZ) :=
    (hZ_sq.comp_snd μU).const_mul (1 / 2)
  have hI12 : Integrable (fun p : ℝ × ℝ =>
      (1 / 2 : ℝ) * Real.log (1 + ε⁻¹ * lam) - (1 / 2 : ℝ) * p.2 ^ 2) (μU.prod μZ) := hI1.sub hI2
  have hI3_u : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (μU.prod μZ) := hU_sq.comp_fst μZ
  have hI3_z : Integrable (fun p : ℝ × ℝ => ε * p.2 ^ 2) (μU.prod μZ) :=
    (hZ_sq.comp_snd μU).const_mul ε
  have hI3_uz : Integrable (fun p : ℝ × ℝ => 2 * Real.sqrt ε * (p.1 * p.2)) (μU.prod μZ) :=
    (hU_int.mul_prod hZ_int).const_mul (2 * Real.sqrt ε)
  have hI3_12 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 + 2 * Real.sqrt ε * (p.1 * p.2))
      (μU.prod μZ) := hI3_u.add hI3_uz
  have hsq_exp : ∀ p : ℝ × ℝ,
      (p.1 + Real.sqrt ε * p.2) ^ 2 / (2 * (lam + ε)) =
      (p.1 ^ 2 + 2 * Real.sqrt ε * (p.1 * p.2) + ε * p.2 ^ 2) / (2 * (lam + ε)) := fun p => by
    have := Real.sq_sqrt hε.le
    ring_nf; rw [this]; ring
  have hI3 : Integrable (fun p : ℝ × ℝ => (p.1 + Real.sqrt ε * p.2) ^ 2 / (2 * (lam + ε)))
      (μU.prod μZ) := by
    simp_rw [hsq_exp]
    exact (hI3_12.add hI3_z).div_const _
  rw [integral_add hI12 hI3, integral_sub hI1 hI2]
  have hval1 : ∫ _ : ℝ × ℝ, (1 / 2 : ℝ) * Real.log (1 + ε⁻¹ * lam) ∂(μU.prod μZ) =
      (1 / 2 : ℝ) * Real.log (1 + ε⁻¹ * lam) := by simp [μU, μZ]
  have hval2 : ∫ p : ℝ × ℝ, (1 / 2 : ℝ) * p.2 ^ 2 ∂(μU.prod μZ) = 1 / 2 := by
    rw [integral_const_mul, integral_prod _ (hZ_sq.comp_snd μU)]
    simp [μU, μZ, integral_sq_gaussianReal_zero]
  have hval3 : ∫ p : ℝ × ℝ, (p.1 + Real.sqrt ε * p.2) ^ 2 / (2 * (lam + ε)) ∂(μU.prod μZ) = 1 / 2 := by
    simp_rw [hsq_exp]
    rw [integral_div, integral_add hI3_12 hI3_z, integral_add hI3_u hI3_uz]
    have hvu : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(μU.prod μZ) = lam := by
      rw [integral_prod _ hI3_u]
      simp [μU, μZ, integral_sq_gaussianReal_zero, Real.coe_toNNReal lam hlam]
    have hvz : ∫ p : ℝ × ℝ, ε * p.2 ^ 2 ∂(μU.prod μZ) = ε := by
      rw [integral_const_mul, integral_prod _ (hZ_sq.comp_snd μU)]
      simp [μU, μZ, integral_sq_gaussianReal_zero]
    have hvuz : ∫ p : ℝ × ℝ, 2 * Real.sqrt ε * (p.1 * p.2) ∂(μU.prod μZ) = 0 := by
      rw [integral_const_mul]
      have hmul : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(μU.prod μZ) =
          (∫ x : ℝ, x ∂μU) * (∫ z : ℝ, z ∂μZ) := integral_prod_mul (fun x => x) (fun z => z)
      rw [hmul, integral_id_gaussianReal, integral_id_gaussianReal]
      simp
    rw [hvu, hvz, hvuz]
    field_simp [hvV_pos.ne']
    ring
  rw [hval1, hval2, hval3]
  ring

/-- **Gaussian mutual information data-processing inequality** (in diagonalized product form):
for `lam : m → ℝ` with `lam i ≥ 0`, `ε > 0`, `U ~ ∏_i N(0, lam i)`, independent `Z ~ ∏_i N(0, 1)`,
and ANY finite measurable partitions `A : (m → ℝ) → ι` and `B : (m → ℝ) → κ`:
`discMutualInfo (μ_U.prod μ_Z) (fun p => A p.1) (fun p => B (p.1 + √ε • p.2)) ≤ (1 / 2) * ∑ i, log (1 + ε⁻¹ * lam i)`. -/
theorem discMutualInfo_diagGaussian_le {m ι κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [Fintype κ] (lam : m → ℝ) (hlam : ∀ i, 0 ≤ lam i) {ε : ℝ} (hε : 0 < ε)
    {A : (m → ℝ) → ι} {B : (m → ℝ) → κ}
    (hA : ∀ i, MeasurableSet (A ⁻¹' {i})) (hB : ∀ j, MeasurableSet (B ⁻¹' {j})) :
    let μU : Measure (m → ℝ) := Measure.pi (fun i : m => gaussianReal 0 (Real.toNNReal (lam i)))
    let μZ : Measure (m → ℝ) := Measure.pi (fun _ : m => gaussianReal 0 1)
    discMutualInfo (μU.prod μZ) (fun p => A p.1) (fun p => B (p.1 + Real.sqrt ε • p.2)) ≤
      (1 / 2 : ℝ) * ∑ i : m, Real.log (1 + ε⁻¹ * lam i) := by
  intro μU μZ
  let vE : ℝ≥0 := Real.toNNReal ε
  have hvE_ne : vE ≠ 0 := by
    intro h; have : ε = 0 := by simpa [vE, Real.coe_toNNReal ε hε.le] using congrArg NNReal.toReal h
    linarith
  let vV : m → ℝ≥0 := fun i => Real.toNNReal (lam i + ε)
  have hvV_ne : ∀ i, vV i ≠ 0 := fun i h => by
    have : lam i + ε = 0 := by
      simpa [vV, Real.coe_toNNReal (lam i + ε) (by linarith [hlam i])] using congrArg NNReal.toReal h
    linarith [hlam i]
  let μV : Measure (m → ℝ) := Measure.pi (fun i : m => gaussianReal 0 (vV i))
  let Φ : (m → ℝ) × (m → ℝ) → (m → ℝ) × (m → ℝ) := fun p => (p.1, p.1 + Real.sqrt ε • p.2)
  have hΦ_meas : Measurable Φ := by fun_prop
  let γ := (μU.prod μZ).map Φ
  let π := μU.prod μV
  have : IsProbabilityMeasure γ :=
    ⟨by unfold γ; rw [Measure.map_apply hΦ_meas MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure π := Measure.prod.instIsProbabilityMeasure μU μV
  -- Explicit Radon–Nikodym density `ρ(u, v) = ∏_i (gaussianPDFReal (u i) ε (v i) / gaussianPDFReal 0 (lam i + ε) (v i))`.
  let ρ : (m → ℝ) × (m → ℝ) → ℝ := fun p =>
    ∏ i : m, (gaussianPDFReal (p.1 i) vE (p.2 i) / gaussianPDFReal 0 (vV i) (p.2 i))
  have hρ_pos : ∀ p, 0 < ρ p := fun p =>
    Finset.prod_pos fun i _ => div_pos (gaussianPDFReal_pos _ _ _ hvE_ne)
      (gaussianPDFReal_pos _ _ _ (hvV_ne i))
  have hρ_meas : Measurable ρ := by
    unfold ρ
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    have hm1 : Measurable (fun p : (m → ℝ) × (m → ℝ) => gaussianPDFReal (p.1 i) vE (p.2 i)) := by
      simp_rw [gaussianPDFReal_def]
      fun_prop
    have hm2 : Measurable (fun p : (m → ℝ) × (m → ℝ) => gaussianPDFReal 0 (vV i) (p.2 i)) :=
      (measurable_gaussianPDFReal 0 (vV i)).comp ((measurable_pi_apply i).comp measurable_snd)
    exact hm1.div hm2
  -- Key identity: `γ = π.withDensity (ENNReal.ofReal ∘ ρ)`!
  have hγ_eq : γ = π.withDensity (fun p => ENNReal.ofReal (ρ p)) := by
    ext S hS
    rw [Measure.map_apply hΦ_meas hS, withDensity_apply _ hS,
        Measure.prod_apply (hΦ_meas hS), ← lintegral_indicator hS]
    change ∫⁻ u, μZ (Prod.mk u ⁻¹' Φ ⁻¹' S) ∂μU =
      ∫⁻ p, S.indicator (fun p => ENNReal.ofReal (ρ p)) p ∂(μU.prod μV)
    rw [lintegral_prod (fun p => S.indicator (fun p => ENNReal.ofReal (ρ p)) p)
      ((ENNReal.measurable_ofReal.comp hρ_meas).indicator hS).aemeasurable]
    refine lintegral_congr fun u => ?_
    -- For fixed `u`, `μZ.map (fun z => u + √ε • z) = Measure.pi (fun i => gaussianReal (u i) vE)`.
    have hshift_eq : μZ.map (fun z : m → ℝ => u + Real.sqrt ε • z) =
        Measure.pi (fun i : m => gaussianReal (u i) vE) := by
      have hcoord : (fun z : m → ℝ => u + Real.sqrt ε • z) =
          fun z i => u i + Real.sqrt ε * z i := by ext z i; simp
      have hmp := Measure.pi_map_pi (μ := fun _ : m => gaussianReal 0 1)
        (f := fun i (x : ℝ) => u i + Real.sqrt ε * x) (fun i => by fun_prop)
      rw [hcoord, hmp]
      congr 1; funext i
      have h1 : (fun x : ℝ => u i + Real.sqrt ε * x) = (fun y => y + u i) ∘ (fun x => Real.sqrt ε * x) :=
        funext fun x => by simp [add_comm]
      rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
          gaussianReal_map_const_mul, gaussianReal_map_add_const]
      congr 1
      · simp
      · ext; simp [vE, Real.coe_toNNReal ε hε.le, Real.sq_sqrt hε.le]
    have hSu : MeasurableSet (Prod.mk u ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
    have hLHS : μZ {z | (u, u + Real.sqrt ε • z) ∈ S} =
        (Measure.pi (fun i : m => gaussianReal (u i) vE)) (Prod.mk u ⁻¹' S) := by
      rw [← hshift_eq, Measure.map_apply (by fun_prop) hSu]
      rfl
    change μZ {z | (u, u + Real.sqrt ε • z) ∈ S} = _
    rw [hLHS]
    -- Both `Measure.pi (gaussianReal (u i) vE)` and `μV` are `volume.withDensity` of products of `gaussianPDF`!
    have hpi_dens : ∀ (a : m → ℝ) (v : m → ℝ≥0) (hv : ∀ i, v i ≠ 0),
        Measure.pi (fun i : m => gaussianReal (a i) (v i)) =
          (volume : Measure (m → ℝ)).withDensity
            (fun x => ENNReal.ofReal (∏ i : m, gaussianPDFReal (a i) (v i) (x i))) := by
      intro a v hv
      have h1 : ∀ i : m, gaussianReal (a i) (v i) =
          volume.withDensity (fun t => ENNReal.ofReal (gaussianPDFReal (a i) (v i) t)) :=
        fun i => gaussianReal_of_var_ne_zero (a i) (hv i)
      simp_rw [h1]
      have hpi_wd : Measure.pi (fun i : m =>
          (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (gaussianPDFReal (a i) (v i) t))) =
          (Measure.pi (fun _ : m => (volume : Measure ℝ))).withDensity
            (fun x => ∏ i : m, ENNReal.ofReal (gaussianPDFReal (a i) (v i) (x i))) := by
        refine Measure.pi_eq fun s hs => ?_
        rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
            ← lintegral_indicator (MeasurableSet.univ_pi hs)]
        have hind : ∀ x : m → ℝ,
            (Set.univ.pi s).indicator
              (fun x => ∏ i : m, ENNReal.ofReal (gaussianPDFReal (a i) (v i) (x i))) x =
            ENNReal.ofReal (∏ i : m, (s i).indicator (fun t => gaussianPDFReal (a i) (v i) t) (x i)) := by
          intro x
          rw [ENNReal.ofReal_prod_of_nonneg fun i _ =>
            Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _]
          by_cases hx : x ∈ Set.univ.pi s
          · rw [Set.indicator_of_mem hx]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
          · rw [Set.indicator_of_notMem hx]
            simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
            rcases hx with ⟨i₀, hi₀⟩
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [Set.indicator_of_notMem hi₀]; simp)
        simp_rw [hind]
        have hint_i : ∀ i : m, Integrable ((s i).indicator (fun t => gaussianPDFReal (a i) (v i) t))
            (volume : Measure ℝ) :=
          fun i => (integrable_gaussianPDFReal (a i) (v i)).indicator (hs i)
        have hint_prod : Integrable
            (fun x : m → ℝ => ∏ i : m, (s i).indicator (fun t => gaussianPDFReal (a i) (v i) t) (x i))
            (Measure.pi fun _ : m => (volume : Measure ℝ)) :=
          Integrable.fintype_prod hint_i
        rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
          (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ =>
            Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _),
          integral_fintype_prod_eq_prod,
          ENNReal.ofReal_prod_of_nonneg fun i _ =>
            integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
            ofReal_integral_eq_lintegral_ofReal (hint_i i)
              (Filter.Eventually.of_forall fun _ =>
                Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _)]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ s i
        · simp [Set.indicator_of_mem ht]
        · simp [Set.indicator_of_notMem ht]
      rw [hpi_wd]
      congr 1; funext x
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
    rw [hpi_dens u (fun _ => vE) (fun _ => hvE_ne),
        withDensity_apply _ hSu, ← lintegral_indicator hSu]
    change _ = ∫⁻ v : m → ℝ, S.indicator (fun p => ENNReal.ofReal (ρ p)) (u, v) ∂μV
    have hμV_eq : μV = (volume : Measure (m → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : m, gaussianPDFReal 0 (vV i) (x i))) :=
      hpi_dens (fun _ => 0) vV hvV_ne
    rw [hμV_eq, lintegral_withDensity_eq_lintegral_mul]
    · refine lintegral_congr fun v => ?_
      change (Prod.mk u ⁻¹' S).indicator (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal (u i) vE (x i))) v =
        ENNReal.ofReal (∏ i, gaussianPDFReal 0 (vV i) (v i)) *
          S.indicator (fun p => ENNReal.ofReal (ρ p)) (u, v)
      by_cases hv : (u, v) ∈ S
      · have hv' : v ∈ Prod.mk u ⁻¹' S := hv
        rw [Set.indicator_of_mem hv', Set.indicator_of_mem hv,
            ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)]
        congr 1
        simp only [ρ, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hpos := gaussianPDFReal_pos 0 (vV i) (v i) (hvV_ne i)
        field_simp [hpos.ne']
      · have hv' : v ∉ Prod.mk u ⁻¹' S := hv
        rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv, mul_zero]
    · exact ENNReal.measurable_ofReal.comp
        (Finset.measurable_prod Finset.univ fun i _ =>
          (measurable_gaussianPDFReal 0 (vV i)).comp (measurable_pi_apply i))
    · exact ((ENNReal.measurable_ofReal.comp hρ_meas).indicator hS).comp
        (measurable_const.prodMk measurable_id)
  -- Marginal of `γ` on the second coordinate is `μV`!
  have hγ_snd : γ.map Prod.snd = μV := by
    have h1 : (μU.prod μZ).map (fun p : (m → ℝ) × (m → ℝ) => p.1 + Real.sqrt ε • p.2) = μV := by
      -- Compare `charFun` on `EuclideanSpace ℝ m`!
      have htoLp : ((μU.prod μZ).map (fun p : (m → ℝ) × (m → ℝ) => p.1 + Real.sqrt ε • p.2)).map
          (MeasurableEquiv.toLp 2 (m → ℝ)) = μV.map (MeasurableEquiv.toLp 2 (m → ℝ)) := by
        have : IsProbabilityMeasure (((μU.prod μZ).map
            (fun p : (m → ℝ) × (m → ℝ) => p.1 + Real.sqrt ε • p.2)).map
            (MeasurableEquiv.toLp 2 (m → ℝ))) :=
          ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
                  Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
        have : IsProbabilityMeasure (μV.map (MeasurableEquiv.toLp 2 (m → ℝ))) :=
          ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
        apply Measure.ext_of_charFun
        funext t
        rw [MeasurableEquiv.coe_toLp, charFun_pi,
            ← MeasurableEquiv.coe_toLp (p := 2) (X := m → ℝ),
            Measure.map_map (by fun_prop) (by fun_prop)]
        rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
        simp only [Function.comp_apply]
        have hsplit : ∀ p : (m → ℝ) × (m → ℝ),
            Complex.exp ((⟪(MeasurableEquiv.toLp 2 (m → ℝ)) (p.1 + Real.sqrt ε • p.2), t⟫ : ℝ) * Complex.I) =
            (∏ i : m, Complex.exp (((t i * p.1 i : ℝ) : ℂ) * Complex.I)) *
            (∏ i : m, Complex.exp ((((Real.sqrt ε * t i) * p.2 i : ℝ) : ℂ) * Complex.I)) := by
          intro p
          rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
          congr 1
          have hinner : ⟪(MeasurableEquiv.toLp 2 (m → ℝ)) (p.1 + Real.sqrt ε • p.2), t⟫ =
              ∑ i : m, (t i * p.1 i + (Real.sqrt ε * t i) * p.2 i) := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [RCLike.inner_apply, conj_trivial, MeasurableEquiv.coe_toLp,
              PiLp.toLp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [hinner]
          push_cast
          rw [Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.sum_mul]
        simp_rw [hsplit]
        have hpm := integral_prod_mul (μ := μU) (ν := μZ)
          (fun u : m → ℝ => ∏ i : m, Complex.exp (((t i * u i : ℝ) : ℂ) * Complex.I))
          (fun z : m → ℝ => ∏ i : m, Complex.exp ((((Real.sqrt ε * t i) * z i : ℝ) : ℂ) * Complex.I))
        rw [hpm]
        have hfU := integral_fintype_prod_eq_prod
          (μ := fun i : m => gaussianReal 0 (lam i).toNNReal)
          (f := fun i (x : ℝ) => Complex.exp (((t.ofLp i * x : ℝ) : ℂ) * Complex.I))
        have hfZ := integral_fintype_prod_eq_prod
          (μ := fun _ : m => gaussianReal 0 1)
          (f := fun i (y : ℝ) => Complex.exp ((((Real.sqrt ε * t.ofLp i) * y : ℝ) : ℂ) * Complex.I))
        dsimp only [μU, μZ]
        rw [hfU, hfZ, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hc1 : ∫ x : ℝ, Complex.exp (((t i * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 (Real.toNNReal (lam i)) =
            charFun (gaussianReal 0 (Real.toNNReal (lam i))) (t i) := by
          rw [charFun_apply_real]; congr 1; ext x; congr 1; push_cast; ring
        have hc2 : ∫ x : ℝ, Complex.exp ((((Real.sqrt ε * t i) * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
            charFun (gaussianReal 0 1) (Real.sqrt ε * t i) := by
          rw [charFun_apply_real]; congr 1; ext x; congr 1; push_cast; ring
        rw [hc1, hc2, charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal,
            ← Complex.exp_add]
        congr 1
        simp only [vV, Real.coe_toNNReal (lam i) (hlam i),
          Real.coe_toNNReal (lam i + ε) (by linarith [hlam i]),
          NNReal.coe_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
        push_cast
        have hsq' : ((Real.sqrt ε : ℂ) * (t i : ℂ)) ^ 2 = (ε : ℂ) * (t i : ℂ) ^ 2 := by
          rw [mul_pow]; norm_cast; rw [Real.sq_sqrt hε.le]
        rw [hsq']
        ring
      have hback := congrArg (Measure.map (MeasurableEquiv.toLp 2 (m → ℝ)).symm) htoLp
      rw [Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)] at hback
      have hid : ((MeasurableEquiv.toLp 2 (m → ℝ)).symm ∘ MeasurableEquiv.toLp 2 (m → ℝ)) = id := by
        ext x; simp
      rw [hid, Function.id_comp] at hback
      rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id] at hback
      exact hback
    rw [← h1, Measure.map_map measurable_snd hΦ_meas]
    rfl
  -- Integrability and value of `∫ ρ * log ρ ∂π = ∫ log ρ ∂γ = (1 / 2) * ∑ i, log (1 + ε⁻¹ * lam i)`.
  have hcoord_int : ∀ i : m, Integrable (fun p : (m → ℝ) × (m → ℝ) =>
      Real.log (gaussianPDFReal (p.1 i) vE (p.1 i + Real.sqrt ε * p.2 i) /
        gaussianPDFReal 0 (vV i) (p.1 i + Real.sqrt ε * p.2 i))) (μU.prod μZ) := by
    intro i
    let proj_i : (m → ℝ) × (m → ℝ) → ℝ × ℝ := Prod.map (fun x => x i) (fun z => z i)
    have hproj_law : (μU.prod μZ).map proj_i =
        (gaussianReal 0 (Real.toNNReal (lam i))).prod (gaussianReal 0 1) := by
      have hU_i : μU.map (fun x : m → ℝ => x i) = gaussianReal 0 (Real.toNNReal (lam i)) :=
        (measurePreserving_eval (fun k : m => gaussianReal 0 (Real.toNNReal (lam k))) i).map_eq
      have hZ_i : μZ.map (fun z : m → ℝ => z i) = gaussianReal 0 1 :=
        (measurePreserving_eval (fun _ : m => gaussianReal 0 1) i).map_eq
      rw [← hU_i, ← hZ_i, ← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i)]
    have hf_int : Integrable (fun p : ℝ × ℝ =>
        Real.log (gaussianPDFReal p.1 vE (p.1 + Real.sqrt ε * p.2) /
          gaussianPDFReal 0 (vV i) (p.1 + Real.sqrt ε * p.2)))
        ((gaussianReal 0 (Real.toNNReal (lam i))).prod (gaussianReal 0 1)) :=
      gaussian_1d_kl_integrable (hlam i) hε
    rw [← hproj_law] at hf_int
    exact hf_int.comp_measurable ((measurable_pi_apply i).prodMap (measurable_pi_apply i))
  have hlog_int_γ : Integrable (fun p => Real.log (ρ p)) γ := by
    have hpull : Integrable (fun p => Real.log (ρ (Φ p))) (μU.prod μZ) := by
      have hlog_eq : ∀ p : (m → ℝ) × (m → ℝ),
          Real.log (ρ (Φ p)) = ∑ i : m,
            Real.log (gaussianPDFReal (p.1 i) vE (p.1 i + Real.sqrt ε * p.2 i) /
              gaussianPDFReal 0 (vV i) (p.1 i + Real.sqrt ε * p.2 i)) := by
        intro p
        simp only [ρ, Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact Real.log_prod fun i _ =>
          (div_pos (gaussianPDFReal_pos _ _ _ hvE_ne) (gaussianPDFReal_pos _ _ _ (hvV_ne i))).ne'
      simp_rw [hlog_eq]
      exact integrable_finset_sum_p3 Finset.univ _ fun i _ => hcoord_int i
    exact (integrable_map_measure (Real.measurable_log.comp hρ_meas).aestronglyMeasurable
      hΦ_meas.aemeasurable).mpr hpull
  have hρ_enn : Measurable (fun p => ENNReal.ofReal (ρ p)) := ENNReal.measurable_ofReal.comp hρ_meas
  have hlog_meas : Measurable (fun p => Real.log (ρ p)) := Real.measurable_log.comp hρ_meas
  have hρlog_int_π : Integrable (fun p => ρ p * Real.log (ρ p)) π := by
    have h1 : Integrable (fun p => (ENNReal.ofReal (ρ p)).toReal • Real.log (ρ p)) π := by
      rw [← integrable_withDensity_iff_integrable_smul₀' hρ_enn.aemeasurable
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← hγ_eq]
      exact hlog_int_γ
    simpa [ENNReal.toReal_ofReal (hρ_pos _).le, smul_eq_mul] using h1
  have hρ_int_π : Integrable ρ π := by
    have h1 : Integrable (fun p => (ENNReal.ofReal (ρ p)).toReal • (1 : ℝ)) π := by
      rw [← integrable_withDensity_iff_integrable_smul₀' hρ_enn.aemeasurable
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← hγ_eq]
      exact integrable_const 1
    simpa [ENNReal.toReal_ofReal (hρ_pos _).le, smul_eq_mul] using h1
  have hKL_val : ∫ p, ρ p * Real.log (ρ p) ∂π = (1 / 2 : ℝ) * ∑ i : m, Real.log (1 + ε⁻¹ * lam i) := by
    have h1 : ∫ p, ρ p * Real.log (ρ p) ∂π = ∫ p, Real.log (ρ p) ∂γ := by
      rw [hγ_eq, integral_withDensity_eq_integral_toReal_smul hρ_enn
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp [ENNReal.toReal_ofReal (hρ_pos p).le]
    rw [h1]
    change ∫ p, Real.log (ρ p) ∂((μU.prod μZ).map Φ) = _
    rw [integral_map hΦ_meas.aemeasurable hlog_meas.aestronglyMeasurable]
    have hlog_eq : ∀ p : (m → ℝ) × (m → ℝ),
        Real.log (ρ (Φ p)) = ∑ i : m,
          Real.log (gaussianPDFReal (p.1 i) vE (p.1 i + Real.sqrt ε * p.2 i) /
            gaussianPDFReal 0 (vV i) (p.1 i + Real.sqrt ε * p.2 i)) := by
      intro p
      simp only [ρ, Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact Real.log_prod fun i _ =>
        (div_pos (gaussianPDFReal_pos _ _ _ hvE_ne) (gaussianPDFReal_pos _ _ _ (hvV_ne i))).ne'
    simp_rw [hlog_eq]
    rw [integral_finset_sum_p3, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      let proj_i : (m → ℝ) × (m → ℝ) → ℝ × ℝ := Prod.map (fun x => x i) (fun z => z i)
      have hproj_law : (μU.prod μZ).map proj_i =
          (gaussianReal 0 (Real.toNNReal (lam i))).prod (gaussianReal 0 1) := by
        have hU_i : μU.map (fun x : m → ℝ => x i) = gaussianReal 0 (Real.toNNReal (lam i)) :=
          (measurePreserving_eval (fun k : m => gaussianReal 0 (Real.toNNReal (lam k))) i).map_eq
        have hZ_i : μZ.map (fun z : m → ℝ => z i) = gaussianReal 0 1 :=
          (measurePreserving_eval (fun _ : m => gaussianReal 0 1) i).map_eq
        rw [← hU_i, ← hZ_i, ← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i)]
      have hpush : ∫ p : (m → ℝ) × (m → ℝ),
          Real.log (gaussianPDFReal (p.1 i) vE (p.1 i + Real.sqrt ε * p.2 i) /
            gaussianPDFReal 0 (vV i) (p.1 i + Real.sqrt ε * p.2 i)) ∂(μU.prod μZ) =
          ∫ q : ℝ × ℝ,
            Real.log (gaussianPDFReal q.1 vE (q.1 + Real.sqrt ε * q.2) /
              gaussianPDFReal 0 (vV i) (q.1 + Real.sqrt ε * q.2))
            ∂((gaussianReal 0 (Real.toNNReal (lam i))).prod (gaussianReal 0 1)) := by
        rw [← hproj_law, integral_map ((measurable_pi_apply i).prodMap (measurable_pi_apply i)).aemeasurable (by
          refine (Real.measurable_log.comp ?_).aestronglyMeasurable
          have hm1 : Measurable (fun q : ℝ × ℝ => gaussianPDFReal q.1 vE (q.1 + Real.sqrt ε * q.2)) := by
            simp_rw [gaussianPDFReal_def]; fun_prop
          have hm2 : Measurable (fun q : ℝ × ℝ => gaussianPDFReal 0 (vV i) (q.1 + Real.sqrt ε * q.2)) :=
            (measurable_gaussianPDFReal 0 (vV i)).comp
              (measurable_fst.add (measurable_const.mul measurable_snd))
          exact hm1.div hm2)]
        rfl
      rw [hpush]
      exact gaussian_1d_kl_integral (hlam i) hε
    · intro i _
      exact hcoord_int i
  -- Apply the tangent-line inequality cell-by-cell on `C_{i, j} = A⁻¹{i} ×ˢ B⁻¹{j}`!
  have hcell_le : ∀ (i : ι) (j : κ),
      (let p := (μU.prod μZ).real ((fun q => A q.1) ⁻¹' {i} ∩ (fun q => B (q.1 + Real.sqrt ε • q.2)) ⁻¹' {j})
       let q := (μU.prod μZ).real ((fun q => A q.1) ⁻¹' {i}) *
         (μU.prod μZ).real ((fun q => B (q.1 + Real.sqrt ε • q.2)) ⁻¹' {j})
       if p = 0 then 0 else p * Real.log (p / q)) ≤
      ∫ p in (A ⁻¹' {i}) ×ˢ (B ⁻¹' {j}), ρ p * Real.log (ρ p) ∂π := by
    intro i j
    let C : Set ((m → ℝ) × (m → ℝ)) := (A ⁻¹' {i}) ×ˢ (B ⁻¹' {j})
    have hC_meas : MeasurableSet C := (hA i).prod (hB j)
    have hγC : γ.real C =
        (μU.prod μZ).real ((fun q => A q.1) ⁻¹' {i} ∩ (fun q => B (q.1 + Real.sqrt ε • q.2)) ⁻¹' {j}) := by
      simp only [Measure.real, γ, Measure.map_apply hΦ_meas hC_meas]
      rfl
    have hπC : π.real C =
        (μU.prod μZ).real ((fun q => A q.1) ⁻¹' {i}) *
        (μU.prod μZ).real ((fun q => B (q.1 + Real.sqrt ε • q.2)) ⁻¹' {j}) := by
      have h1 : π.real C = μU.real (A ⁻¹' {i}) * μV.real (B ⁻¹' {j}) := by
        simp only [Measure.real, π, C, Measure.prod_prod, ENNReal.toReal_mul]
      have h2 : μU.real (A ⁻¹' {i}) = (μU.prod μZ).real ((fun q => A q.1) ⁻¹' {i}) := by
        have hpre : (fun q : (m → ℝ) × (m → ℝ) => A q.1) ⁻¹' {i} = (A ⁻¹' {i}) ×ˢ Set.univ := by
          ext q; simp
        rw [hpre]; simp [Measure.real, Measure.prod_prod]
      have h3 : μV.real (B ⁻¹' {j}) =
          (μU.prod μZ).real ((fun q => B (q.1 + Real.sqrt ε • q.2)) ⁻¹' {j}) := by
        rw [← hγ_snd, Measure.real, Measure.map_apply measurable_snd (hB j),
            Measure.map_apply hΦ_meas ((hB j).preimage measurable_snd)]
        rfl
      rw [h1, h2, h3]
    have hγC_int : γ.real C = ∫ p in C, ρ p ∂π := by
      rw [hγ_eq, Measure.real, withDensity_apply _ hC_meas,
          ← ofReal_integral_eq_lintegral_ofReal hρ_int_π.integrableOn
            (Filter.Eventually.of_forall fun p => (hρ_pos p).le),
          ENNReal.toReal_ofReal (setIntegral_nonneg hC_meas fun p _ => (hρ_pos p).le)]
    rw [← hγC, ← hπC]
    by_cases hp0 : γ.real C = 0
    · simp only [hp0, ↓reduceIte]
      have hπ0 : π C = 0 := by
        -- Since `ρ > 0` everywhere, `∫_C ρ dπ = 0` implies `π C = 0`!
        have hzero : ∫⁻ p in C, ENNReal.ofReal (ρ p) ∂π = 0 := by
          rw [← withDensity_apply _ hC_meas, ← hγ_eq]
          exact (ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (measure_ne_top γ C)
        have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hρ_meas)).mp hzero
        have hsub : C ⊆ {p | p ∈ C ∧ ENNReal.ofReal (ρ p) ≠ 0} :=
          fun p hp => ⟨hp, (ENNReal.ofReal_pos.mpr (hρ_pos p)).ne'⟩
        have hnull : (π.restrict C) {p | ENNReal.ofReal (ρ p) ≠ 0} = 0 := hae
        have h1 : π C = (π.restrict C) Set.univ := by rw [Measure.restrict_apply_univ]
        rw [h1]
        refine measure_mono_null (fun p _ => (ENNReal.ofReal_pos.mpr (hρ_pos p)).ne') hnull
      rw [setIntegral_measure_zero _ hπ0]
    · simp only [hp0, ↓reduceIte]
      have hp_pos : 0 < γ.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
      have hq_pos : 0 < π.real C := by
        by_contra hle
        push Not at hle
        have hq0 : π.real C = 0 := le_antisymm hle measureReal_nonneg
        have hπ0 : π C = 0 := (ENNReal.toReal_eq_zero_iff _).mp hq0 |>.resolve_right (measure_ne_top π C)
        rw [setIntegral_measure_zero _ hπ0] at hγC_int
        linarith
      let c : ℝ := γ.real C / π.real C
      have hc_pos : 0 < c := div_pos hp_pos hq_pos
      have hc_int : IntegrableOn (fun _ => c) C π := integrableOn_const (hs := measure_ne_top π C)
      have hsub_int : IntegrableOn (fun p => ρ p - c) C π := hρ_int_π.integrableOn.sub hc_int
      have hmul_int : IntegrableOn (fun p => ρ p * Real.log c) C π := hρ_int_π.integrableOn.mul_const _
      have hint_lhs : IntegrableOn (fun p => ρ p * Real.log c + (ρ p - c)) C π :=
        hmul_int.add hsub_int
      have hmono := setIntegral_mono_on hint_lhs hρlog_int_π.integrableOn hC_meas
        (fun p _ => mul_log_tangent_le (hρ_pos p).le hc_pos)
      have hL_eval : ∫ p in C, (ρ p * Real.log c + (ρ p - c)) ∂π =
          γ.real C * Real.log (γ.real C / π.real C) := by
        rw [integral_add hmul_int hsub_int, integral_sub hρ_int_π.integrableOn hc_int,
            integral_mul_const, setIntegral_const, smul_eq_mul, ← hγC_int]
        have hc_mul : π.real C * c = γ.real C := mul_div_cancel₀ _ hq_pos.ne'
        rw [hc_mul]
        ring
      rwa [hL_eval] at hmono
  -- Sum over all cells `(i, j)`.
  unfold discMutualInfo
  calc
    ∑ i : ι, ∑ j : κ, _
        ≤ ∑ i : ι, ∑ j : κ, ∫ p in (A ⁻¹' {i}) ×ˢ (B ⁻¹' {j}), ρ p * Real.log (ρ p) ∂π :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcell_le i j
    _ = ∑ q : ι × κ, ∫ p in (A ⁻¹' {q.1}) ×ˢ (B ⁻¹' {q.2}), ρ p * Real.log (ρ p) ∂π :=
          (Fintype.sum_prod_type
            (fun q : ι × κ => ∫ p in (A ⁻¹' {q.1}) ×ˢ (B ⁻¹' {q.2}), ρ p * Real.log (ρ p) ∂π)).symm
    _ = ∫ p in (⋃ q ∈ (Finset.univ : Finset (ι × κ)), (A ⁻¹' {q.1}) ×ˢ (B ⁻¹' {q.2})),
          ρ p * Real.log (ρ p) ∂π := by
          symm
          refine integral_biUnion_finset (t := (Finset.univ : Finset (ι × κ)))
            (s := fun q : ι × κ => (A ⁻¹' {q.1}) ×ˢ (B ⁻¹' {q.2}))
            (fun q _ => (hA q.1).prod (hB q.2)) ?_ (fun q _ => hρlog_int_π.integrableOn)
          intro q₁ _ q₂ _ hne
          refine Set.disjoint_left.mpr fun p h1 h2 => hne ?_
          ext
          · exact (Set.mem_singleton_iff.mp h1.1).symm.trans (Set.mem_singleton_iff.mp h2.1)
          · exact (Set.mem_singleton_iff.mp h1.2).symm.trans (Set.mem_singleton_iff.mp h2.2)
    _ = ∫ p, ρ p * Real.log (ρ p) ∂π := by
          have huniv : (⋃ q ∈ (Finset.univ : Finset (ι × κ)), (A ⁻¹' {q.1}) ×ˢ (B ⁻¹' {q.2})) = Set.univ := by
            ext ⟨u, v⟩
            simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_prod,
              Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
            exact ⟨(A u, B v), rfl, rfl⟩
          rw [huniv, setIntegral_univ]
    _ = (1 / 2 : ℝ) * ∑ i : m, Real.log (1 + ε⁻¹ * lam i) := hKL_val

/-- **General multivariate Gaussian mutual information data-processing inequality**:
for any positive semidefinite `S : Matrix m m ℝ`, `ε > 0`, `U ~ N(0, S)`, independent `Z ~ N(0, I)`,
and any finite measurable partitions `A, B`:
`discMutualInfo (μ_U.prod μ_Z) (fun p => A p.1) (fun p => B (p.1 + √ε • p.2)) ≤ (1 / 2) * log det(1 + ε⁻¹ • S)`. -/
theorem discMutualInfo_multivariateGaussian_le {m ι κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [Fintype κ] {S : Matrix m m ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : 0 < ε)
    {A : (m → ℝ) → ι} {B : (m → ℝ) → κ}
    (hA : ∀ i, MeasurableSet (A ⁻¹' {i})) (hB : ∀ j, MeasurableSet (B ⁻¹' {j})) :
    let μU : Measure (m → ℝ) := (multivariateGaussian 0 S).map (MeasurableEquiv.toLp 2 (m → ℝ)).symm
    let μZ : Measure (m → ℝ) := Measure.pi (fun _ : m => gaussianReal 0 1)
    discMutualInfo (μU.prod μZ) (fun p => A p.1) (fun p => B (p.1 + Real.sqrt ε • p.2)) ≤
      (1 / 2 : ℝ) * Real.log (Matrix.det (1 + ε⁻¹ • S)) := by
  intro μU μZ
  let Q : Matrix m m ℝ := (hS.1.eigenvectorUnitary : Matrix m m ℝ)
  let lam : m → ℝ := hS.1.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hS.eigenvalues_nonneg
  have hQ1 : Q * Qᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ2 : Qᵀ * Q = 1 := by
    have h := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : S = Q * Matrix.diagonal lam * Qᵀ := by
    have h := hS.1.spectral_theorem
    simpa [Q, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply, Function.comp_def] using h
  -- Orthogonal measurable equivalence `eQ(x) = Qᵀ *ᵥ x`, `eQ.symm(y) = Q *ᵥ y`.
  let eQ : (m → ℝ) ≃ᵐ (m → ℝ) :=
    { toFun := fun x => Qᵀ *ᵥ x
      invFun := fun y => Q *ᵥ y
      left_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
      right_inv := fun y => by dsimp only; rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
      measurable_toFun := measurable_pi_iff.mpr fun i => by
        change Measurable (fun x : m → ℝ => ∑ j : m, Qᵀ i j * x j); fun_prop
      measurable_invFun := measurable_pi_iff.mpr fun i => by
        change Measurable (fun y : m → ℝ => ∑ j : m, Q i j * y j); fun_prop }
  let μU' : Measure (m → ℝ) := Measure.pi (fun i : m => gaussianReal 0 (Real.toNNReal (lam i)))
  -- Verify `μU.map eQ = μU'` and `μZ.map eQ = μZ` via `Measure.ext_of_charFun`!
  have hmap_U : μU.map eQ = μU' := by
    have htoLp : (μU.map eQ).map (MeasurableEquiv.toLp 2 (m → ℝ)) =
        μU'.map (MeasurableEquiv.toLp 2 (m → ℝ)) := by
      have : IsProbabilityMeasure μU :=
        ⟨by unfold μU; rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
      have : IsProbabilityMeasure ((μU.map eQ).map (MeasurableEquiv.toLp 2 (m → ℝ))) :=
        ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
                Measure.map_apply eQ.measurable MeasurableSet.univ]; simp⟩
      have : IsProbabilityMeasure (μU'.map (MeasurableEquiv.toLp 2 (m → ℝ))) :=
        ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
      apply Measure.ext_of_charFun
      funext t
      rw [MeasurableEquiv.coe_toLp, charFun_pi,
          ← MeasurableEquiv.coe_toLp (p := 2) (X := m → ℝ)]
      unfold μU
      rw [Measure.map_map (by fun_prop) eQ.measurable,
          Measure.map_map (by fun_prop) (by fun_prop)]
      let L : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
        { toFun := fun x => WithLp.toLp 2 (Qᵀ *ᵥ WithLp.ofLp x)
          map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
          map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul]
          cont := by
            have : Continuous (fun x : EuclideanSpace ℝ m => Qᵀ *ᵥ WithLp.ofLp x) :=
              continuous_pi fun i => by simp only [Matrix.mulVec, dotProduct]; fun_prop
            exact (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toContinuousLinearEquiv.continuous.comp this }
      have hfun : ((MeasurableEquiv.toLp 2 (m → ℝ) ∘ ⇑eQ) ∘ (MeasurableEquiv.toLp 2 (m → ℝ)).symm) = L := by
        ext x i; rfl
      rw [hfun, charFun_map_clm, charFun_multivariateGaussian hS]
      have hadj : ∀ i : m, (L.adjoint t) i = (Q *ᵥ WithLp.ofLp t) i := by
        intro i
        have h1 : ⟪L.adjoint t, EuclideanSpace.single i 1⟫ = ⟪t, L (EuclideanSpace.single i 1)⟫ :=
          ContinuousLinearMap.adjoint_inner_left L (EuclideanSpace.single i 1) t
        have hLx : ∀ x : m, (L (EuclideanSpace.single i 1)) x = Q i x := fun x => by
          change (Qᵀ *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) x = Q i x
          simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply,
            Matrix.transpose_apply]
        rw [EuclideanSpace.inner_single_right, PiLp.inner_apply] at h1
        simp only [hLx, RCLike.inner_apply, conj_trivial, one_mul] at h1
        rw [h1]
        simp [Matrix.mulVec, dotProduct, mul_comm]
      have hquad : (L.adjoint t) ⬝ᵥ (S *ᵥ (L.adjoint t)) = ∑ i : m, lam i * (t i) ^ 2 := by
        have hvec : (WithLp.ofLp (L.adjoint t) : m → ℝ) = Q *ᵥ WithLp.ofLp t := funext hadj
        change (WithLp.ofLp (L.adjoint t)) ⬝ᵥ (S *ᵥ WithLp.ofLp (L.adjoint t)) = _
        rw [hvec, hspec]
        have hsimp : (Q * Matrix.diagonal lam * Qᵀ) *ᵥ (Q *ᵥ WithLp.ofLp t) =
            Q *ᵥ (Matrix.diagonal lam *ᵥ WithLp.ofLp t) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
              hQ2, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        rw [hsimp, Matrix.dotProduct_mulVec]
        have hqt : (Q *ᵥ WithLp.ofLp t) ᵥ* Q = WithLp.ofLp t := by
          have h2 : (Q *ᵥ WithLp.ofLp t) ᵥ* Q = Qᵀ *ᵥ (Q *ᵥ WithLp.ofLp t) := by
            ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
          rw [h2, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
        rw [hqt]
        simp only [dotProduct, Matrix.mulVec_diagonal, sq]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hquad,
        charFun_gaussianReal, ← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Real.coe_toNNReal (lam i) (hlam i)]
        ring
    have hback := congrArg (Measure.map (MeasurableEquiv.toLp 2 (m → ℝ)).symm) htoLp
    have hid : ((MeasurableEquiv.toLp 2 (m → ℝ)).symm ∘ MeasurableEquiv.toLp 2 (m → ℝ)) = id := by
      ext x; simp
    conv_lhs at hback => rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]
    conv_rhs at hback => rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]
    exact hback
  have hmap_Z : μZ.map eQ = μZ := by
    have htoLp : (μZ.map eQ).map (MeasurableEquiv.toLp 2 (m → ℝ)) =
        μZ.map (MeasurableEquiv.toLp 2 (m → ℝ)) := by
      have : IsProbabilityMeasure ((μZ.map eQ).map (MeasurableEquiv.toLp 2 (m → ℝ))) :=
        ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
                Measure.map_apply eQ.measurable MeasurableSet.univ]; simp⟩
      have : IsProbabilityMeasure (μZ.map (MeasurableEquiv.toLp 2 (m → ℝ))) :=
        ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
      apply Measure.ext_of_charFun
      funext t
      rw [MeasurableEquiv.coe_toLp, charFun_pi,
          ← MeasurableEquiv.coe_toLp (p := 2) (X := m → ℝ),
          Measure.map_map (by fun_prop) eQ.measurable]
      have hstd : μZ.map (MeasurableEquiv.toLp 2 (m → ℝ)) = stdGaussian (EuclideanSpace ℝ m) :=
        map_pi_eq_stdGaussian
      let L : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
        { toFun := fun x => WithLp.toLp 2 (Qᵀ *ᵥ WithLp.ofLp x)
          map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
          map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul]
          cont := by
            have : Continuous (fun x : EuclideanSpace ℝ m => Qᵀ *ᵥ WithLp.ofLp x) :=
              continuous_pi fun i => by simp only [Matrix.mulVec, dotProduct]; fun_prop
            exact (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toContinuousLinearEquiv.continuous.comp this }
      have hcomp : (MeasurableEquiv.toLp 2 (m → ℝ) ∘ ⇑eQ) = L ∘ MeasurableEquiv.toLp 2 (m → ℝ) := by
        ext x i; rfl
      rw [hcomp, ← Measure.map_map L.continuous.measurable (by fun_prop), hstd,
          charFun_map_clm, charFun_stdGaussian]
      have hadj : ∀ i : m, (L.adjoint t) i = (Q *ᵥ WithLp.ofLp t) i := by
        intro i
        have h1 : ⟪L.adjoint t, EuclideanSpace.single i 1⟫ = ⟪t, L (EuclideanSpace.single i 1)⟫ :=
          ContinuousLinearMap.adjoint_inner_left L (EuclideanSpace.single i 1) t
        have hLx : ∀ x : m, (L (EuclideanSpace.single i 1)) x = Q i x := fun x => by
          change (Qᵀ *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) x = Q i x
          simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply,
            Matrix.transpose_apply]
        rw [EuclideanSpace.inner_single_right, PiLp.inner_apply] at h1
        simp only [hLx, RCLike.inner_apply, conj_trivial, one_mul] at h1
        rw [h1]
        simp [Matrix.mulVec, dotProduct, mul_comm]
      have hnorm : ‖L.adjoint t‖ ^ 2 = ∑ i : m, (t i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : ∑ i : m, ‖(L.adjoint t) i‖ ^ 2 = (Q *ᵥ WithLp.ofLp t) ⬝ᵥ (Q *ᵥ WithLp.ofLp t) := by
          simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self, hadj]
        rw [h1]
        have h2 : (Q *ᵥ WithLp.ofLp t) ⬝ᵥ (Q *ᵥ WithLp.ofLp t) =
            (Qᵀ *ᵥ (Q *ᵥ WithLp.ofLp t)) ⬝ᵥ WithLp.ofLp t := by
          rw [Matrix.dotProduct_mulVec]
          congr 1
          ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
        rw [h2, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
        simp [dotProduct, sq]
      rw [← Complex.ofReal_pow, hnorm]
      simp only [charFun_gaussianReal, ← Complex.exp_sum, NNReal.coe_one,
        Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
      congr 1
      push_cast
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hback := congrArg (Measure.map (MeasurableEquiv.toLp 2 (m → ℝ)).symm) htoLp
    have hid : ((MeasurableEquiv.toLp 2 (m → ℝ)).symm ∘ MeasurableEquiv.toLp 2 (m → ℝ)) = id := by
      ext x; simp
    conv_lhs at hback => rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]
    conv_rhs at hback => rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]
    exact hback
  -- Pull `discMutualInfo` back across `eQ × eQ`!
  have hprod_map : (μU.prod μZ).map (Prod.map eQ eQ) = μU'.prod μZ := by
    rw [← Measure.map_prod_map μU μZ eQ.measurable eQ.measurable, hmap_U, hmap_Z]
  have hA' : ∀ i, MeasurableSet ((A ∘ eQ.symm) ⁻¹' {i}) := fun i => (hA i).preimage eQ.symm.measurable
  have hB' : ∀ j, MeasurableSet ((B ∘ eQ.symm) ⁻¹' {j}) := fun j => (hB j).preimage eQ.symm.measurable
  have hMI_eq : discMutualInfo (μU.prod μZ) (fun p => A p.1) (fun p => B (p.1 + Real.sqrt ε • p.2)) =
      discMutualInfo (μU'.prod μZ) (fun p => (A ∘ eQ.symm) p.1)
        (fun p => (B ∘ eQ.symm) (p.1 + Real.sqrt ε • p.2)) := by
    rw [← hprod_map]
    unfold discMutualInfo
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hlin : ∀ p : (m → ℝ) × (m → ℝ),
        eQ.symm (eQ p.1 + Real.sqrt ε • eQ p.2) = p.1 + Real.sqrt ε • p.2 := by
      intro p
      change Q *ᵥ (Qᵀ *ᵥ p.1 + Real.sqrt ε • (Qᵀ *ᵥ p.2)) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          hQ1, Matrix.one_mulVec, Matrix.one_mulVec]
    have hSA : MeasurableSet ((fun p : (m → ℝ) × (m → ℝ) => (A ∘ eQ.symm) p.1) ⁻¹' {i}) :=
      (hA' i).preimage measurable_fst
    have hSB : MeasurableSet ((fun p : (m → ℝ) × (m → ℝ) =>
        (B ∘ eQ.symm) (p.1 + Real.sqrt ε • p.2)) ⁻¹' {j}) :=
      (hB' j).preimage (by fun_prop)
    have h1 : ((μU.prod μZ).map (Prod.map eQ eQ)).real
        ((fun p => (A ∘ eQ.symm) p.1) ⁻¹' {i} ∩
          (fun p => (B ∘ eQ.symm) (p.1 + Real.sqrt ε • p.2)) ⁻¹' {j}) =
        (μU.prod μZ).real
          ((fun p => A p.1) ⁻¹' {i} ∩ (fun p => B (p.1 + Real.sqrt ε • p.2)) ⁻¹' {j}) := by
      rw [Measure.real, Measure.real, Measure.map_apply (eQ.measurable.prodMap eQ.measurable) (hSA.inter hSB)]
      congr 2; ext p; simp [hlin p]
    have h2 : ((μU.prod μZ).map (Prod.map eQ eQ)).real ((fun p => (A ∘ eQ.symm) p.1) ⁻¹' {i}) =
        (μU.prod μZ).real ((fun p => A p.1) ⁻¹' {i}) := by
      rw [Measure.real, Measure.real, Measure.map_apply (eQ.measurable.prodMap eQ.measurable) hSA]
      congr 2; ext p; simp
    have h3 : ((μU.prod μZ).map (Prod.map eQ eQ)).real
        ((fun p => (B ∘ eQ.symm) (p.1 + Real.sqrt ε • p.2)) ⁻¹' {j}) =
        (μU.prod μZ).real ((fun p => B (p.1 + Real.sqrt ε • p.2)) ⁻¹' {j}) := by
      rw [Measure.real, Measure.real, Measure.map_apply (eQ.measurable.prodMap eQ.measurable) hSB]
      congr 2; ext p; simp [hlin p]
    rw [h1, h2, h3]
  -- Compute `Real.log (Matrix.det (1 + ε⁻¹ • S)) = ∑ i, Real.log (1 + ε⁻¹ * lam i)`.
  have hdet_eq : Matrix.det (1 + ε⁻¹ • S) = ∏ i : m, (1 + ε⁻¹ * lam i) := by
    have hmat : (1 : Matrix m m ℝ) + ε⁻¹ • S =
        Q * Matrix.diagonal (fun i => 1 + ε⁻¹ * lam i) * Qᵀ := by
      rw [hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hQ1]
      have h1 : Q * Qᵀ = Q * (1 : Matrix m m ℝ) * Qᵀ := by rw [Matrix.mul_one]
      nth_rw 1 [h1]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext i j
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      split_ifs <;> simp
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hQdet : Q.det * Qᵀ.det = 1 := by rw [← Matrix.det_mul, hQ1, Matrix.det_one]
    calc
      Q.det * (∏ i : m, (1 + ε⁻¹ * lam i)) * Qᵀ.det
          = (Q.det * Qᵀ.det) * (∏ i : m, (1 + ε⁻¹ * lam i)) := by ring
      _ = ∏ i : m, (1 + ε⁻¹ * lam i) := by rw [hQdet, one_mul]
  have hlog_det : Real.log (Matrix.det (1 + ε⁻¹ • S)) = ∑ i : m, Real.log (1 + ε⁻¹ * lam i) := by
    rw [hdet_eq, Real.log_prod]
    intro i _
    have : 0 ≤ ε⁻¹ * lam i := mul_nonneg (inv_nonneg.mpr hε.le) (hlam i)
    linarith
  rw [hMI_eq, hlog_det]
  exact discMutualInfo_diagGaussian_le lam hlam hε hA' hB'

private lemma integrable_finset_sum_t {X α : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun x => ∑ a ∈ s, f a x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ b ∈ s, f b x) μ :=
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hadd : Integrable (fun x => f a x + ∑ b ∈ s, f b x) μ := h1.add h2
    simpa [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_t {X α : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∫ x, (∑ a ∈ s, f a x) ∂μ = ∑ a ∈ s, ∫ x, f a x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ b ∈ s, f b x) μ :=
      integrable_finset_sum_t s f fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private lemma integral_sq_gaussianReal_std :
    ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [variance_eq_sub (IsGaussian.memLp_two_id (μ := gaussianReal 0 1))] at hvar
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal, NNReal.coe_one] at hvar
  linarith

private lemma symmDiff_compl_compl_t {X : Type*} (E A : Set X) :
    symmDiff Eᶜ Aᶜ = symmDiff E A := by
  ext x
  simp only [symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
  tauto

private lemma symmDiff_iUnion_subset_t {X ι : Type*} (f F : ι → Set X) :
    symmDiff (⋃ n, f n) (⋃ n, F n) ⊆ ⋃ n, symmDiff (f n) (F n) := by
  intro x hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases Set.mem_iUnion.mp h1 with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hn, fun hF => h2 (Set.mem_iUnion.mpr ⟨n, hF⟩)⟩⟩
  · rcases Set.mem_iUnion.mp h1 with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hn, fun hf => h2 (Set.mem_iUnion.mpr ⟨n, hf⟩)⟩⟩

private lemma symmDiff_triangle_t {X : Type*} (A B C : Set X) :
    symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
  intro x hx
  simp only [symmDiff, Set.mem_union, Set.mem_sdiff] at hx ⊢
  tauto

@[instance_reducible]
private def modNullSigma {X : Type*} [mX : MeasurableSpace X] (μ : @Measure X mX)
    (m : MeasurableSpace X) : MeasurableSpace X where
  MeasurableSet' E := ∃ F : Set X, MeasurableSet[m] F ∧ μ (symmDiff E F) = 0
  measurableSet_empty := ⟨∅, MeasurableSet.empty, by simp⟩
  measurableSet_compl E := fun ⟨F, hFm, h0⟩ => ⟨Fᶜ, hFm.compl, by rwa [symmDiff_compl_compl_t]⟩
  measurableSet_iUnion f hf := by
    choose F hFm h0 using hf
    exact ⟨⋃ n : ℕ, F n, MeasurableSet.iUnion hFm,
      measure_mono_null (symmDiff_iUnion_subset_t f F) (measure_iUnion_null h0)⟩

/-! ### 7. Coordinate-Grid Partitions and Zero `ℤ^r`-Entropy for Riesz Gaussian Actions -/

/-- Finite coordinate cube `[-R, R]^r ⊂ ℤ^r`. -/
def coordBox (r R : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun _ : Fin r => Finset.Icc (-(R : ℤ)) (R : ℤ)

/-- Threshold binning map `y ↦ #{t ∈ T | t < y} ∈ Fin (T.card + 1)`. -/
noncomputable def gridBin (T : Finset ℝ) (y : ℝ) : Fin (T.card + 1) := by
  classical
  exact ⟨(T.filter (fun t => t < y)).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

private lemma gridBin_measurable (T : Finset ℝ) :
    ∀ k : Fin (T.card + 1), MeasurableSet (gridBin T ⁻¹' {k}) := by
  classical
  -- Each indicator `1_{t < y}` is measurable, so the finite sum `∑_{t ∈ T} (if t < y then 1 else 0)` is measurable!
  have hsum_meas : Measurable (fun y : ℝ => ∑ t ∈ T, if t < y then (1 : ℕ) else 0) := by
    refine Finset.measurable_sum T fun t _ => ?_
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  intro k
  have hpre : gridBin T ⁻¹' {k} =
      (fun y : ℝ => ∑ t ∈ T, if t < y then (1 : ℕ) else 0) ⁻¹' {k.1} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, gridBin, Fin.ext_iff]
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hpre]
  exact hsum_meas (MeasurableSet.singleton k.1)

/-- A finite coordinate-grid partition of a stationary Gaussian action `G`: determined by
threshold bins `gridBin T` on the finite box `coordBox r R`. -/
def IsCoordGridPartition {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {σ : Measure (Torus r)} (G : StationaryGaussianAction r X μ σ)
    {ι : Type*} (P : X → ι) : Prop :=
  ∃ (R : ℕ) (T : Finset ℝ) (ψ : (coordBox r R → Fin (T.card + 1)) → ι),
    ∀ x : X, P x = ψ (fun u => gridBin T (G.coord u.1 x))

/-- Finite-dimensional law of a `StationaryGaussianAction` indexed by any injective `idx : m → (Fin r → ℤ)`. -/
private lemma stationaryGaussianAction_law_eq {r : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {σ : Measure (Torus r)} [IsFiniteMeasure σ]
    (hσ_symm : σ.map Neg.neg = σ) (G : StationaryGaussianAction r X μ σ)
    {m : Type*} [Fintype m] [DecidableEq m] (idx : m → Fin r → ℤ) :
    let S : Matrix m m ℝ := Matrix.of fun i j => (fourierCoeffTorus σ (idx i - idx j)).re
    μ.map (fun x (i : m) => G.coord (idx i) x) =
      (multivariateGaussian 0 S).map (MeasurableEquiv.toLp 2 (m → ℝ)).symm := by
  intro S
  -- First show `S.PosSemidef` via `torusCovMat_posSemidef` on `I = Finset.univ.image idx`.
  classical
  let I : Finset (Fin r → ℤ) := Finset.univ.image idx
  have hS_psd : S.PosSemidef := by
    let eIdx : m → I := fun i => ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩
    have hsub : S = (torusCovMat σ I).submatrix eIdx eIdx := by
      ext i j; rfl
    rw [hsub]
    exact (torusCovMat_posSemidef hσ_symm I).submatrix eIdx
  -- Push both sides forward to `EuclideanSpace ℝ m` via `MeasurableEquiv.toLp 2 (m → ℝ)` and use `IsGaussian.ext`.
  have hX_meas : Measurable (fun x (i : m) => G.coord (idx i) x) :=
    measurable_pi_iff.mpr fun i => G.coord_meas (idx i)
  let L_idx : (I → ℝ) →L[ℝ] EuclideanSpace ℝ m :=
    { toFun := fun f => WithLp.toLp 2 (fun i : m => f ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩)
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl
      cont := by
        have hc : Continuous (fun f : I → ℝ => fun i : m =>
            f ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩) :=
          continuous_pi fun i => continuous_apply _
        exact (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toContinuousLinearEquiv.continuous.comp hc }
  have hcomp : ((MeasurableEquiv.toLp 2 (m → ℝ)) ∘ (fun x (i : m) => G.coord (idx i) x)) =
      L_idx ∘ (fun x => I.restrict (G.coord · x)) := by
    ext x i; rfl
  have hgauss_I : HasGaussianLaw (fun x => I.restrict (G.coord · x)) μ :=
    G.gaussian.hasGaussianLaw I
  have hI_meas : Measurable (fun x => I.restrict (G.coord · x)) :=
    measurable_pi_iff.mpr fun u => G.coord_meas u.1
  have hgauss_L : IsGaussian ((μ.map (fun x (i : m) => G.coord (idx i) x)).map
      (MeasurableEquiv.toLp 2 (m → ℝ))) := by
    rw [Measure.map_map (by fun_prop) hX_meas, hcomp,
        ← Measure.map_map L_idx.continuous.measurable hI_meas]
    have : IsGaussian (μ.map (fun x => I.restrict (G.coord · x))) := hgauss_I.isGaussian_map
    infer_instance
  have htoLp : (μ.map (fun x (i : m) => G.coord (idx i) x)).map (MeasurableEquiv.toLp 2 (m → ℝ)) =
      multivariateGaussian 0 S := by
    have : IsGaussian ((μ.map (fun x (i : m) => G.coord (idx i) x)).map
        (MeasurableEquiv.toLp 2 (m → ℝ))) := hgauss_L
    apply IsGaussian.ext
    · -- Equal means (`= 0`).
      rw [integral_id_multivariateGaussian']
      ext i
      let ev : EuclideanSpace ℝ m →L[ℝ] ℝ := EuclideanSpace.proj i
      have h1 := ev.integral_comp_id_comm
        (μ := (μ.map (fun x (i : m) => G.coord (idx i) x)).map (MeasurableEquiv.toLp 2 (m → ℝ)))
        IsGaussian.integrable_id
      have h2 : ∫ y : EuclideanSpace ℝ m, ev y ∂((μ.map (fun x (i : m) => G.coord (idx i) x)).map
          (MeasurableEquiv.toLp 2 (m → ℝ))) = ∫ x, G.coord (idx i) x ∂μ := by
        rw [Measure.map_map (by fun_prop) hX_meas,
            integral_map ((by fun_prop : Measurable _).comp hX_meas).aemeasurable
              ev.continuous.aestronglyMeasurable]
        rfl
      have h3 : (∫ y : EuclideanSpace ℝ m, y ∂((μ.map (fun x (i : m) => G.coord (idx i) x)).map
          (MeasurableEquiv.toLp 2 (m → ℝ)))) i = 0 := by
        change ev (∫ y, y ∂_) = 0
        rw [← h1, h2, G.centered]
      exact h3
    · -- Equal covariance bilinear forms (`= S`).
      rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun m ℝ).toBasis fun i j => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
          covarianceBilin_multivariateGaussian hS_psd,
          covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
      have hbi : ∀ (k : m) (y : EuclideanSpace ℝ m),
          ⟪(EuclideanSpace.basisFun m ℝ).toBasis k, y⟫ = y k := by
        intro k y
        simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      simp_rw [hbi]
      have hcov_lhs : cov[fun y : EuclideanSpace ℝ m => y i, fun y => y j;
          (μ.map (fun x (i : m) => G.coord (idx i) x)).map (MeasurableEquiv.toLp 2 (m → ℝ))] =
          ∫ x, G.coord (idx i) x * G.coord (idx j) x ∂μ := by
        have hm2 : ∀ k : m, MemLp (fun y : EuclideanSpace ℝ m => y k) 2
            ((μ.map (fun x (i : m) => G.coord (idx i) x)).map (MeasurableEquiv.toLp 2 (m → ℝ))) := fun k => by
          refine (IsGaussian.memLp_two_id (μ := _)).norm.mono'
            (EuclideanSpace.proj k).continuous.aestronglyMeasurable ?_
          exact Filter.Eventually.of_forall fun y => PiLp.norm_apply_le y k
        rw [covariance_eq_sub (hm2 i) (hm2 j), Measure.map_map (by fun_prop) hX_meas]
        have hcomp_m : Measurable ((MeasurableEquiv.toLp 2 (m → ℝ)) ∘
            fun x (k : m) => G.coord (idx k) x) := (by fun_prop : Measurable _).comp hX_meas
        have hmul : ∫ y : EuclideanSpace ℝ m, y i * y j ∂(μ.map ((MeasurableEquiv.toLp 2 (m → ℝ)) ∘
            fun x (k : m) => G.coord (idx k) x)) = ∫ x, G.coord (idx i) x * G.coord (idx j) x ∂μ := by
          rw [integral_map (μ := μ) (φ := (MeasurableEquiv.toLp 2 (m → ℝ)) ∘ fun x (k : m) => G.coord (idx k) x)
            (f := fun y : EuclideanSpace ℝ m => y i * y j) hcomp_m.aemeasurable
            ((EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj j).continuous).aestronglyMeasurable]
          rfl
        have hi0 : ∫ y : EuclideanSpace ℝ m, y i ∂(μ.map ((MeasurableEquiv.toLp 2 (m → ℝ)) ∘
            fun x (k : m) => G.coord (idx k) x)) = 0 := by
          rw [integral_map (μ := μ) (φ := (MeasurableEquiv.toLp 2 (m → ℝ)) ∘ fun x (k : m) => G.coord (idx k) x)
            (f := fun y : EuclideanSpace ℝ m => y i) hcomp_m.aemeasurable
            (EuclideanSpace.proj i).continuous.aestronglyMeasurable]
          exact G.centered (idx i)
        change (∫ y : EuclideanSpace ℝ m, y i * y j ∂(μ.map ((MeasurableEquiv.toLp 2 (m → ℝ)) ∘
            fun x (k : m) => G.coord (idx k) x))) - _ = _
        rw [hmul, hi0, zero_mul, sub_zero]
      rw [hcov_lhs]
      have hcov_rhs : ((EuclideanSpace.basisFun m ℝ).toBasis i : EuclideanSpace ℝ m) ⬝ᵥ
          (S *ᵥ ((EuclideanSpace.basisFun m ℝ).toBasis j : EuclideanSpace ℝ m)) = S i j := by
        simp [EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single,
          PiLp.single_apply]
      rw [hcov_rhs]
      have hre := congrArg Complex.re (G.cov_eq (idx i) (idx j))
      simpa [S] using hre
  have hback := congrArg (Measure.map (MeasurableEquiv.toLp 2 (m → ℝ)).symm) htoLp
  have hid : ((MeasurableEquiv.toLp 2 (m → ℝ)).symm ∘ MeasurableEquiv.toLp 2 (m → ℝ)) = id := by
    ext x; simp
  conv_lhs at hback => rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]
  exact hback

/-- Each single coordinate `G.coord u` of a Riesz Gaussian action has law `N(0, 1)`. -/
private lemma rieszGaussian_coord_law_std {α : ℝ} (hα : 0 < α) {r : ℕ}
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (G : StationaryGaussianAction r X μ (rieszProductMeasure α hα r)) (u : Fin r → ℤ) :
    μ.map (G.coord u) = gaussianReal 0 1 := by
  have h1 := stationaryGaussianAction_law_eq (rieszProductMeasure_map_neg α hα r) G (m := Unit)
    (fun _ => u)
  have hS1 : (Matrix.of fun (_ _ : Unit) =>
      (fourierCoeffTorus (rieszProductMeasure α hα r) (u - u)).re) = (1 : Matrix Unit Unit ℝ) := by
    ext x y
    cases x; cases y
    simp [fourierCoeffTorus_rieszProductMeasure, rieszTargetCoeff_zero]
  rw [hS1] at h1
  have heval := congrArg (Measure.map (fun f : Unit → ℝ => f ())) h1
  rw [Measure.map_map (measurable_pi_apply ()) (measurable_pi_iff.mpr fun _ => G.coord_meas u),
      Measure.map_map (measurable_pi_apply ()) (by fun_prop)] at heval
  have hcomp : ((fun f : Unit → ℝ => f ()) ∘ fun x (_ : Unit) => G.coord u x) = G.coord u := rfl
  rw [hcomp] at heval
  rw [heval]
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ Unit))
    (S := (1 : Matrix Unit Unit ℝ)) Matrix.PosSemidef.one (i := ())
  have heq_f : ((fun f : Unit → ℝ => f ()) ∘ ⇑(MeasurableEquiv.toLp 2 (Unit → ℝ)).symm) =
      fun x : EuclideanSpace ℝ Unit => x.ofLp () := rfl
  rw [heq_f]
  simpa [Real.toNNReal_one] using hmp.map_eq

/-- Coordinate-grid noise continuity: for a coordinate-grid partition `P` of a Riesz Gaussian action,
the conditional entropy `H(P | P̃_ε)` tends to `0` as `ε ↓ 0`. -/
private lemma exists_eps_discCondEntropy_lt {α : ℝ} (hα : 0 < α) {r : ℕ}
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (G : StationaryGaussianAction r X μ (rieszProductMeasure α hα r))
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ℕ) (T : Finset ℝ) (ψ : (coordBox r R → Fin (T.card + 1)) → ι)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      let μZ : Measure (coordBox r R → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
      discCondEntropy (μ.prod μZ)
        (fun p => ψ (fun u => gridBin T (G.coord u.1 p.1)))
        (fun p => ψ (fun u => gridBin T (G.coord u.1 p.1 + Real.sqrt ε * p.2 u))) < δ := by
  let μZ : Measure (coordBox r R → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  have : IsProbabilityMeasure μZ := by unfold μZ; infer_instance
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  -- Pick `η > 0` so Fano bound `negMulLog η + negMulLog (1 - η) + η * log |ι| < δ`.
  have hfano_lim : Tendsto (fun p : ℝ =>
      Real.negMulLog p + Real.negMulLog (1 - p) + p * Real.log (Fintype.card ι : ℝ))
      (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun p : ℝ =>
        Real.negMulLog p + Real.negMulLog (1 - p) + p * Real.log (Fintype.card ι : ℝ)) := by
      have h1 : Continuous Real.negMulLog := Real.continuous_negMulLog
      fun_prop
    simpa [Real.negMulLog_zero, Real.negMulLog_one] using hcont.tendsto 0
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp (hfano_lim (Iio_mem_nhds hδ))
  let η : ℝ := min (r₀ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr₀_pos) (by norm_num)
  have hfano_small : ∀ p : ℝ, 0 ≤ p → p ≤ η →
      Real.negMulLog p + Real.negMulLog (1 - p) + p * Real.log (Fintype.card ι : ℝ) < δ := by
    intro p hp0 hpη
    apply hr₀
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hp0]
    have h1 : η ≤ r₀ / 2 := min_le_left _ _
    linarith
  -- For each `u ∈ coordBox r R` and `t ∈ T`, choose `a(u, t) > 0` with `μ.real {|G.coord u - t| ≤ a} < η / (2 * K)`.
  let K : ℝ := ((coordBox r R).card * T.card : ℕ) + 1
  have hK_pos : 0 < K := by positivity
  have hex_a : ∀ (u : coordBox r R) (t : ℝ),
      ∃ a : ℝ, 0 < a ∧ μ.real {x | |G.coord u.1 x - t| ≤ a} < η / (2 * K) := by
    intro u t
    have hnull : μ {x | G.coord u.1 x = t} = 0 := by
      have hlaw := rieszGaussian_coord_law_std hα G u.1
      have hpre : {x | G.coord u.1 x = t} = G.coord u.1 ⁻¹' {t} := rfl
      rw [hpre, ← Measure.map_apply (G.coord_meas u.1) (MeasurableSet.singleton t), hlaw]
      exact measure_singleton t
    let E : ℕ → Set X := fun n => {x | |G.coord u.1 x - t| ≤ (1 : ℝ) / (n + 1)}
    have hE_meas : ∀ n, MeasurableSet (E n) := fun n =>
      measurableSet_le (continuous_abs.measurable.comp ((G.coord_meas u.1).sub measurable_const))
        measurable_const
    have hE_anti : Antitone E := by
      intro m n hmn x hx
      have hle : (1 : ℝ) / (n + 1) ≤ (1 : ℝ) / (m + 1) := by
        gcongr
      exact le_trans hx hle
    have hE_inter : (⋂ n : ℕ, E n) = {x | G.coord u.1 x = t} := by
      ext x
      simp only [Set.mem_iInter, E, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h0 : |G.coord u.1 x - t| ≤ 0 := by
          by_contra hpos
          push Not at hpos
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
          linarith [h n]
        have habs0 : |G.coord u.1 x - t| = 0 := le_antisymm h0 (abs_nonneg _)
        exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
      · intro hx n
        rw [hx, sub_self, abs_zero]
        positivity
    have htend : Tendsto (fun n : ℕ => μ (E n)) atTop (nhds 0) := by
      have h1 := tendsto_measure_iInter_atTop (fun n => (hE_meas n).nullMeasurableSet) hE_anti
        ⟨0, measure_ne_top μ (E 0)⟩
      rwa [hE_inter, hnull] at h1
    have htend_real : Tendsto (fun n : ℕ => μ.real (E n)) atTop (nhds 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
      simpa [Function.comp_def, Measure.real] using this
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
      (htend_real.eventually (gt_mem_nhds (by positivity : 0 < η / (2 * K))))
    exact ⟨(1 : ℝ) / (n + 1), by positivity, hn n le_rfl⟩
  choose a ha_pos ha_small using hex_a
  -- Take `a₀` = minimum of `a u t` over the finite set `coordBox r R × T` (or `1` if empty).
  classical
  let avals : Finset ℝ :=
    ((Finset.univ : Finset (coordBox r R)) ×ˢ T).image (fun p => a p.1 p.2)
  let a₀ : ℝ := if h : avals.Nonempty then avals.min' h else 1
  have ha₀_pos : 0 < a₀ := by
    dsimp only [a₀]
    split_ifs with h
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem avals h)
      rw [← hp]; exact ha_pos p.1 p.2
    · exact zero_lt_one
  have ha₀_le : ∀ (u : coordBox r R), ∀ t ∈ T, a₀ ≤ a u t := by
    intro u t ht
    have hmem : a u t ∈ avals :=
      Finset.mem_image.mpr ⟨(u, t), Finset.mem_product.mpr ⟨Finset.mem_univ u, ht⟩, rfl⟩
    have hne : avals.Nonempty := ⟨a u t, hmem⟩
    simp only [a₀, hne, ↓reduceDIte]
    exact Finset.min'_le avals _ hmem
  -- Choose `ε ∈ (0, 1]` with `ε / a₀ ^ 2 < η / (2 * K)`.
  let ε : ℝ := min 1 (a₀ ^ 2 * η / (4 * K))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  refine ⟨ε, hε_pos, hε_le1, ?_⟩
  let A : X × (coordBox r R → ℝ) → ι := fun p => ψ (fun u => gridBin T (G.coord u.1 p.1))
  let B : X × (coordBox r R → ℝ) → ι :=
    fun p => ψ (fun u => gridBin T (G.coord u.1 p.1 + Real.sqrt ε * p.2 u))
  have hA_meas : ∀ i, MeasurableSet (A ⁻¹' {i}) := by
    intro i
    have hgrid : Measurable (fun p : X × (coordBox r R → ℝ) =>
        fun u : coordBox r R => gridBin T (G.coord u.1 p.1)) := by
      refine measurable_pi_iff.mpr fun u => ?_
      have hgb : Measurable (gridBin T) :=
        measurable_to_countable' fun k => gridBin_measurable T k
      exact hgb.comp ((G.coord_meas u.1).comp measurable_fst)
    exact (Measurable.comp (measurable_of_finite ψ) hgrid) (MeasurableSet.singleton i)
  have hB_meas : ∀ j, MeasurableSet (B ⁻¹' {j}) := by
    intro j
    have hgrid : Measurable (fun p : X × (coordBox r R → ℝ) =>
        fun u : coordBox r R => gridBin T (G.coord u.1 p.1 + Real.sqrt ε * p.2 u)) := by
      refine measurable_pi_iff.mpr fun u => ?_
      have hgb : Measurable (gridBin T) :=
        measurable_to_countable' fun k => gridBin_measurable T k
      exact hgb.comp (((G.coord_meas u.1).comp measurable_fst).add
        (measurable_const.mul ((measurable_pi_apply u).comp measurable_snd)))
    exact (Measurable.comp (measurable_of_finite ψ) hgrid) (MeasurableSet.singleton j)
  -- Show `(μ.prod μZ).real {p | A p ≠ B p} ≤ η`.
  have hprob_le : (μ.prod μZ).real {p | A p ≠ B p} ≤ η := by
    have hsub : {p : X × (coordBox r R → ℝ) | A p ≠ B p} ⊆
        ⋃ q ∈ (Finset.univ : Finset (coordBox r R)) ×ˢ T,
          ({x : X | |G.coord q.1.1 x - q.2| ≤ a₀} ×ˢ Set.univ) ∪
          (Set.univ ×ˢ {z : coordBox r R → ℝ | a₀ ≤ Real.sqrt ε * |z q.1|}) := by
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      by_contra hnot
      simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_univ, true_and, Set.mem_union,
        Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and, not_exists, not_or,
        not_le] at hnot
      apply hp
      dsimp only [A, B]
      congr 1
      funext u
      simp only [gridBin, Fin.ext_iff]
      congr 1
      ext t
      simp only [Finset.mem_filter]
      refine and_congr_right fun ht => ?_
      have h1 := (hnot (u, t) ht).1
      have h2 := (hnot (u, t) ht).2
      have hlt : Real.sqrt ε * |p.2 u| < |G.coord u.1 p.1 - t| := lt_trans h2 h1
      have hsq : |Real.sqrt ε * p.2 u| = Real.sqrt ε * |p.2 u| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg ε)]
      rw [← hsq] at hlt
      constructor <;> intro h
      · have hpos : 0 < G.coord u.1 p.1 - t := sub_pos.mpr h
        rw [abs_of_pos hpos] at hlt
        have := (abs_lt.mp hlt).1
        linarith
      · by_contra hle
        push Not at hle
        have hnonpos : G.coord u.1 p.1 - t ≤ 0 := sub_nonpos.mpr hle
        rw [abs_of_nonpos hnonpos] at hlt
        have := (abs_lt.mp hlt).2
        linarith
    have hterm : ∀ q ∈ (Finset.univ : Finset (coordBox r R)) ×ˢ T,
        (μ.prod μZ).real
          (({x : X | |G.coord q.1.1 x - q.2| ≤ a₀} ×ˢ Set.univ) ∪
           (Set.univ ×ˢ {z : coordBox r R → ℝ | a₀ ≤ Real.sqrt ε * |z q.1|})) ≤ η / K := by
      intro q hq
      have hqT : q.2 ∈ T := (Finset.mem_product.mp hq).2
      have h1 : (μ.prod μZ).real ({x : X | |G.coord q.1.1 x - q.2| ≤ a₀} ×ˢ Set.univ) ≤ η / (2 * K) := by
        simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one]
        have hmono : μ.real {x | |G.coord q.1.1 x - q.2| ≤ a₀} ≤
            μ.real {x | |G.coord q.1.1 x - q.2| ≤ a q.1 q.2} :=
          measureReal_mono fun x hx => le_trans hx (ha₀_le q.1 q.2 hqT)
        exact le_trans hmono (ha_small q.1 q.2).le
      have h2 : (μ.prod μZ).real (Set.univ ×ˢ {z : coordBox r R → ℝ | a₀ ≤ Real.sqrt ε * |z q.1|}) ≤
          η / (2 * K) := by
        simp only [Measure.real, Measure.prod_prod, measure_univ, one_mul]
        have hlaw : μZ.map (fun z : coordBox r R → ℝ => z q.1) = gaussianReal 0 1 :=
          (measurePreserving_eval (fun _ : coordBox r R => gaussianReal 0 1) q.1).map_eq
        have hset : {z : coordBox r R → ℝ | a₀ ≤ Real.sqrt ε * |z q.1|} =
            (fun z : coordBox r R → ℝ => z q.1) ⁻¹' {y : ℝ | a₀ ≤ Real.sqrt ε * |y|} := rfl
        have hmeas_s : MeasurableSet {y : ℝ | a₀ ≤ Real.sqrt ε * |y|} :=
          measurableSet_le measurable_const (measurable_const.mul continuous_abs.measurable)
        rw [hset, ← Measure.map_apply (measurable_pi_apply q.1) hmeas_s, hlaw]
        -- Markov's inequality on `y^2` under `gaussianReal 0 1`!
        have hmarkov : (gaussianReal 0 1).real {y : ℝ | a₀ ≤ Real.sqrt ε * |y|} ≤ ε / a₀ ^ 2 := by
          have hint_sq : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
            (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq
          have hle_pt : ∀ y : ℝ,
              (a₀ ^ 2 / ε) * ({y : ℝ | a₀ ≤ Real.sqrt ε * |y|}).indicator (fun _ => (1 : ℝ)) y ≤ y ^ 2 := by
            intro y
            by_cases hy : y ∈ {y : ℝ | a₀ ≤ Real.sqrt ε * |y|}
            · rw [Set.indicator_of_mem hy, mul_one]
              have hy' : a₀ ≤ Real.sqrt ε * |y| := hy
              have hsq : a₀ ^ 2 ≤ ε * y ^ 2 := by
                have h1 : a₀ ^ 2 ≤ (Real.sqrt ε * |y|) ^ 2 := by nlinarith [ha₀_pos]
                rw [mul_pow, Real.sq_sqrt hε_pos.le, sq_abs] at h1
                exact h1
              exact (div_le_iff₀ hε_pos).mpr (by linarith)
            · rw [Set.indicator_of_notMem hy, mul_zero]
              exact sq_nonneg y
          have hmono := integral_mono ((integrable_const (1 : ℝ)).indicator hmeas_s |>.const_mul _)
            hint_sq hle_pt
          rw [integral_const_mul, integral_indicator_const _ hmeas_s, smul_eq_mul, mul_one,
              integral_sq_gaussianReal_std] at hmono
          have hpos_div : 0 < a₀ ^ 2 / ε := by positivity
          have := (le_div_iff₀' hpos_div).mpr hmono
          simpa [div_div_eq_mul_div, one_mul] using this
        have hε_le : ε / a₀ ^ 2 ≤ η / (2 * K) := by
          have h1 : ε ≤ a₀ ^ 2 * η / (4 * K) := min_le_right _ _
          have ha2 : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀_pos
          calc
            ε / a₀ ^ 2 ≤ (a₀ ^ 2 * η / (4 * K)) / a₀ ^ 2 := by gcongr
            _ = η / (4 * K) := by field_simp [ha2.ne', hK_pos.ne']
            _ ≤ η / (2 * K) := by gcongr; linarith
        exact le_trans hmarkov hε_le
      calc
        (μ.prod μZ).real (({x : X | |G.coord q.1.1 x - q.2| ≤ a₀} ×ˢ Set.univ) ∪
            (Set.univ ×ˢ {z : coordBox r R → ℝ | a₀ ≤ Real.sqrt ε * |z q.1|}))
            ≤ (μ.prod μZ).real ({x : X | |G.coord q.1.1 x - q.2| ≤ a₀} ×ˢ Set.univ) +
              (μ.prod μZ).real (Set.univ ×ˢ {z : coordBox r R → ℝ | a₀ ≤ Real.sqrt ε * |z q.1|}) :=
              measureReal_union_le _ _
        _ ≤ η / (2 * K) + η / (2 * K) := add_le_add h1 h2
        _ = η / K := by field_simp [hK_pos.ne']; ring
    calc
      (μ.prod μZ).real {p | A p ≠ B p}
          ≤ (μ.prod μZ).real (⋃ q ∈ (Finset.univ : Finset (coordBox r R)) ×ˢ T,
              ({x : X | |G.coord q.1.1 x - q.2| ≤ a₀} ×ˢ Set.univ) ∪
              (Set.univ ×ˢ {z : coordBox r R → ℝ | a₀ ≤ Real.sqrt ε * |z q.1|})) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ q ∈ (Finset.univ : Finset (coordBox r R)) ×ˢ T,
            (μ.prod μZ).real
              (({x : X | |G.coord q.1.1 x - q.2| ≤ a₀} ×ˢ Set.univ) ∪
               (Set.univ ×ˢ {z : coordBox r R → ℝ | a₀ ≤ Real.sqrt ε * |z q.1|})) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ (Finset.univ : Finset (coordBox r R)) ×ˢ T, (η / K) :=
            Finset.sum_le_sum hterm
      _ = (((coordBox r R).card * T.card : ℕ) : ℝ) * (η / K) := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ K * (η / K) := by
            gcongr
            dsimp only [K]; linarith
      _ = η := mul_div_cancel₀ η hK_pos.ne'
  exact lt_of_le_of_lt (fano_inequality (μ.prod μZ) hA_meas hB_meas)
    (hfano_small _ measureReal_nonneg hprob_le)

/-- Every finite coordinate-grid partition of a Riesz Gaussian `ℤ^{d+1}`-action (`0 < α < 1/2`)
has zero `ℤ^{d+1}`-dynamical entropy. -/
theorem dynEntropyZr_eq_zero_of_isCoordGridPartition {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (G : StationaryGaussianAction (d + 1) X μ (rieszProductMeasure α hα0 (d + 1)))
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {P : X → ι} (hP : IsCoordGridPartition G P) :
    dynEntropyZr G.action P = 0 := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  rcases hP with ⟨R, T, ψ, hP_eq⟩
  let σ := rieszProductMeasure α hα0 (d + 1)
  let ν := rieszMeasure α hα0
  have hP_meas : ∀ i, MeasurableSet (P ⁻¹' {i}) := by
    intro i
    have hfun : P = ψ ∘ (fun x (u : coordBox (d + 1) R) => gridBin T (G.coord u.1 x)) :=
      funext hP_eq
    rw [hfun]
    have hgrid : Measurable (fun x (u : coordBox (d + 1) R) => gridBin T (G.coord u.1 x)) :=
      measurable_pi_iff.mpr fun u =>
        (measurable_to_countable' fun k => gridBin_measurable T k).comp (G.coord_meas u.1)
    exact ((measurable_of_finite ψ).comp hgrid) (MeasurableSet.singleton i)
  -- Show `dynEntropyZr G.action P ≤ δ` for every `δ > 0`, and `0 ≤ dynEntropyZr G.action P`.
  have hle_all : ∀ δ : ℝ, 0 < δ → dynEntropyZr G.action P ≤ δ := by
    intro δ hδ
    obtain ⟨ε, hε0, hε1, hcond_lt⟩ := exists_eps_discCondEntropy_lt hα0 G R T ψ hδ
    let μZ0 : Measure (coordBox (d + 1) R → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    have : IsProbabilityMeasure μZ0 := by unfold μZ0; infer_instance
    let C₀ : ℝ := discCondEntropy (μ.prod μZ0)
      (fun p => ψ (fun u => gridBin T (G.coord u.1 p.1)))
      (fun p => ψ (fun u => gridBin T (G.coord u.1 p.1 + Real.sqrt ε * p.2 u)))
    -- For every `N ≥ 1`, bound `shannonEntropy μ (partitionJoin G.action B_N P) / B_N.card`.
    have hstep : ∀ N : ℕ, R + 1 ≤ N →
        let B := (lexFolnerBox d N).image Multiplicative.ofAdd
        let L := 2 * N + 2 * R + 1
        shannonEntropy μ (partitionJoin G.action B P) / (B.card : ℝ) ≤
          (2 : ℝ) ^ (d + 2) *
            ((1 / (L : ℝ) ^ (d + 1)) *
              Real.log (Matrix.det (1 + ε⁻¹ • kroneckerPow (toeplitzCov ν L) (d + 1)))) + C₀ := by
      intro N hN B L
      -- Cardinality of `B = lexFolnerBox d N` is `(2*N + 1)^d * N > 0`.
      have hB_card : B.card = (2 * N + 1) ^ d * N := by
        have hinj : Function.Injective (Multiplicative.ofAdd : (Fin (d + 1) → ℤ) → _) :=
          Multiplicative.ofAdd.injective
        rw [Finset.card_image_of_injective _ hinj]
        unfold lexFolnerBox
        rw [Fintype.card_piFinset]
        have hsplit := Fin.prod_univ_castSucc (n := d) (fun j : Fin (d + 1) =>
          (if j.1 = d then Finset.Ico (0 : ℤ) (N : ℤ) else Finset.Icc (-(N : ℤ)) (N : ℤ)).card)
        rw [hsplit]
        have hlast : (Fin.last d).1 = d := rfl
        have hcast : ∀ j : Fin d, (Fin.castSucc j).1 ≠ d := fun j => Nat.ne_of_lt j.2
        simp only [hlast, ↓reduceIte, Int.card_Ico, sub_zero, Int.toNat_natCast]
        have hprod : ∏ j : Fin d,
            (if (Fin.castSucc j).1 = d then Finset.Ico (0 : ℤ) (N : ℤ)
             else Finset.Icc (-(N : ℤ)) (N : ℤ)).card = (2 * N + 1) ^ d := by
          have heq : ∀ j : Fin d,
              (if (Fin.castSucc j).1 = d then Finset.Ico (0 : ℤ) (N : ℤ)
               else Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
            intro j
            simp only [hcast j, ↓reduceIte, Int.card_Icc]
            omega
          simp_rw [heq]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod]
      have hB_pos : (0 : ℝ) < (B.card : ℝ) := by
        have hNpos : 0 < N := by omega
        rw [hB_card]; positivity
      -- Index the enlarged cube `[-N - R, N + R]^{d+1}` by `m := Fin (d + 1) → Fin L`.
      let m := Fin (d + 1) → Fin L
      let boxMap : m → (Fin (d + 1) → ℤ) := fun i c => (i c : ℤ) - ((N + R : ℕ) : ℤ)
      -- Embed `g + u` (for `g ∈ B`, `u ∈ coordBox (d+1) R`) into `m`.
      let embed (g : B) (u : coordBox (d + 1) R) : m := fun c =>
        ⟨((Multiplicative.toAdd g.1 c + u.1 c) + ((N + R : ℕ) : ℤ)).toNat, by
          have hg := g.2
          rcases Finset.mem_image.mp hg with ⟨v, hv, hvg⟩
          have hv' : Multiplicative.toAdd g.1 = v := by rw [← hvg]; rfl
          rw [hv']
          have hvc := (Fintype.mem_piFinset.mp hv) c
          have huc := (Fintype.mem_piFinset.mp u.2) c
          simp only [Finset.mem_Icc] at huc
          have hvb : -(N : ℤ) ≤ v c ∧ v c ≤ (N : ℤ) := by
            split_ifs at hvc with hc
            · simp only [Finset.mem_Ico] at hvc; omega
            · simp only [Finset.mem_Icc] at hvc; exact hvc
          dsimp only [L]
          omega⟩
      have hembed_eq : ∀ (g : B) (u : coordBox (d + 1) R),
          boxMap (embed g u) = Multiplicative.toAdd g.1 + u.1 := by
        intro g u
        funext c
        have hg := g.2
        rcases Finset.mem_image.mp hg with ⟨v, hv, hvg⟩
        have hv' : Multiplicative.toAdd g.1 = v := by rw [← hvg]; rfl
        have hvc := (Fintype.mem_piFinset.mp hv) c
        have huc := (Fintype.mem_piFinset.mp u.2) c
        simp only [Finset.mem_Icc] at huc
        have hvb : -(N : ℤ) ≤ v c ∧ v c ≤ (N : ℤ) := by
          split_ifs at hvc with hc
          · simp only [Finset.mem_Ico] at hvc; omega
          · simp only [Finset.mem_Icc] at hvc; exact hvc
        simp only [boxMap, embed, Pi.add_apply, hv']
        omega
      -- Identify covariance matrix on `boxMap` with `kroneckerPow (toeplitzCov ν L) (d + 1)`.
      let S := kroneckerPow (toeplitzCov ν L) (d + 1)
      have hcov_S : (Matrix.of fun i j : m => (fourierCoeffTorus σ (boxMap i - boxMap j)).re) = S := by
        ext i j
        simp only [Matrix.of_apply, S, kroneckerPow, σ, fourierCoeffTorus_rieszProductMeasure]
        have hre : (∏ c : Fin (d + 1), (rieszTargetCoeff α ((boxMap i - boxMap j) c) : ℂ)).re =
            ∏ c : Fin (d + 1), rieszTargetCoeff α ((boxMap i - boxMap j) c) := by
          rw [← Complex.ofReal_prod, Complex.ofReal_re]
        rw [hre]
        refine Finset.prod_congr rfl fun c _ => ?_
        have hdiff : (boxMap i - boxMap j) c = (i c : ℤ) - (j c : ℤ) := by
          simp only [Pi.sub_apply, boxMap]; ring
        rw [hdiff]
        unfold toeplitzCov
        simp only [Matrix.of_apply, ν, integral_fourier_rieszMeasure, Complex.ofReal_re]
      have hS_psd : S.PosSemidef := by
        have hlaw := stationaryGaussianAction_law_eq (rieszProductMeasure_map_neg α hα0 (d + 1)) G boxMap
        rw [hcov_S] at hlaw
        -- Directly from `torusCovMat_posSemidef`!
        let I : Finset (Fin (d + 1) → ℤ) := Finset.univ.image boxMap
        let eIdx : m → I := fun i => ⟨boxMap i, Finset.mem_image_of_mem boxMap (Finset.mem_univ i)⟩
        have hsub : S = (torusCovMat σ I).submatrix eIdx eIdx := by
          rw [← hcov_S]; ext i j; rfl
        rw [hsub]
        exact (torusCovMat_posSemidef (rieszProductMeasure_map_neg α hα0 (d + 1)) I).submatrix eIdx
      -- Define `A_box : (m → ℝ) → (B → ι)` realizing `partitionJoin G.action B P`.
      let A_box : (m → ℝ) → (B → ι) := fun y g => ψ (fun u => gridBin T (y (embed g u)))
      have hA_box_meas : ∀ f : B → ι, MeasurableSet (A_box ⁻¹' {f}) := fun f => by
        have hm : Measurable A_box := by
          refine measurable_pi_iff.mpr fun g => ?_
          have hgrid : Measurable (fun y : m → ℝ => fun u : coordBox (d + 1) R => gridBin T (y (embed g u))) :=
            measurable_pi_iff.mpr fun u =>
              (measurable_to_countable' fun k => gridBin_measurable T k).comp
                (measurable_pi_apply (embed g u))
          exact (measurable_of_finite ψ).comp hgrid
        exact hm (MeasurableSet.singleton f)
      let μU : Measure (m → ℝ) := (multivariateGaussian 0 S).map (MeasurableEquiv.toLp 2 (m → ℝ)).symm
      let μZ : Measure (m → ℝ) := Measure.pi (fun _ : m => gaussianReal 0 1)
      have : IsProbabilityMeasure μU :=
        ⟨by unfold μU; rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
      have : IsProbabilityMeasure μZ := by unfold μZ; infer_instance
      have hlaw_U : μ.map (fun x (i : m) => G.coord (boxMap i) x) = μU := by
        have h := stationaryGaussianAction_law_eq (rieszProductMeasure_map_neg α hα0 (d + 1)) G boxMap
        rwa [hcov_S] at h
      -- `shannonEntropy μ (partitionJoin G.action B P) = shannonEntropy (μU.prod μZ) (fun p => A_box p.1)`.
      have hH_eq : shannonEntropy μ (partitionJoin G.action B P) =
          shannonEntropy (μU.prod μZ) (fun p => A_box p.1) := by
        unfold shannonEntropy
        refine Finset.sum_congr rfl fun f _ => ?_
        congr 1
        have hpre_prod : (fun p : (m → ℝ) × (m → ℝ) => A_box p.1) ⁻¹' {f} = (A_box ⁻¹' {f}) ×ˢ Set.univ := by
          ext p; simp
        rw [Measure.real, Measure.real, hpre_prod, Measure.prod_prod, measure_univ, mul_one, ← hlaw_U,
            Measure.map_apply (measurable_pi_iff.mpr fun i => G.coord_meas (boxMap i)) (hA_box_meas f)]
        congr 2
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, partitionJoin, A_box, funext_iff]
        refine forall_congr' fun g => ?_
        have hshift : P (G.action.act g.1 x) =
            ψ (fun u => gridBin T (G.coord (boxMap (embed g u)) x)) := by
          rw [hP_eq]
          congr 1; funext u; congr 1
          have h1 := G.shift_eq u.1 (Multiplicative.toAdd g.1) x
          simp only [ofAdd_toAdd] at h1
          rw [h1, hembed_eq g u, add_comm u.1]
        rw [hshift]
      -- Split `H(A_box U) = I(A_box U; A_box (U + √ε Z)) + H(A_box U | A_box (U + √ε Z))`.
      have hA1_meas : ∀ f, MeasurableSet ((fun p : (m → ℝ) × (m → ℝ) => A_box p.1) ⁻¹' {f}) :=
        fun f => (hA_box_meas f).preimage measurable_fst
      have hA2_meas : ∀ f, MeasurableSet ((fun p : (m → ℝ) × (m → ℝ) =>
          A_box (p.1 + Real.sqrt ε • p.2)) ⁻¹' {f}) :=
        fun f => (hA_box_meas f).preimage (by fun_prop)
      have hsplit_H := shannonEntropy_eq_discMutualInfo_add_discCondEntropy (μU.prod μZ) hA1_meas hA2_meas
      have hMI_le := discMutualInfo_multivariateGaussian_le hS_psd hε0 hA_box_meas hA_box_meas
      -- Subadditivity of `discCondEntropy` across `g ∈ B`!
      have hcond_le : discCondEntropy (μU.prod μZ)
          (fun p => A_box p.1) (fun p => A_box (p.1 + Real.sqrt ε • p.2)) ≤
          (B.card : ℝ) * C₀ := by
        -- Apply `discCondEntropy_pi_le_sum` on `B`.
        let Ag : Multiplicative (Fin (d + 1) → ℤ) → ((m → ℝ) × (m → ℝ)) → ι := fun g p =>
          if hg : g ∈ B then ψ (fun u => gridBin T (p.1 (embed ⟨g, hg⟩ u))) else Classical.arbitrary ι
        let Bg : Multiplicative (Fin (d + 1) → ℤ) → ((m → ℝ) × (m → ℝ)) → ι := fun g p =>
          if hg : g ∈ B then
            ψ (fun u => gridBin T (p.1 (embed ⟨g, hg⟩ u) + Real.sqrt ε * p.2 (embed ⟨g, hg⟩ u)))
          else Classical.arbitrary ι
        have hAg_meas : ∀ g ∈ B, ∀ i, MeasurableSet (Ag g ⁻¹' {i}) := by
          intro g hg i
          have hfun : Ag g = fun p => ψ (fun u => gridBin T (p.1 (embed ⟨g, hg⟩ u))) := by
            ext p; simp [Ag, hg]
          rw [hfun]
          have hgrid : Measurable (fun p : (m → ℝ) × (m → ℝ) =>
              fun u : coordBox (d + 1) R => gridBin T (p.1 (embed ⟨g, hg⟩ u))) :=
            measurable_pi_iff.mpr fun u =>
              (measurable_to_countable' fun k => gridBin_measurable T k).comp
                ((measurable_pi_apply _).comp measurable_fst)
          exact ((measurable_of_finite ψ).comp hgrid) (MeasurableSet.singleton i)
        have hBg_meas : ∀ g ∈ B, ∀ j, MeasurableSet (Bg g ⁻¹' {j}) := by
          intro g hg j
          have hfun : Bg g = fun p =>
              ψ (fun u => gridBin T (p.1 (embed ⟨g, hg⟩ u) + Real.sqrt ε * p.2 (embed ⟨g, hg⟩ u))) := by
            ext p; simp [Bg, hg]
          rw [hfun]
          have hgrid : Measurable (fun p : (m → ℝ) × (m → ℝ) =>
              fun u : coordBox (d + 1) R =>
                gridBin T (p.1 (embed ⟨g, hg⟩ u) + Real.sqrt ε * p.2 (embed ⟨g, hg⟩ u))) :=
            measurable_pi_iff.mpr fun u =>
              (measurable_to_countable' fun k => gridBin_measurable T k).comp
                (((measurable_pi_apply _).comp measurable_fst).add
                  (measurable_const.mul ((measurable_pi_apply _).comp measurable_snd)))
          exact ((measurable_of_finite ψ).comp hgrid) (MeasurableSet.singleton j)
        have hsub := discCondEntropy_pi_le_sum (μU.prod μZ) B Ag Bg hAg_meas hBg_meas
        have hfun1 : (fun p (g : B) => Ag g.1 p) = fun p => A_box p.1 := by
          ext p g; simp [Ag, g.2, A_box]
        have hfun2 : (fun p (g : B) => Bg g.1 p) = fun p => A_box (p.1 + Real.sqrt ε • p.2) := by
          ext p g; simp [Bg, g.2, A_box]
        rw [hfun1, hfun2] at hsub
        -- Each term `discCondEntropy (μU.prod μZ) (Ag g) (Bg g)` equals `C₀` by stationarity!
        have heach : ∀ g ∈ B, discCondEntropy (μU.prod μZ) (Ag g) (Bg g) = C₀ := by
          intro g hg
          -- Project `(U, Z)` on `m` to `(coordBox (d+1) R → ℝ) × (coordBox (d+1) R → ℝ)` via `u ↦ embed ⟨g, hg⟩ u`.
          let proj_g : (m → ℝ) → (coordBox (d + 1) R → ℝ) := fun y u => y (embed ⟨g, hg⟩ u)
          have hproj_meas : Measurable proj_g :=
            measurable_pi_iff.mpr fun u => measurable_pi_apply (embed ⟨g, hg⟩ u)
          have hembed_inj : Function.Injective (embed ⟨g, hg⟩) := by
            intro u₁ u₂ heq
            have h1 := congrArg boxMap heq
            rw [hembed_eq, hembed_eq] at h1
            exact Subtype.ext (add_left_cancel h1)
          have hcoord_meas : Measurable (fun x (u : coordBox (d + 1) R) => G.coord u.1 x) :=
            measurable_pi_iff.mpr fun u => G.coord_meas u.1
          -- Push `μU` by `proj_g` equals push `μ` by `fun x u => G.coord u.1 x`!
          have hmap_U : μU.map proj_g = μ.map (fun x (u : coordBox (d + 1) R) => G.coord u.1 x) := by
            rw [← hlaw_U, Measure.map_map hproj_meas (measurable_pi_iff.mpr fun i => G.coord_meas (boxMap i))]
            have hcomp_g : proj_g ∘ (fun x (i : m) => G.coord (boxMap i) x) =
                (fun x (u : coordBox (d + 1) R) => G.coord u.1 x) ∘ (G.action.act g) := by
              ext x u
              simp only [Function.comp_apply, proj_g, hembed_eq ⟨g, hg⟩ u]
              have h1 := G.shift_eq u.1 (Multiplicative.toAdd g) x
              rw [ofAdd_toAdd] at h1
              rw [h1, add_comm u.1]
            rw [hcomp_g, ← Measure.map_map hcoord_meas (G.action.mp g).measurable, (G.action.mp g).map_eq]
          -- Push `μZ` by `proj_g` equals `μZ0` (since `embed ⟨g, hg⟩` is injective)!
          have hmap_Z : μZ.map proj_g = μZ0 := by
            unfold μZ0
            symm
            refine Measure.pi_eq fun s hs => ?_
            rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
            have hpre : proj_g ⁻¹' Set.univ.pi s =
                Set.univ.pi (fun i : m => if h : ∃ u, embed ⟨g, hg⟩ u = i then s h.choose else Set.univ) := by
              ext y
              simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, proj_g]
              constructor
              · intro hy i
                split_ifs with h
                · have heq : y i = y (embed ⟨g, hg⟩ h.choose) := congrArg y h.choose_spec.symm
                  rw [heq]; exact hy h.choose
                · trivial
              · intro hy u
                have hex : ∃ u', embed ⟨g, hg⟩ u' = embed ⟨g, hg⟩ u := ⟨u, rfl⟩
                have h1 := hy (embed ⟨g, hg⟩ u)
                simp only [hex, ↓reduceDIte] at h1
                have heq : hex.choose = u := hembed_inj hex.choose_spec
                rwa [heq] at h1
            rw [hpre, Measure.pi_pi]
            -- Product over `m` collapses to product over `range (embed ⟨g, hg⟩) ≃ coordBox (d+1) R`.
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : m => ∃ u, embed ⟨g, hg⟩ u = i)]
            have hrest1 : ∏ i ∈ Finset.univ.filter (fun i : m => ¬ ∃ u, embed ⟨g, hg⟩ u = i),
                (gaussianReal 0 1) (if h : ∃ u, embed ⟨g, hg⟩ u = i then s h.choose else Set.univ) = 1 := by
              refine Finset.prod_eq_one fun i hi => ?_
              have hnot := (Finset.mem_filter.mp hi).2
              simp [hnot]
            rw [hrest1, mul_one]
            refine Finset.prod_nbij' (fun i => if h : ∃ u, embed ⟨g, hg⟩ u = i then h.choose else
              ⟨0, Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ⟨by simp, by simp⟩⟩)
              (embed ⟨g, hg⟩) ?_ ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
            · intro i hi
              have hex := (Finset.mem_filter.mp hi).2
              simp only [hex, ↓reduceDIte, hex.choose_spec]
            · intro u _
              have hex : ∃ u', embed ⟨g, hg⟩ u' = embed ⟨g, hg⟩ u := ⟨u, rfl⟩
              simp only [hex, ↓reduceDIte]
              exact hembed_inj hex.choose_spec
            · intro i hi
              have hex := (Finset.mem_filter.mp hi).2
              simp only [hex, ↓reduceDIte]
          -- Push `(μU.prod μZ)` by `Prod.map proj_g proj_g` equals push `(μ.prod μZ0)` by `Prod.map (coord) id`!
          have hjoint : (μU.prod μZ).map (Prod.map proj_g proj_g) =
              (μ.prod μZ0).map (Prod.map (fun x (u : coordBox (d + 1) R) => G.coord u.1 x) id) := by
            rw [← Measure.map_prod_map μU μZ hproj_meas hproj_meas,
                ← Measure.map_prod_map μ μZ0 hcoord_meas measurable_id,
                Measure.map_id, hmap_U, hmap_Z]
          -- Now compare every cell measure in `discCondEntropy`!
          let ψ1 : (coordBox (d + 1) R → ℝ) × (coordBox (d + 1) R → ℝ) → ι :=
            fun q => ψ (fun u => gridBin T (q.1 u))
          let ψ2 : (coordBox (d + 1) R → ℝ) × (coordBox (d + 1) R → ℝ) → ι :=
            fun q => ψ (fun u => gridBin T (q.1 u + Real.sqrt ε * q.2 u))
          have hψ1_m : ∀ i, MeasurableSet (ψ1 ⁻¹' {i}) := fun i => by
            have hm : Measurable ψ1 := (measurable_of_finite ψ).comp
              (measurable_pi_iff.mpr fun u =>
                (measurable_to_countable' fun k => gridBin_measurable T k).comp
                  ((measurable_pi_apply u).comp measurable_fst))
            exact hm (MeasurableSet.singleton i)
          have hψ2_m : ∀ j, MeasurableSet (ψ2 ⁻¹' {j}) := fun j => by
            have hm : Measurable ψ2 := (measurable_of_finite ψ).comp
              (measurable_pi_iff.mpr fun u =>
                (measurable_to_countable' fun k => gridBin_measurable T k).comp
                  (((measurable_pi_apply u).comp measurable_fst).add
                    (measurable_const.mul ((measurable_pi_apply u).comp measurable_snd))))
            exact hm (MeasurableSet.singleton j)
          have hcell1 : ∀ j, (μU.prod μZ).real (Bg g ⁻¹' {j}) =
              (μ.prod μZ0).real ((fun p => ψ (fun u => gridBin T (G.coord u.1 p.1 + Real.sqrt ε * p.2 u))) ⁻¹' {j}) := by
            intro j
            have h1 := congrArg (fun ν : Measure _ => ν.real (ψ2 ⁻¹' {j})) hjoint
            simp only [Measure.real] at h1 ⊢
            rw [Measure.map_apply (hproj_meas.prodMap hproj_meas) (hψ2_m j),
                Measure.map_apply (hcoord_meas.prodMap measurable_id) (hψ2_m j)] at h1
            have hL : Prod.map proj_g proj_g ⁻¹' (ψ2 ⁻¹' {j}) = Bg g ⁻¹' {j} := by
              ext p; simp [Bg, hg, ψ2, proj_g]
            have hR : Prod.map (fun x (u : coordBox (d + 1) R) => G.coord u.1 x) id ⁻¹' (ψ2 ⁻¹' {j}) =
                (fun p => ψ (fun u => gridBin T (G.coord u.1 p.1 + Real.sqrt ε * p.2 u))) ⁻¹' {j} := by
              ext p; simp [ψ2]
            rw [hL, hR] at h1
            exact h1
          have hcell2 : ∀ i j, (μU.prod μZ).real (Ag g ⁻¹' {i} ∩ Bg g ⁻¹' {j}) =
              (μ.prod μZ0).real
                ((fun p => ψ (fun u => gridBin T (G.coord u.1 p.1))) ⁻¹' {i} ∩
                 (fun p => ψ (fun u => gridBin T (G.coord u.1 p.1 + Real.sqrt ε * p.2 u))) ⁻¹' {j}) := by
            intro i j
            have h1 := congrArg (fun ν : Measure _ => ν.real (ψ1 ⁻¹' {i} ∩ ψ2 ⁻¹' {j})) hjoint
            simp only [Measure.real] at h1 ⊢
            rw [Measure.map_apply (hproj_meas.prodMap hproj_meas) ((hψ1_m i).inter (hψ2_m j)),
                Measure.map_apply (hcoord_meas.prodMap measurable_id)
                  ((hψ1_m i).inter (hψ2_m j))] at h1
            have hL : Prod.map proj_g proj_g ⁻¹' (ψ1 ⁻¹' {i} ∩ ψ2 ⁻¹' {j}) =
                Ag g ⁻¹' {i} ∩ Bg g ⁻¹' {j} := by
              ext p; simp [Ag, Bg, hg, ψ1, ψ2, proj_g]
            have hR : Prod.map (fun x (u : coordBox (d + 1) R) => G.coord u.1 x) id ⁻¹'
                  (ψ1 ⁻¹' {i} ∩ ψ2 ⁻¹' {j}) =
                (fun p => ψ (fun u => gridBin T (G.coord u.1 p.1))) ⁻¹' {i} ∩
                (fun p => ψ (fun u => gridBin T (G.coord u.1 p.1 + Real.sqrt ε * p.2 u))) ⁻¹' {j} := by
              ext p; simp [ψ1, ψ2]
            rw [hL, hR] at h1
            exact h1
          unfold C₀ discCondEntropy
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcell1 j]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcell2 i j]
        calc
          discCondEntropy (μU.prod μZ) (fun p => A_box p.1) (fun p => A_box (p.1 + Real.sqrt ε • p.2))
              ≤ ∑ g ∈ B, discCondEntropy (μU.prod μZ) (Ag g) (Bg g) := hsub
          _ = ∑ _g ∈ B, C₀ := Finset.sum_congr rfl heach
          _ = (B.card : ℝ) * C₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      -- Combine: `(1 / 2) * log det(...) / B.card ≤ 2^(d+2) * ((1 / L^(d+1)) * log det(...))`.
      have hL_ratio : (L : ℝ) ^ (d + 1) / (B.card : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
        rw [hB_card, Nat.cast_mul, Nat.cast_pow]
        push_cast
        have hL_le1 : (L : ℝ) ≤ 2 * (2 * (N : ℝ) + 1) := by
          dsimp only [L]; push_cast; linarith [show (R : ℝ) + 1 ≤ (N : ℝ) by exact_mod_cast hN]
        have hL_le2 : (L : ℝ) ≤ 4 * (N : ℝ) := by
          dsimp only [L]; push_cast; linarith [show (R : ℝ) + 1 ≤ (N : ℝ) by exact_mod_cast hN]
        have hpow : (L : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 2) * ((2 * (N : ℝ) + 1) ^ d * (N : ℝ)) := by
          rw [pow_succ (L : ℝ) d]
          have h1 : (L : ℝ) ^ d ≤ (2 * (2 * (N : ℝ) + 1)) ^ d :=
            pow_le_pow_left₀ (by positivity) hL_le1 d
          rw [mul_pow] at h1
          have h2 : (L : ℝ) ^ d * (L : ℝ) ≤ (2 : ℝ) ^ d * (2 * (N : ℝ) + 1) ^ d * (4 * (N : ℝ)) :=
            mul_le_mul h1 hL_le2 (by positivity) (by positivity)
          have h4 : (2 : ℝ) ^ d * (2 * (N : ℝ) + 1) ^ d * (4 * (N : ℝ)) =
              (2 : ℝ) ^ (d + 2) * ((2 * (N : ℝ) + 1) ^ d * (N : ℝ)) := by ring
          linarith
        have hden : (0 : ℝ) < (2 * (N : ℝ) + 1) ^ d * (N : ℝ) := by
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          positivity
        exact (div_le_iff₀ hden).mpr hpow
      have hlog_nonneg : 0 ≤ Real.log (Matrix.det (1 + ε⁻¹ • S)) := by
        have hH := (toeplitzCov_posSemidef (rieszMeasure_map_neg α hα0) L).1
        rw [det_one_add_smul_kroneckerPow hH ε⁻¹ (d + 1)]
        refine Real.log_nonneg ?_
        have hprod1 : ∀ (s : Finset (Fin (d + 1) → Fin L)),
            1 ≤ ∏ i ∈ s, (1 + ε⁻¹ * ∏ c : Fin (d + 1), hH.eigenvalues (i c)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have hp : 0 ≤ ∏ c : Fin (d + 1), hH.eigenvalues (a c) :=
              Finset.prod_nonneg fun c _ =>
                (toeplitzCov_posSemidef (rieszMeasure_map_neg α hα0) L).eigenvalues_nonneg (a c)
            have ha1 : 1 ≤ 1 + ε⁻¹ * ∏ c : Fin (d + 1), hH.eigenvalues (a c) := by
              linarith [mul_nonneg (inv_nonneg.mpr hε0.le) hp]
            nlinarith
        exact hprod1 Finset.univ
      have hL_pos : (0 : ℝ) < (L : ℝ) ^ (d + 1) := by dsimp only [L]; positivity
      have hterm1 : ((1 / 2 : ℝ) * Real.log (Matrix.det (1 + ε⁻¹ • S))) / (B.card : ℝ) ≤
          (2 : ℝ) ^ (d + 2) * ((1 / (L : ℝ) ^ (d + 1)) * Real.log (Matrix.det (1 + ε⁻¹ • S))) := by
        have h1 : ((1 / 2 : ℝ) * Real.log (Matrix.det (1 + ε⁻¹ • S))) / (B.card : ℝ) ≤
            Real.log (Matrix.det (1 + ε⁻¹ • S)) / (B.card : ℝ) := by
          gcongr; linarith
        have h2 : Real.log (Matrix.det (1 + ε⁻¹ • S)) / (B.card : ℝ) =
            ((L : ℝ) ^ (d + 1) / (B.card : ℝ)) *
              ((1 / (L : ℝ) ^ (d + 1)) * Real.log (Matrix.det (1 + ε⁻¹ • S))) := by
          field_simp [hL_pos.ne', hB_pos.ne']
        rw [h2] at h1
        have hnn : 0 ≤ (1 / (L : ℝ) ^ (d + 1)) * Real.log (Matrix.det (1 + ε⁻¹ • S)) := by positivity
        exact le_trans h1 (mul_le_mul_of_nonneg_right hL_ratio hnn)
      have htotal : shannonEntropy μ (partitionJoin G.action B P) ≤
          (1 / 2 : ℝ) * Real.log (Matrix.det (1 + ε⁻¹ • S)) + (B.card : ℝ) * C₀ := by
        linarith
      calc
        shannonEntropy μ (partitionJoin G.action B P) / (B.card : ℝ)
            ≤ ((1 / 2 : ℝ) * Real.log (Matrix.det (1 + ε⁻¹ • S)) + (B.card : ℝ) * C₀) / (B.card : ℝ) := by
              gcongr
        _ = ((1 / 2 : ℝ) * Real.log (Matrix.det (1 + ε⁻¹ • S))) / (B.card : ℝ) + C₀ := by
              rw [add_div, mul_div_cancel_left₀ _ hB_pos.ne']
        _ ≤ (2 : ℝ) ^ (d + 2) *
              ((1 / (L : ℝ) ^ (d + 1)) * Real.log (Matrix.det (1 + ε⁻¹ • S))) + C₀ := by
              linarith
    -- Pass to `limsup` as `N → ∞`!
    have hkron := kroneckerPow_toeplitzCov_log_det_tendsto_zero
      (rieszMeasure_map_neg α hα0) (rieszMeasure_mutuallySingular_volume hα0 hα1)
      (Nat.succ_pos d) hε0 hε1
    have hL_tend : Tendsto (fun N : ℕ => 2 * N + 2 * R + 1) atTop atTop :=
      tendsto_atTop_mono (fun N : ℕ => show N ≤ 2 * N + 2 * R + 1 by omega) tendsto_id
    have hupper_tend : Tendsto (fun N : ℕ =>
        (2 : ℝ) ^ (d + 2) *
          ((1 / ((2 * N + 2 * R + 1 : ℕ) : ℝ) ^ (d + 1)) *
            Real.log (Matrix.det (1 + ε⁻¹ • kroneckerPow (toeplitzCov ν (2 * N + 2 * R + 1)) (d + 1)))) + C₀)
        atTop (nhds C₀) := by
      have h1 := (hkron.comp hL_tend).const_mul ((2 : ℝ) ^ (d + 2))
      simpa [Function.comp_def, mul_zero, zero_add] using h1.add_const C₀
    unfold dynEntropyZr
    have hev : ∀ᶠ N : ℕ in atTop,
        (let B := (lexFolnerBox d N).image Multiplicative.ofAdd
         if B.card = 0 then (0 : ℝ)
         else shannonEntropy μ (partitionJoin G.action B P) / (B.card : ℝ)) ≤
        (2 : ℝ) ^ (d + 2) *
          ((1 / ((2 * N + 2 * R + 1 : ℕ) : ℝ) ^ (d + 1)) *
            Real.log (Matrix.det (1 + ε⁻¹ • kroneckerPow (toeplitzCov ν (2 * N + 2 * R + 1)) (d + 1)))) + C₀ := by
      refine Filter.eventually_atTop.mpr ⟨R + 1, fun N hN => ?_⟩
      dsimp only
      have hne0 : ((lexFolnerBox d N).image Multiplicative.ofAdd).card ≠ 0 := by
        have hpos : 0 < ((lexFolnerBox d N).image Multiplicative.ofAdd).card := by
          refine Finset.card_pos.mpr ⟨Multiplicative.ofAdd 0, Finset.mem_image_of_mem _ ?_⟩
          refine Fintype.mem_piFinset.mpr fun c => ?_
          split_ifs
          · exact Finset.mem_Ico.mpr ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast (by omega : 0 < N)⟩
          · exact Finset.mem_Icc.mpr ⟨by simp, by simp⟩
        omega
      simp only [hne0, ↓reduceIte]
      exact hstep N hN
    have hbd_lo : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ =>
        let B := (lexFolnerBox d N).image Multiplicative.ofAdd
        if B.card = 0 then (0 : ℝ)
        else shannonEntropy μ (partitionJoin G.action B P) / (B.card : ℝ)) := by
      refine isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun N => ?_
      dsimp only
      split_ifs
      · exact le_rfl
      · exact div_nonneg (shannonEntropy_nonneg μ _) (Nat.cast_nonneg _)
    have hlim_le := limsup_le_of_le hbd_lo
      (Filter.Eventually.mp (hupper_tend.eventually (gt_mem_nhds hcond_lt))
        (hev.mono fun N h1 h2 => le_trans h1 h2.le))
    exact hlim_le
  have hge0 : 0 ≤ dynEntropyZr G.action P := by
    unfold dynEntropyZr
    have hbd_hi : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ =>
        let B := (lexFolnerBox d N).image Multiplicative.ofAdd
        if B.card = 0 then (0 : ℝ)
        else shannonEntropy μ (partitionJoin G.action B P) / (B.card : ℝ)) := by
      refine isBoundedUnder_of ⟨Real.log (Fintype.card ι : ℝ), fun N => ?_⟩
      dsimp only
      split_ifs with h0
      · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
      · have hBpos : (0 : ℝ) < (((lexFolnerBox d N).image Multiplicative.ofAdd).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hle := shannonEntropy_le_log_card μ (A := partitionJoin G.action
          ((lexFolnerBox d N).image Multiplicative.ofAdd) P) (fun f => by
          have : partitionJoin G.action ((lexFolnerBox d N).image Multiplicative.ofAdd) P ⁻¹' {f} =
              ⋂ g : ((lexFolnerBox d N).image Multiplicative.ofAdd),
                (G.action.act g.1) ⁻¹' (P ⁻¹' {f g}) := by
            ext x; simp [partitionJoin, funext_iff]
          rw [this]
          exact MeasurableSet.iInter fun g => (hP_meas (f g)).preimage (G.action.mp g.1).measurable)
        rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.log_pow] at hle
        exact (div_le_iff₀ hBpos).mpr (by linarith)
    have hle0 : ∀ N : ℕ, (0 : ℝ) ≤
        let B := (lexFolnerBox d N).image Multiplicative.ofAdd
        if B.card = 0 then (0 : ℝ)
        else shannonEntropy μ (partitionJoin G.action B P) / (B.card : ℝ) := by
      intro N
      dsimp only
      split_ifs
      · exact le_rfl
      · exact div_nonneg (shannonEntropy_nonneg μ _) (Nat.cast_nonneg _)
    exact le_limsup_of_frequently_le (Filter.Frequently.of_forall hle0) hbd_hi
  by_contra hne
  have hpos : 0 < dynEntropyZr G.action P := lt_of_le_of_ne hge0 (Ne.symm hne)
  linarith [hle_all (dynEntropyZr G.action P / 2) (half_pos hpos)]

/-! ### 8. Approximation by Coordinate-Grid Partitions & Zero Entropy for ALL Finite Partitions -/

/-- Carathéodory algebra approximation lemma: if a Boolean algebra `𝒜` of measurable sets
generates `mX` and `μ` is a finite measure, every measurable set can be approximated in
`μ.real (symmDiff · ·)` arbitrarily closely by elements of `𝒜`. -/
private lemma exists_mem_algebra_symmDiff_lt {X : Type*} {mX : MeasurableSpace X}
    {μ : Measure X} [IsFiniteMeasure μ]
    (𝒜 : Set (Set X))
    (h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A)
    (h𝒜_empty : ∅ ∈ 𝒜)
    (h𝒜_compl : ∀ A ∈ 𝒜, Aᶜ ∈ 𝒜)
    (h𝒜_union : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∪ B ∈ 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = mX)
    {E : Set X} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A ∈ 𝒜, μ.real (symmDiff E A) < δ := by
  let ℳ : MeasurableSpace X :=
    { MeasurableSet' := fun E => MeasurableSet E ∧ ∀ δ : ℝ, 0 < δ → ∃ A ∈ 𝒜, μ.real (symmDiff E A) < δ
      measurableSet_empty := ⟨MeasurableSet.empty, fun δ hδ => ⟨∅, h𝒜_empty, by simp [hδ]⟩⟩
      measurableSet_compl := fun E ⟨hEm, hEapp⟩ => ⟨hEm.compl, fun δ hδ => by
        obtain ⟨A, hA, hlt⟩ := hEapp δ hδ
        refine ⟨Aᶜ, h𝒜_compl A hA, ?_⟩
        rwa [symmDiff_compl_compl_t]⟩
      measurableSet_iUnion := fun f hf => ⟨MeasurableSet.iUnion fun n => (hf n).1, fun δ hδ => by
        -- Partial unions `U_N = ⋃_{n < N} f n` increase to `U = ⋃ n, f n`.
        let U : Set X := ⋃ n : ℕ, f n
        let UN : ℕ → Set X := fun N => ⋃ n < N, f n
        have hUN_mono : Monotone UN := fun m n hmn x hx => by
          simp only [UN, Set.mem_iUnion] at hx ⊢
          rcases hx with ⟨k, hk, hxk⟩
          exact ⟨k, lt_of_lt_of_le hk hmn, hxk⟩
        have hUN_union : (⋃ N : ℕ, UN N) = U := by
          ext x
          simp only [UN, U, Set.mem_iUnion]
          exact ⟨fun ⟨_, k, _, hxk⟩ => ⟨k, hxk⟩, fun ⟨k, hxk⟩ => ⟨k + 1, k, Nat.lt_succ_self k, hxk⟩⟩
        have htend : Tendsto (fun N : ℕ => μ (UN N)) atTop (nhds (μ U)) := by
          rw [← hUN_union]
          exact tendsto_measure_iUnion_atTop hUN_mono
        have htend_real : Tendsto (fun N : ℕ => μ.real (UN N)) atTop (nhds (μ.real U)) :=
          (ENNReal.tendsto_toReal (measure_ne_top μ U)).comp htend
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          (htend_real.eventually (Metric.ball_mem_nhds (μ.real U) (half_pos hδ)))
        have htail : μ.real (U \ UN N) < δ / 2 := by
          have hsub : UN N ⊆ U := fun x hx => by
            simp only [UN, U, Set.mem_iUnion] at hx ⊢
            rcases hx with ⟨k, _, hxk⟩; exact ⟨k, hxk⟩
          have hUN_meas : MeasurableSet (UN N) :=
            MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => (hf k).1
          rw [measureReal_sdiff hsub hUN_meas (measure_ne_top μ U)]
          have hdist := hN N le_rfl
          rw [Real.dist_eq] at hdist
          have := (abs_lt.mp hdist).1
          linarith
        -- Approximate each `f k` (`k < N`) by `A k ∈ 𝒜` within `δ / (2 * (N + 1))`.
        have hexA : ∀ k : ℕ, ∃ A ∈ 𝒜, μ.real (symmDiff (f k) A) < δ / (2 * ((N : ℝ) + 1)) :=
          fun k => (hf k).2 _ (by positivity)
        choose A hA hAlt using hexA
        -- Finite union `B = ⋃ k ∈ Finset.range N, A k` is in `𝒜`.
        have hfin_union : ∀ (s : Finset ℕ), (⋃ k ∈ s, A k) ∈ 𝒜 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using h𝒜_empty
          | insert a s ha ih =>
            have : (⋃ k ∈ insert a s, A k) = A a ∪ (⋃ k ∈ s, A k) := by
              ext x; simp
            rw [this]
            exact h𝒜_union _ (hA a) _ ih
        refine ⟨⋃ k ∈ Finset.range N, A k, hfin_union (Finset.range N), ?_⟩
        have hsym_sub : symmDiff U (⋃ k ∈ Finset.range N, A k) ⊆
            (U \ UN N) ∪ (⋃ k ∈ Finset.range N, symmDiff (f k) (A k)) := by
          intro x hx
          rcases hx with ⟨hxU, hxnot⟩ | ⟨hxB, hxnot⟩
          · by_cases hxUN : x ∈ UN N
            · right
              simp only [UN, Set.mem_iUnion] at hxUN
              rcases hxUN with ⟨k, hk, hxk⟩
              refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, Or.inl ⟨hxk, ?_⟩⟩
              intro hxAk
              exact hxnot (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hxAk⟩)
            · left; exact ⟨hxU, hxUN⟩
          · right
            rcases Set.mem_iUnion₂.mp hxB with ⟨k, hk, hxAk⟩
            refine Set.mem_iUnion₂.mpr ⟨k, hk, Or.inr ⟨hxAk, ?_⟩⟩
            intro hxfk
            exact hxnot (Set.mem_iUnion.mpr ⟨k, hxfk⟩)
        have hfin_bound : μ.real (⋃ k ∈ Finset.range N, symmDiff (f k) (A k)) ≤
            ((N : ℝ) / ((N : ℝ) + 1)) * (δ / 2) := by
          calc
            μ.real (⋃ k ∈ Finset.range N, symmDiff (f k) (A k))
                ≤ ∑ k ∈ Finset.range N, μ.real (symmDiff (f k) (A k)) :=
                  measureReal_biUnion_finset_le _ _
            _ ≤ ∑ _k ∈ Finset.range N, (δ / (2 * ((N : ℝ) + 1))) :=
                  Finset.sum_le_sum fun k _ => (hAlt k).le
            _ = (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ = ((N : ℝ) / ((N : ℝ) + 1)) * (δ / 2) := by
                  field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
        have hratio_le : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        calc
          μ.real (symmDiff U (⋃ k ∈ Finset.range N, A k))
              ≤ μ.real ((U \ UN N) ∪ (⋃ k ∈ Finset.range N, symmDiff (f k) (A k))) :=
                measureReal_mono hsym_sub (measure_ne_top μ _)
          _ ≤ μ.real (U \ UN N) + μ.real (⋃ k ∈ Finset.range N, symmDiff (f k) (A k)) :=
                measureReal_union_le _ _
          _ < δ / 2 + 1 * (δ / 2) := by nlinarith
          _ = δ := by ring⟩ }
  have hle : mX ≤ ℳ := by
    rw [← hgen]
    refine MeasurableSpace.generateFrom_le fun A hA => ⟨h𝒜_meas A hA, fun δ hδ => ⟨A, hA, by simp [hδ]⟩⟩
  exact (hle E hE).2 δ hδ

/-- **Zero `ℤ^{d+1}`-entropy for ALL finite measurable partitions** of any stationary Gaussian
`ℤ^{d+1}`-action with Riesz product spectral measure `σ_dec = ν^{⊗ (d+1)}` (`0 < α < 1/2`). -/
theorem dynEntropyZr_eq_zero_of_riesz {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {d : ℕ} {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (G : StationaryGaussianAction (d + 1) X μ (rieszProductMeasure α hα0 (d + 1)))
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {P : X → ι} (hP : Measurable P) :
    dynEntropyZr G.action P = 0 := by
  classical
  by_cases hne_ι : IsEmpty ι
  · -- Vacuous if `ι` is empty (`X` must be empty, impossible since `IsProbabilityMeasure μ`).
    exfalso
    have : Nonempty X := Measure.nonempty_of_neZero μ
    exact hne_ι.false (P (Classical.arbitrary X))
  have : Nonempty ι := not_isEmpty_iff.mp hne_ι
  -- Define the Boolean algebra `𝒜` of coordinate-grid sets.
  let 𝒜 : Set (Set X) :=
    {A | ∃ (R : ℕ) (T : Finset ℝ) (S : Set (coordBox (d + 1) R → Fin (T.card + 1))),
      A = {x | (fun u => gridBin T (G.coord u.1 x)) ∈ S}}
  have h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A := by
    rintro A ⟨R, T, S, rfl⟩
    have hgrid : Measurable (fun x (u : coordBox (d + 1) R) => gridBin T (G.coord u.1 x)) :=
      measurable_pi_iff.mpr fun u =>
        (measurable_to_countable' fun k => gridBin_measurable T k).comp (G.coord_meas u.1)
    exact hgrid (MeasurableSet.of_discrete (s := S))
  have h𝒜_empty : ∅ ∈ 𝒜 := ⟨0, ∅, ∅, by ext x; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq]⟩
  have h𝒜_compl : ∀ A ∈ 𝒜, Aᶜ ∈ 𝒜 := by
    rintro A ⟨R, T, S, rfl⟩
    exact ⟨R, T, Sᶜ, by ext x; simp⟩
  -- Helper: refining `(R₁, T₁)` to `(R, T)` with `R₁ ≤ R` and `T₁ ⊆ T`.
  have h𝒜_refine : ∀ {R₁ R : ℕ} {T₁ T : Finset ℝ}, R₁ ≤ R → T₁ ⊆ T →
      ∀ S₁ : Set (coordBox (d + 1) R₁ → Fin (T₁.card + 1)),
        ∃ S : Set (coordBox (d + 1) R → Fin (T.card + 1)),
          {x | (fun u => gridBin T₁ (G.coord u.1 x)) ∈ S₁} =
          {x | (fun u => gridBin T (G.coord u.1 x)) ∈ S} := by
    intro R₁ R T₁ T hR hT S₁
    -- Wait: `gridBin T y` determines `gridBin T₁ y` because `T` is sorted, so `k = #{t ∈ T | t < y}`
    -- determines the exact set `{t ∈ T | t < y}` (the `k` smallest elements of `T`), hence `{t ∈ T₁ | t < y}`!
    let sortT : List ℝ := T.sort (· ≤ ·)
    have hbin_det : ∀ (y : ℝ) (t : ℝ), t ∈ T →
        (t < y ↔ (T.filter (· < t)).card < (gridBin T y).1) := by
      intro y t ht
      simp only [gridBin]
      constructor
      · intro hty
        refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter] at hs ⊢
          exact ⟨hs.1, lt_trans hs.2 hty⟩
        · have hmem : t ∈ T.filter (· < y) := Finset.mem_filter.mpr ⟨ht, hty⟩
          have := hsub hmem
          simp only [Finset.mem_filter, lt_self_iff_false, and_false] at this
      · intro hlt
        by_contra hnot
        push Not at hnot
        have hsub : T.filter (· < y) ⊆ T.filter (· < t) := fun s hs => by
          simp only [Finset.mem_filter] at hs ⊢
          exact ⟨hs.1, lt_of_lt_of_le hs.2 hnot⟩
        exact not_lt_of_ge (Finset.card_le_card hsub) hlt
    let projBin : Fin (T.card + 1) → Fin (T₁.card + 1) := fun k =>
      ⟨(T₁.filter (fun t => (T.filter (· < t)).card < k.1)).card,
        Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
    have hproj_eq : ∀ y : ℝ, projBin (gridBin T y) = gridBin T₁ y := by
      intro y
      apply Fin.ext
      dsimp only [projBin, gridBin]
      refine congrArg Finset.card (Finset.ext fun t => ?_)
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨ht1, h⟩; exact ⟨ht1, (hbin_det y t (hT ht1)).mpr h⟩
      · rintro ⟨ht1, h⟩; exact ⟨ht1, (hbin_det y t (hT ht1)).mp h⟩
    have hbox_sub : coordBox (d + 1) R₁ ⊆ coordBox (d + 1) R := by
      intro v hv
      refine Fintype.mem_piFinset.mpr fun c => ?_
      have hc := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hv) c)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let proj : (coordBox (d + 1) R → Fin (T.card + 1)) → (coordBox (d + 1) R₁ → Fin (T₁.card + 1)) :=
      fun f u => projBin (f ⟨u.1, hbox_sub u.2⟩)
    refine ⟨proj ⁻¹' S₁, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, proj]
    have hfun : (fun u : coordBox (d + 1) R₁ => projBin (gridBin T (G.coord u.1 x))) =
        (fun u : coordBox (d + 1) R₁ => gridBin T₁ (G.coord u.1 x)) :=
      funext fun u => hproj_eq (G.coord u.1 x)
    simp only [hfun]
  have h𝒜_union : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∪ B ∈ 𝒜 := by
    rintro A ⟨R₁, T₁, S₁, rfl⟩ B ⟨R₂, T₂, S₂, rfl⟩
    let R := max R₁ R₂
    let T := T₁ ∪ T₂
    obtain ⟨S₁', hS₁'⟩ := h𝒜_refine (le_max_left R₁ R₂) Finset.subset_union_left S₁
    obtain ⟨S₂', hS₂'⟩ := h𝒜_refine (le_max_right R₁ R₂) Finset.subset_union_right S₂
    refine ⟨R, T, S₁' ∪ S₂', ?_⟩
    rw [hS₁', hS₂']
    ext x; simp [R, T]
  have hgen : MeasurableSpace.generateFrom 𝒜 = mX := by
    refine le_antisymm (MeasurableSpace.generateFrom_le h𝒜_meas) ?_
    rw [← G.generates]
    refine iSup_le fun v => ?_
    rw [show (inferInstance : MeasurableSpace ℝ) = borel ℝ from BorelSpace.measurable_eq,
        borel_eq_generateFrom_Ioi, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ?_
    let R := vecSupNorm v
    have hv_mem : v ∈ coordBox (d + 1) R := by
      refine Fintype.mem_piFinset.mpr fun c => Finset.mem_Icc.mpr ?_
      have hle : (v c).natAbs ≤ R := Finset.le_sup (f := fun c => (v c).natAbs) (Finset.mem_univ c)
      omega
    refine ⟨R, {t}, {f | (f ⟨v, hv_mem⟩).1 = 1}, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, gridBin]
    by_cases htx : t < G.coord v x
    · simp [htx, Finset.filter_singleton]
    · simp [htx, Finset.filter_singleton]
  -- Now approximate `P` by a coordinate-grid partition `Q` within any `η > 0`!
  have hle_all : ∀ δ : ℝ, 0 < δ → dynEntropyZr G.action P ≤ δ := by
    intro δ hδ
    have hfano_lim : Tendsto (fun p : ℝ =>
        Real.negMulLog p + Real.negMulLog (1 - p) + p * Real.log (Fintype.card ι : ℝ))
        (nhds 0) (nhds 0) := by
      have hcont : Continuous (fun p : ℝ =>
          Real.negMulLog p + Real.negMulLog (1 - p) + p * Real.log (Fintype.card ι : ℝ)) := by
        have h1 : Continuous Real.negMulLog := Real.continuous_negMulLog
        fun_prop
      simpa [Real.negMulLog_zero, Real.negMulLog_one] using hcont.tendsto 0
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp (hfano_lim (Iio_mem_nhds hδ))
    let η : ℝ := min (r₀ / 2) (1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hr₀_pos) (by norm_num)
    have hfano_small : ∀ p : ℝ, 0 ≤ p → p ≤ η →
        Real.negMulLog p + Real.negMulLog (1 - p) + p * Real.log (Fintype.card ι : ℝ) < δ := by
      intro p hp0 hpη
      apply hr₀
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hp0]
      have h1 : η ≤ r₀ / 2 := min_le_left _ _
      linarith
    -- Approximate each fiber `P⁻¹' {i}` by `A i ∈ 𝒜` within `η / (Fintype.card ι + 1)`.
    have hexA : ∀ i : ι, ∃ A ∈ 𝒜, μ.real (symmDiff (P ⁻¹' {i}) A) < η / ((Fintype.card ι : ℝ) + 1) :=
      fun i => exists_mem_algebra_symmDiff_lt 𝒜 h𝒜_meas h𝒜_empty h𝒜_compl h𝒜_union hgen
        (hP (MeasurableSet.singleton i)) (by positivity)
    choose A hA_mem hA_lt using hexA
    -- Put all `A i` onto a single common `(R, T)` grid!
    have hex_common : ∀ i : ι, ∃ (R : ℕ) (T : Finset ℝ)
        (S : Set (coordBox (d + 1) R → Fin (T.card + 1))),
        A i = {x | (fun u => gridBin T (G.coord u.1 x)) ∈ S} := hA_mem
    choose Ri Ti Si hAi_eq using hex_common
    let R := Finset.univ.sup Ri
    let T := Finset.univ.biUnion Ti
    have hex_Si' : ∀ i : ι, ∃ S : Set (coordBox (d + 1) R → Fin (T.card + 1)),
        A i = {x | (fun u => gridBin T (G.coord u.1 x)) ∈ S} := fun i => by
      obtain ⟨S', hS'⟩ := h𝒜_refine (Finset.le_sup (f := Ri) (Finset.mem_univ i))
        (Finset.subset_biUnion_of_mem Ti (Finset.mem_univ i)) (Si i)
      exact ⟨S', (hAi_eq i).trans hS'⟩
    choose Si' hAi_eq' using hex_Si'
    -- Build a coordinate-grid partition `Q : X → ι` from `{Si' i}` via `Fintype.equivFin ι`.
    let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let i₀ : ι := Classical.arbitrary ι
    let ψQ : (coordBox (d + 1) R → Fin (T.card + 1)) → ι := fun f =>
      if h : ∃ k : Fin (Fintype.card ι), f ∈ Si' (eι.symm k) then
        eι.symm (Finset.min' (Finset.univ.filter fun k => f ∈ Si' (eι.symm k))
          (by rcases h with ⟨k, hk⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩))
      else i₀
    let Q : X → ι := fun x => ψQ (fun u => gridBin T (G.coord u.1 x))
    have hQ_grid : IsCoordGridPartition G Q := ⟨R, T, ψQ, fun _ => rfl⟩
    have hQ_ent0 : dynEntropyZr G.action Q = 0 :=
      dynEntropyZr_eq_zero_of_isCoordGridPartition hα0 hα1 G hQ_grid
    have hQ_meas : ∀ j, MeasurableSet (Q ⁻¹' {j}) := fun j => by
      have hgrid : Measurable (fun x (u : coordBox (d + 1) R) => gridBin T (G.coord u.1 x)) :=
        measurable_pi_iff.mpr fun u =>
          (measurable_to_countable' fun k => gridBin_measurable T k).comp (G.coord_meas u.1)
      exact ((measurable_of_finite ψQ).comp hgrid) (MeasurableSet.singleton j)
    -- Show `{x | P x ≠ Q x} ⊆ ⋃ i : ι, symmDiff (P ⁻¹' {i}) (A i)`.
    have hdiff_sub : {x : X | P x ≠ Q x} ⊆ ⋃ i : ι, symmDiff (P ⁻¹' {i}) (A i) := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      let f : coordBox (d + 1) R → Fin (T.card + 1) := fun u => gridBin T (G.coord u.1 x)
      by_cases hxA : x ∈ A (P x)
      · -- `x ∈ A (P x)`, so `f ∈ Si' (P x)`, so the `if` branch in `ψQ f` is taken,
        -- giving some `j = Q x ≠ P x` with `f ∈ Si' j`, i.e., `x ∈ A j \ P⁻¹{j}`!
        have hfP : f ∈ Si' (P x) := by rw [hAi_eq' (P x)] at hxA; exact hxA
        have hex : ∃ k : Fin (Fintype.card ι), f ∈ Si' (eι.symm k) :=
          ⟨eι (P x), by simpa using hfP⟩
        have hQx : Q x = eι.symm (Finset.min' (Finset.univ.filter fun k => f ∈ Si' (eι.symm k))
            (by rcases hex with ⟨k, hk⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)) := by
          simp only [Q, ψQ, f, hex, ↓reduceDIte]
        have hfQ : f ∈ Si' (Q x) := by
          rw [hQx]
          have hmem_min := Finset.min'_mem (Finset.univ.filter fun k : Fin (Fintype.card ι) => f ∈ Si' (eι.symm k))
            (by rcases hex with ⟨k, hk⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
          exact (Finset.mem_filter.mp hmem_min).2
        have hxAQ : x ∈ A (Q x) := by rw [hAi_eq' (Q x)]; exact hfQ
        exact Set.mem_iUnion.mpr ⟨Q x, Or.inr ⟨hxAQ, fun h => hx (Set.mem_singleton_iff.mp h)⟩⟩
      · exact Set.mem_iUnion.mpr ⟨P x, Or.inl ⟨rfl, hxA⟩⟩
    have hdiff_le : μ.real {x | P x ≠ Q x} ≤ η := by
      calc
        μ.real {x | P x ≠ Q x}
            ≤ μ.real (⋃ i : ι, symmDiff (P ⁻¹' {i}) (A i)) := measureReal_mono hdiff_sub (measure_ne_top μ _)
        _ ≤ ∑ i : ι, μ.real (symmDiff (P ⁻¹' {i}) (A i)) := by
              simpa using measureReal_biUnion_finset_le Finset.univ (fun i => symmDiff (P ⁻¹' {i}) (A i))
        _ ≤ ∑ _i : ι, (η / ((Fintype.card ι : ℝ) + 1)) :=
              Finset.sum_le_sum fun i _ => (hA_lt i).le
        _ = (Fintype.card ι : ℝ) * (η / ((Fintype.card ι : ℝ) + 1)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((Fintype.card ι : ℝ) + 1) * (η / ((Fintype.card ι : ℝ) + 1)) := by
              gcongr; linarith
        _ = η := mul_div_cancel₀ η (by positivity)
    have hcond_PQ : discCondEntropy μ P Q < δ :=
      lt_of_le_of_lt (fano_inequality μ (fun i => hP (MeasurableSet.singleton i)) hQ_meas)
        (hfano_small _ measureReal_nonneg hdiff_le)
    -- Compare `shannonEntropy (P_B) ≤ shannonEntropy (Q_B) + B.card * discCondEntropy μ P Q`.
    have hB_bound : ∀ N : ℕ,
        let B := (lexFolnerBox d N).image Multiplicative.ofAdd
        (if B.card = 0 then (0 : ℝ) else shannonEntropy μ (partitionJoin G.action B P) / (B.card : ℝ)) ≤
        (if B.card = 0 then (0 : ℝ) else shannonEntropy μ (partitionJoin G.action B Q) / (B.card : ℝ)) +
          discCondEntropy μ P Q := by
      intro N B
      split_ifs with h0
      · linarith [discCondEntropy_nonneg μ P Q]
      · have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hPB_m : ∀ f : B → ι, MeasurableSet (partitionJoin G.action B P ⁻¹' {f}) := fun f => by
          have : partitionJoin G.action B P ⁻¹' {f} =
              ⋂ g : B, (G.action.act g.1) ⁻¹' (P ⁻¹' {f g}) := by
            ext x; simp [partitionJoin, funext_iff]
          rw [this]
          exact MeasurableSet.iInter fun g =>
            (hP (MeasurableSet.singleton (f g))).preimage (G.action.mp g.1).measurable
        have hQB_m : ∀ f : B → ι, MeasurableSet (partitionJoin G.action B Q ⁻¹' {f}) := fun f => by
          have : partitionJoin G.action B Q ⁻¹' {f} =
              ⋂ g : B, (G.action.act g.1) ⁻¹' (Q ⁻¹' {f g}) := by
            ext x; simp [partitionJoin, funext_iff]
          rw [this]
          exact MeasurableSet.iInter fun g =>
            (hQ_meas (f g)).preimage (G.action.mp g.1).measurable
        have h1 := shannonEntropy_le_add_discCondEntropy μ hPB_m hQB_m
        have h2 := discCondEntropy_pi_le_sum μ B (fun g x => P (G.action.act g x))
          (fun g x => Q (G.action.act g x))
          (fun g _ i => (hP (MeasurableSet.singleton i)).preimage (G.action.mp g).measurable)
          (fun g _ j => (hQ_meas j).preimage (G.action.mp g).measurable)
        have heach : ∀ g ∈ B, discCondEntropy μ (fun x => P (G.action.act g x))
            (fun x => Q (G.action.act g x)) = discCondEntropy μ P Q := by
          intro g _
          unfold discCondEntropy
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : μ.real ((fun x => Q (G.action.act g x)) ⁻¹' {j}) = μ.real (Q ⁻¹' {j}) := by
            rw [Measure.real, Measure.real,
                show (fun x => Q (G.action.act g x)) ⁻¹' {j} = (G.action.act g) ⁻¹' (Q ⁻¹' {j}) from rfl,
                (G.action.mp g).measure_preimage (hQ_meas j).nullMeasurableSet]
          rw [h1]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have h2 : μ.real ((fun x => P (G.action.act g x)) ⁻¹' {i} ∩
              (fun x => Q (G.action.act g x)) ⁻¹' {j}) = μ.real (P ⁻¹' {i} ∩ Q ⁻¹' {j}) := by
            rw [Measure.real, Measure.real,
                show (fun x => P (G.action.act g x)) ⁻¹' {i} ∩ (fun x => Q (G.action.act g x)) ⁻¹' {j} =
                  (G.action.act g) ⁻¹' (P ⁻¹' {i} ∩ Q ⁻¹' {j}) from rfl,
                (G.action.mp g).measure_preimage
                  ((hP (MeasurableSet.singleton i)).inter (hQ_meas j)).nullMeasurableSet]
          rw [h2]
        have hsum_eq : ∑ g ∈ B, discCondEntropy μ (fun x => P (G.action.act g x))
            (fun x => Q (G.action.act g x)) = (B.card : ℝ) * discCondEntropy μ P Q := by
          rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
        have hjoin_eq : discCondEntropy μ (partitionJoin G.action B P) (partitionJoin G.action B Q) ≤
            (B.card : ℝ) * discCondEntropy μ P Q := by
          change discCondEntropy μ (fun x (g : B) => P (G.action.act g.1 x))
            (fun x (g : B) => Q (G.action.act g.1 x)) ≤ _
          linarith
        calc
          shannonEntropy μ (partitionJoin G.action B P) / (B.card : ℝ)
              ≤ (shannonEntropy μ (partitionJoin G.action B Q) + (B.card : ℝ) * discCondEntropy μ P Q) /
                  (B.card : ℝ) := by gcongr; linarith
          _ = shannonEntropy μ (partitionJoin G.action B Q) / (B.card : ℝ) + discCondEntropy μ P Q := by
                rw [add_div, mul_div_cancel_left₀ _ hBpos.ne']
    -- Take `limsup` as `N → ∞`!
    unfold dynEntropyZr at hQ_ent0 ⊢
    have hbd_lo_P : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ =>
        let B := (lexFolnerBox d N).image Multiplicative.ofAdd
        if B.card = 0 then (0 : ℝ) else shannonEntropy μ (partitionJoin G.action B P) / (B.card : ℝ)) := by
      refine isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun N => ?_
      dsimp only; split_ifs
      · exact le_rfl
      · exact div_nonneg (shannonEntropy_nonneg μ _) (Nat.cast_nonneg _)
    have hbd_hi_Q : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ =>
        let B := (lexFolnerBox d N).image Multiplicative.ofAdd
        if B.card = 0 then (0 : ℝ) else shannonEntropy μ (partitionJoin G.action B Q) / (B.card : ℝ)) := by
      refine isBoundedUnder_of ⟨Real.log (Fintype.card ι : ℝ), fun N => ?_⟩
      dsimp only; split_ifs with h0
      · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
      · have hBpos : (0 : ℝ) < (((lexFolnerBox d N).image Multiplicative.ofAdd).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hle := shannonEntropy_le_log_card μ (A := partitionJoin G.action
          ((lexFolnerBox d N).image Multiplicative.ofAdd) Q) (fun f => by
          have : partitionJoin G.action ((lexFolnerBox d N).image Multiplicative.ofAdd) Q ⁻¹' {f} =
              ⋂ g : ((lexFolnerBox d N).image Multiplicative.ofAdd),
                (G.action.act g.1) ⁻¹' (Q ⁻¹' {f g}) := by
            ext x; simp [partitionJoin, funext_iff]
          rw [this]
          exact MeasurableSet.iInter fun g => (hQ_meas (f g)).preimage (G.action.mp g.1).measurable)
        rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.log_pow] at hle
        exact (div_le_iff₀ hBpos).mpr (by linarith)
    have hQ_small : ∀ᶠ N : ℕ in atTop,
        (let B := (lexFolnerBox d N).image Multiplicative.ofAdd
         if B.card = 0 then (0 : ℝ) else shannonEntropy μ (partitionJoin G.action B Q) / (B.card : ℝ)) <
        δ - discCondEntropy μ P Q :=
      eventually_lt_of_limsup_lt (by linarith) hbd_hi_Q
    refine limsup_le_of_le hbd_lo_P (hQ_small.mono fun N hQN => ?_)
    linarith [hB_bound N]
  have hge0 : 0 ≤ dynEntropyZr G.action P := by
    unfold dynEntropyZr
    have hbd_hi : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ =>
        let B := (lexFolnerBox d N).image Multiplicative.ofAdd
        if B.card = 0 then (0 : ℝ) else shannonEntropy μ (partitionJoin G.action B P) / (B.card : ℝ)) := by
      refine isBoundedUnder_of ⟨Real.log (Fintype.card ι : ℝ), fun N => ?_⟩
      dsimp only; split_ifs with h0
      · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
      · have hBpos : (0 : ℝ) < (((lexFolnerBox d N).image Multiplicative.ofAdd).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hle := shannonEntropy_le_log_card μ (A := partitionJoin G.action
          ((lexFolnerBox d N).image Multiplicative.ofAdd) P) (fun f => by
          have : partitionJoin G.action ((lexFolnerBox d N).image Multiplicative.ofAdd) P ⁻¹' {f} =
              ⋂ g : ((lexFolnerBox d N).image Multiplicative.ofAdd),
                (G.action.act g.1) ⁻¹' (P ⁻¹' {f g}) := by
            ext x; simp [partitionJoin, funext_iff]
          rw [this]
          exact MeasurableSet.iInter fun g =>
            (hP (MeasurableSet.singleton (f g))).preimage (G.action.mp g.1).measurable)
        rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.log_pow] at hle
        exact (div_le_iff₀ hBpos).mpr (by linarith)
    refine le_limsup_of_frequently_le (Filter.Frequently.of_forall fun N => ?_) hbd_hi
    dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg (shannonEntropy_nonneg μ _) (Nat.cast_nonneg _)
  by_contra hne
  have hpos : 0 < dynEntropyZr G.action P := lt_of_le_of_ne hge0 (Ne.symm hne)
  linarith [hle_all (dynEntropyZr G.action P / 2) (half_pos hpos)]

/-! ### 9. Rank-1 (`r = 1`): Zero Directional Entropy and Full Half-Space Tail Modulo Null Sets -/

/-- Directional entropy `h(T^v, P)` of a `ℤ`-action (`Fin 1 → ℤ`) along any step `v : Fin 1 → ℤ`. -/
noncomputable def dirEntropy1D {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS (Multiplicative (Fin 1 → ℤ)) X μ) (v : Fin 1 → ℤ)
    {ι : Type*} [Fintype ι] (P : X → ι) : ℝ :=
  limsup (fun N : ℕ =>
    if N = 0 then (0 : ℝ)
    else shannonEntropy μ
      (partitionJoin α ((Finset.range N).image fun j : ℕ => Multiplicative.ofAdd ((j : ℤ) • v)) P) /
      (N : ℝ)) atTop

/-- For `r = 1`, zero `ℤ`-entropy implies zero directional entropy `h(T^v, P) = 0` for every `v ≠ 0`. -/
theorem dirEntropy1D_eq_zero_of_dynEntropyZr_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (α : AbelianMPS (Multiplicative (Fin 1 → ℤ)) X μ)
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {P : X → ι} (hP : Measurable P) (h0 : dynEntropyZr α P = 0)
    {v : Fin 1 → ℤ} (hv : v ≠ 0) :
    dirEntropy1D α v P = 0 := by
  classical
  have hv0 : v 0 ≠ 0 := fun h => hv (funext fun c => by fin_cases c; exact h)
  have hP_m : ∀ i, MeasurableSet (P ⁻¹' {i}) := fun i => hP (MeasurableSet.singleton i)
  -- For any `m : ℕ` with `1 ≤ m`, show `dirEntropy1D α ![m] P = 0`.
  have hpos_step : ∀ (m : ℕ), 1 ≤ m → dirEntropy1D α ![(m : ℤ)] P = 0 := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    -- For each `N ≥ 1`, `{0, m, ..., (N-1)m} ⊆ {0, 1, ..., m*N - 1} = lexFolnerBox 0 (m*N)`.
    have hstep : ∀ N : ℕ, 1 ≤ N →
        shannonEntropy μ
          (partitionJoin α ((Finset.range N).image fun j : ℕ =>
            Multiplicative.ofAdd ((j : ℤ) • ![(m : ℤ)])) P) / (N : ℝ) ≤
        (m : ℝ) * (shannonEntropy μ (partitionJoin α ((lexFolnerBox 0 (m * N)).image Multiplicative.ofAdd) P) /
          (((lexFolnerBox 0 (m * N)).image Multiplicative.ofAdd).card : ℝ)) := by
      intro N hN
      let S := (Finset.range N).image fun j : ℕ => Multiplicative.ofAdd ((j : ℤ) • ![(m : ℤ)])
      let B := (lexFolnerBox 0 (m * N)).image Multiplicative.ofAdd
      have hSB : S ⊆ B := by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨j, hj, rfl⟩
        refine Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mpr fun c => ?_)
        fin_cases c
        simp only [↓reduceIte, Finset.mem_Ico]
        change (0 : ℤ) ≤ (j : ℤ) * (m : ℤ) ∧ (j : ℤ) * (m : ℤ) < ((m * N : ℕ) : ℤ)
        have hjlt : j < N := Finset.mem_range.mp hj
        constructor
        · exact mul_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg m)
        · have hlt : j * m < m * N := by nlinarith
          exact_mod_cast hlt
      have hB_card : B.card = m * N := by
        rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]
        unfold lexFolnerBox
        rw [Fintype.card_piFinset, Fin.prod_univ_one]
        simp only [Fin.val_zero, ↓reduceIte, Int.card_Ico, sub_zero, Int.toNat_natCast]
      have hle_H : shannonEntropy μ (partitionJoin α S P) ≤ shannonEntropy μ (partitionJoin α B P) := by
        have hcomp : partitionJoin α S P = (fun f (s : S) => f ⟨s.1, hSB s.2⟩) ∘ partitionJoin α B P :=
          rfl
        rw [hcomp]
        refine shannonEntropy_le_of_comp μ _ fun f => ?_
        have : partitionJoin α B P ⁻¹' {f} = ⋂ g : B, (α.act g.1) ⁻¹' (P ⁻¹' {f g}) := by
          ext x; simp [partitionJoin, funext_iff]
        rw [this]
        exact MeasurableSet.iInter fun g => (hP_m (f g)).preimage (α.mp g.1).measurable
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [hB_card, Nat.cast_mul]
      calc
        shannonEntropy μ (partitionJoin α S P) / (N : ℝ)
            ≤ shannonEntropy μ (partitionJoin α B P) / (N : ℝ) := by gcongr
        _ = (m : ℝ) * (shannonEntropy μ (partitionJoin α B P) / ((m : ℝ) * (N : ℝ))) := by
              field_simp [hm_pos.ne', hNpos.ne']
    have : Nonempty X := Measure.nonempty_of_neZero μ
    have : Nonempty ι := ⟨P (Classical.arbitrary X)⟩
    have hbd_hi_B : IsBoundedUnder (· ≤ ·) atTop (fun K : ℕ =>
        let B := (lexFolnerBox 0 K).image Multiplicative.ofAdd
        if B.card = 0 then (0 : ℝ) else shannonEntropy μ (partitionJoin α B P) / (B.card : ℝ)) := by
      refine isBoundedUnder_of ⟨Real.log (Fintype.card ι : ℝ), fun K => ?_⟩
      dsimp only; split_ifs with h0K
      · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
      · have hBpos : (0 : ℝ) < (((lexFolnerBox 0 K).image Multiplicative.ofAdd).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0K)
        have hle := shannonEntropy_le_log_card μ (A := partitionJoin α
          ((lexFolnerBox 0 K).image Multiplicative.ofAdd) P) (fun f => by
          have : partitionJoin α ((lexFolnerBox 0 K).image Multiplicative.ofAdd) P ⁻¹' {f} =
              ⋂ g : ((lexFolnerBox 0 K).image Multiplicative.ofAdd),
                (α.act g.1) ⁻¹' (P ⁻¹' {f g}) := by ext x; simp [partitionJoin, funext_iff]
          rw [this]
          exact MeasurableSet.iInter fun g => (hP_m (f g)).preimage (α.mp g.1).measurable)
        rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.log_pow] at hle
        exact (div_le_iff₀ hBpos).mpr (by linarith)
    have hle_all : ∀ δ : ℝ, 0 < δ → dirEntropy1D α ![(m : ℤ)] P ≤ δ := by
      intro δ hδ
      unfold dynEntropyZr at h0
      have hevB := eventually_lt_of_limsup_lt (b := δ / (m : ℝ)) (by rw [h0]; positivity) hbd_hi_B
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hevB
      unfold dirEntropy1D
      have hbd_lo : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ =>
          if N = 0 then (0 : ℝ)
          else shannonEntropy μ
            (partitionJoin α ((Finset.range N).image fun j : ℕ =>
              Multiplicative.ofAdd ((j : ℤ) • ![(m : ℤ)])) P) / (N : ℝ)) := by
        refine isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun N => ?_
        split_ifs
        · exact le_rfl
        · exact div_nonneg (shannonEntropy_nonneg μ _) (Nat.cast_nonneg _)
      refine limsup_le_of_le hbd_lo (Filter.eventually_atTop.mpr ⟨max K₀ 1, fun N hN => ?_⟩)
      have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
      have hNK : K₀ ≤ m * N := le_trans (le_trans (le_max_left _ _) hN) (Nat.le_mul_of_pos_left N hm)
      have hN0 : N ≠ 0 := by omega
      simp only [hN0, ↓reduceIte]
      have hBne : ((lexFolnerBox 0 (m * N)).image Multiplicative.ofAdd).card ≠ 0 := by
        rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]
        unfold lexFolnerBox
        rw [Fintype.card_piFinset, Fin.prod_univ_one]
        simp only [Fin.val_zero, ↓reduceIte, Int.card_Ico, sub_zero, Int.toNat_natCast]
        exact Nat.mul_ne_zero (by omega) hN0
      have hK := hK₀ (m * N) hNK
      simp only [hBne, ↓reduceIte] at hK
      calc
        shannonEntropy μ (partitionJoin α ((Finset.range N).image fun j : ℕ =>
            Multiplicative.ofAdd ((j : ℤ) • ![(m : ℤ)])) P) / (N : ℝ)
            ≤ (m : ℝ) * (shannonEntropy μ (partitionJoin α ((lexFolnerBox 0 (m * N)).image Multiplicative.ofAdd) P) /
                (((lexFolnerBox 0 (m * N)).image Multiplicative.ofAdd).card : ℝ)) := hstep N hN1
        _ ≤ (m : ℝ) * (δ / (m : ℝ)) := by gcongr
        _ = δ := mul_div_cancel₀ δ hm_pos.ne'
    have hge0 : 0 ≤ dirEntropy1D α ![(m : ℤ)] P := by
      unfold dirEntropy1D
      have hbd_hi : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ =>
          if N = 0 then (0 : ℝ)
          else shannonEntropy μ
            (partitionJoin α ((Finset.range N).image fun j : ℕ =>
              Multiplicative.ofAdd ((j : ℤ) • ![(m : ℤ)])) P) / (N : ℝ)) := by
        refine isBoundedUnder_of ⟨Real.log (Fintype.card ι : ℝ), fun N => ?_⟩
        split_ifs with h0N
        · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
        · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0N)
          have hcard_le : ((Finset.range N).image fun j : ℕ =>
              Multiplicative.ofAdd ((j : ℤ) • ![(m : ℤ)])).card ≤ N :=
            (Finset.card_image_le).trans (by simp)
          have hle := shannonEntropy_le_log_card μ (A := partitionJoin α
            ((Finset.range N).image fun j : ℕ => Multiplicative.ofAdd ((j : ℤ) • ![(m : ℤ)])) P)
            (fun f => by
              have : partitionJoin α _ P ⁻¹' {f} = ⋂ g : _, (α.act g.1) ⁻¹' (P ⁻¹' {f g}) := by
                ext x; simp [partitionJoin, funext_iff]
              rw [this]
              exact MeasurableSet.iInter fun g => (hP_m (f g)).preimage (α.mp g.1).measurable)
          rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.log_pow] at hle
          have hlog_nn : 0 ≤ Real.log (Fintype.card ι : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
          have hcard_leR : (((Finset.range N).image fun j : ℕ =>
              Multiplicative.ofAdd ((j : ℤ) • ![(m : ℤ)])).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast hcard_le
          exact (div_le_iff₀ hNpos).mpr (by rw [mul_comm (Real.log _)]; exact le_trans hle (mul_le_mul_of_nonneg_right hcard_leR hlog_nn))
      refine le_limsup_of_frequently_le (Filter.Frequently.of_forall fun N => ?_) hbd_hi
      split_ifs
      · exact le_rfl
      · exact div_nonneg (shannonEntropy_nonneg μ _) (Nat.cast_nonneg _)
    by_contra hne
    have hpos : 0 < dirEntropy1D α ![(m : ℤ)] P := lt_of_le_of_ne hge0 (Ne.symm hne)
    linarith [hle_all (dirEntropy1D α ![(m : ℤ)] P / 2) (half_pos hpos)]
  -- Also `dirEntropy1D α (-v) P = dirEntropy1D α v P` by measure-preservation of `T^{-(N-1)v}`!
  have hneg_eq : dirEntropy1D α (-v) P = dirEntropy1D α v P := by
    unfold dirEntropy1D
    congr 1; funext N
    split_ifs with h0N
    · rfl
    · congr 1
      let S₁ := (Finset.range N).image fun j : ℕ => Multiplicative.ofAdd ((j : ℤ) • (-v))
      let S₂ := (Finset.range N).image fun j : ℕ => Multiplicative.ofAdd ((j : ℤ) • v)
      let g0 : Multiplicative (Fin 1 → ℤ) := Multiplicative.ofAdd (((N - 1 : ℕ) : ℤ) • (-v))
      -- Shift `S₂` by `g0 = ofAdd ((N - 1) • (-v))`: `g0 * ofAdd (k • v) = ofAdd ((N - 1 - k) • (-v))`!
      let eS : S₂ ≃ S₁ :=
        { toFun := fun s =>
            ⟨g0 * s.1, by
              rcases Finset.mem_image.mp s.2 with ⟨k, hk, hks⟩
              have hklt : k < N := Finset.mem_range.mp hk
              rw [← hks]
              refine Finset.mem_image.mpr ⟨N - 1 - k, Finset.mem_range.mpr (by omega), ?_⟩
              apply Multiplicative.toAdd.injective
              simp only [g0, toAdd_mul, toAdd_ofAdd]
              funext c
              simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
              have hsub : ((N - 1 - k : ℕ) : ℤ) = ((N - 1 : ℕ) : ℤ) - (k : ℤ) := by omega
              rw [hsub]; ring⟩
          invFun := fun s =>
            ⟨g0⁻¹ * s.1, by
              rcases Finset.mem_image.mp s.2 with ⟨j, hj, hjs⟩
              have hjlt : j < N := Finset.mem_range.mp hj
              rw [← hjs]
              refine Finset.mem_image.mpr ⟨N - 1 - j, Finset.mem_range.mpr (by omega), ?_⟩
              apply Multiplicative.toAdd.injective
              simp only [g0, toAdd_mul, toAdd_inv, toAdd_ofAdd]
              funext c
              simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
              have hsub : ((N - 1 - j : ℕ) : ℤ) = ((N - 1 : ℕ) : ℤ) - (j : ℤ) := by omega
              rw [hsub]; ring⟩
          left_inv := fun s => by ext; simp
          right_inv := fun s => by ext; simp }
      let eFun : (S₁ → ι) ≃ (S₂ → ι) := Equiv.arrowCongr eS.symm (Equiv.refl ι)
      rw [← shannonEntropy_congr_equiv μ eFun (partitionJoin α S₁ P)]
      unfold shannonEntropy
      refine Finset.sum_congr rfl fun f _ => ?_
      congr 1
      have hpre : (eFun ∘ partitionJoin α S₁ P) ⁻¹' {f} =
          (α.act g0) ⁻¹' (partitionJoin α S₂ P ⁻¹' {f}) := by
        ext x
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, funext_iff,
          eFun, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm, partitionJoin]
        refine forall_congr' fun s => ?_
        have hact : α.act (eS s).1 x = α.act s.1 (α.act g0 x) := by
          change α.act (g0 * s.1) x = _
          rw [mul_comm, α.act_mul]
        rw [hact]
      have hmeas : MeasurableSet (partitionJoin α S₂ P ⁻¹' {f}) := by
        have : partitionJoin α S₂ P ⁻¹' {f} = ⋂ g : S₂, (α.act g.1) ⁻¹' (P ⁻¹' {f g}) := by
          ext x; simp [partitionJoin, funext_iff]
        rw [this]
        exact MeasurableSet.iInter fun g => (hP_m (f g)).preimage (α.mp g.1).measurable
      rw [hpre, Measure.real, Measure.real, (α.mp g0).measure_preimage hmeas.nullMeasurableSet]
  have hv_eq : v = ![v 0] := funext fun c => by fin_cases c; rfl
  rcases lt_or_gt_of_ne hv0 with hlt | hgt
  · rw [← hneg_eq]
    have hneg_v : -v = ![((-v 0).toNat : ℤ)] := funext fun c => by
      fin_cases c
      change -v 0 = ((-v 0).toNat : ℤ)
      exact (Int.toNat_of_nonneg (by omega : 0 ≤ -v 0)).symm
    rw [hneg_v]
    exact hpos_step (-v 0).toNat (by omega)
  · have hv_nat : v = ![((v 0).toNat : ℤ)] := funext fun c => by
      fin_cases c
      change v 0 = ((v 0).toNat : ℤ)
      exact (Int.toNat_of_nonneg (by omega : 0 ≤ v 0)).symm
    rw [hv_nat]
    exact hpos_step (v 0).toNat (by omega)

/-- Monotonicity of conditional entropy: `m₁ ≤ m₂ ≤ mX ⇒ condEntropy μ P m₂ ≤ condEntropy μ P m₁`. -/
theorem condEntropy_antitone {X : Type*} {m₁ m₂ : MeasurableSpace X} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {P : X → ι}
    (hP : ∀ i, MeasurableSet (P ⁻¹' {i})) (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mX) :
    condEntropy μ P m₂ ≤ condEntropy μ P m₁ := by
  have hm₁ : m₁ ≤ mX := le_trans hm₁₂ hm₂
  have : SigmaFinite (μ.trim hm₁) := isFiniteMeasure_trim hm₁ |>.toSigmaFinite
  have : SigmaFinite (μ.trim hm₂) := isFiniteMeasure_trim hm₂ |>.toSigmaFinite
  unfold condEntropy
  -- Bound each `i` term: `∫ negMulLog (μ[1_A | m₂]) ≤ ∫ negMulLog (μ[1_A | m₁])`.
  have hterm : ∀ i : ι,
      ∫ x, Real.negMulLog ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m₂]) x) ∂μ ≤
      ∫ x, Real.negMulLog ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m₁]) x) ∂μ := by
    intro i
    let f₂ := μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m₂]
    have hf₂_int : Integrable f₂ μ := integrable_condExp
    have hf₂_nonneg : 0 ≤ᵐ[μ] f₂ :=
      condExp_nonneg (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hf₂_le1 : f₂ ≤ᵐ[μ] fun _ => (1 : ℝ) := by
      have h1 : (P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
        Filter.Eventually.of_forall fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x
      have h2 := condExp_mono (m := m₂) ((integrable_const (1 : ℝ)).indicator (hP i)) (integrable_const 1) h1
      rwa [condExp_const hm₂] at h2
    have hcomp_int : Integrable (Real.negMulLog ∘ f₂) μ := by
      refine Integrable.of_bound (Real.continuous_negMulLog.comp_aestronglyMeasurable
        hf₂_int.aestronglyMeasurable) 1 ?_
      filter_upwards [hf₂_nonneg, hf₂_le1] with x hx0 hx1
      simp only [Pi.zero_apply] at hx0
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg hx0 hx1)]
      have hlog := Real.self_sub_one_le_mul_log hx0
      rw [Real.negMulLog, neg_mul]
      linarith
    have hjensen := Real.concaveOn_negMulLog.condExp_map_le hm₁
      Real.continuous_negMulLog.continuousOn.upperSemicontinuousOn
      (hf₂_nonneg.mono fun x hx => hx) isClosed_Ici hf₂_int hcomp_int
    have htower : μ[f₂ | m₁] =ᵐ[μ] μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m₁] :=
      condExp_condExp_of_le hm₁₂ hm₂
    have hcomp_int1 : Integrable (fun x => Real.negMulLog
        ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m₁]) x)) μ := by
      have hf₁_nn : 0 ≤ᵐ[μ] μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m₁] :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      have hf₁_le1 : μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m₁] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
        have h1 : (P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
          Filter.Eventually.of_forall fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x
        have h2 := condExp_mono (m := m₁) ((integrable_const (1 : ℝ)).indicator (hP i)) (integrable_const 1) h1
        rwa [condExp_const hm₁] at h2
      refine Integrable.of_bound (Real.continuous_negMulLog.comp_aestronglyMeasurable
        integrable_condExp.aestronglyMeasurable) 1 ?_
      filter_upwards [hf₁_nn, hf₁_le1] with x hx0 hx1
      simp only [Pi.zero_apply] at hx0
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg hx0 hx1)]
      have hlog := Real.self_sub_one_le_mul_log hx0
      rw [Real.negMulLog, neg_mul]; linarith
    have hae_le : μ[Real.negMulLog ∘ f₂ | m₁] ≤ᵐ[μ]
        fun x => Real.negMulLog ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m₁]) x) := by
      filter_upwards [hjensen, htower] with x hx1 hx2
      simpa [Function.comp_apply, hx2] using hx1
    calc
      ∫ x, Real.negMulLog (f₂ x) ∂μ
          = ∫ x, (μ[Real.negMulLog ∘ f₂ | m₁]) x ∂μ := (integral_condExp hm₁).symm
      _ ≤ ∫ x, Real.negMulLog ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m₁]) x) ∂μ :=
            integral_mono_ae integrable_condExp hcomp_int1 hae_le
  have hint_i : ∀ (m : MeasurableSpace X) (hm : m ≤ mX) (i : ι),
      Integrable (fun x => Real.negMulLog ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m]) x)) μ := by
    intro m hm i
    have hf_nn : 0 ≤ᵐ[μ] μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m] :=
      condExp_nonneg (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hf_le1 : μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
      have h1 : (P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
        Filter.Eventually.of_forall fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x
      have h2 := condExp_mono (m := m) ((integrable_const (1 : ℝ)).indicator (hP i)) (integrable_const 1) h1
      rwa [condExp_const hm] at h2
    refine Integrable.of_bound (Real.continuous_negMulLog.comp_aestronglyMeasurable
      integrable_condExp.aestronglyMeasurable) 1 ?_
    filter_upwards [hf_nn, hf_le1] with x hx0 hx1
    simp only [Pi.zero_apply] at hx0
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg hx0 hx1)]
    have hlog := Real.self_sub_one_le_mul_log hx0
    rw [Real.negMulLog, neg_mul]; linarith
  rw [integral_finset_sum_t Finset.univ _ (fun i _ => hint_i m₂ hm₂ i),
      integral_finset_sum_t Finset.univ _ (fun i _ => hint_i m₁ hm₁ i)]
  exact Finset.sum_le_sum fun i _ => hterm i

/-- Agreement of `condEntropy μ P (comap B ⊤)` with `discCondEntropy μ P B` for finite partitions. -/
theorem condEntropy_comap_eq_discCondEntropy {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : X → ι} {B : X → κ} (hP : ∀ i, MeasurableSet (P ⁻¹' {i}))
    (hB : ∀ j, MeasurableSet (B ⁻¹' {j})) :
    condEntropy μ P (MeasurableSpace.comap B ⊤) = discCondEntropy μ P B := by
  classical
  have hmB : MeasurableSpace.comap B ⊤ ≤ mX := by
    intro s hs
    rcases hs with ⟨t, _, rfl⟩
    have : B ⁻¹' t = ⋃ j ∈ Finset.univ.filter (fun j => j ∈ t), B ⁻¹' {j} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => hB j
  have : SigmaFinite (μ.trim hmB) := isFiniteMeasure_trim hmB |>.toSigmaFinite
  -- Explicit formula for `μ[1_{P⁻¹{i}} | comap B ⊤]`: constant equal to `μ.real(P⁻¹{i} ∩ B⁻¹{j}) / μ.real(B⁻¹{j})` on `B⁻¹{j}`!
  have hce_eq : ∀ i : ι,
      μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap B ⊤] =ᵐ[μ]
        fun x => μ.real (P ⁻¹' {i} ∩ B ⁻¹' {B x}) / μ.real (B ⁻¹' {B x}) := by
    intro i
    let g : X → ℝ := fun x => μ.real (P ⁻¹' {i} ∩ B ⁻¹' {B x}) / μ.real (B ⁻¹' {B x})
    have hg_meas : StronglyMeasurable[MeasurableSpace.comap B ⊤] g := by
      let g₀ : κ → ℝ := fun j => μ.real (P ⁻¹' {i} ∩ B ⁻¹' {j}) / μ.real (B ⁻¹' {j})
      have h1 : @Measurable X ℝ (MeasurableSpace.comap B ⊤) _ (g₀ ∘ B) :=
        Measurable.comp (mβ := ⊤) (fun s _ => trivial) (comap_measurable B)
      exact h1.stronglyMeasurable
    have hg_int : Integrable g μ := by
      refine Integrable.of_bound (hg_meas.mono hmB).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)]
      by_cases h0 : μ.real (B ⁻¹' {B x}) = 0
      · simp [h0]
      · have hpos : 0 < μ.real (B ⁻¹' {B x}) := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
        exact (div_le_one hpos).mpr (measureReal_mono Set.inter_subset_right (measure_ne_top μ _))
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmB ((integrable_const 1).indicator (hP i))
      (fun s _ _ => hg_int.integrableOn) ?_ hg_meas.aestronglyMeasurable
    intro s hs _
    rcases hs with ⟨t, _, rfl⟩
    let ft : Finset κ := Finset.univ.filter (fun j => j ∈ t)
    have hpre : B ⁻¹' t = ⋃ j ∈ ft, B ⁻¹' {j} := by ext x; simp [ft]
    have hdisj : Set.PairwiseDisjoint (ft : Set κ) (fun j => B ⁻¹' {j}) := by
      intro j₁ _ j₂ _ hne
      refine Set.disjoint_left.mpr fun x h1 h2 => hne ?_
      exact (Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2)
    rw [hpre,
        integral_biUnion_finset ft (fun j _ => hB j) hdisj (fun j _ => hg_int.integrableOn),
        integral_biUnion_finset ft (fun j _ => hB j) hdisj
          (fun j _ => ((integrable_const 1).indicator (hP i)).integrableOn)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst_on : Set.EqOn g (fun _ => μ.real (P ⁻¹' {i} ∩ B ⁻¹' {j}) / μ.real (B ⁻¹' {j}))
        (B ⁻¹' {j}) := fun x hx => by
      have : B x = j := Set.mem_singleton_iff.mp hx
      simp [g, this]
    rw [setIntegral_congr_fun (hB j) hconst_on, setIntegral_const, smul_eq_mul,
        setIntegral_indicator (hP i), setIntegral_const, smul_eq_mul, mul_one,
        Set.inter_comm (B ⁻¹' {j})]
    by_cases hj : μ.real (B ⁻¹' {j}) = 0
    · have hsub : μ.real (P ⁻¹' {i} ∩ B ⁻¹' {j}) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right (measure_ne_top μ _)).trans hj.le)
          measureReal_nonneg
      simp [hj, hsub]
    · exact mul_div_cancel₀ _ hj
  unfold condEntropy discCondEntropy
  have hae : (fun x => ∑ i : ι, Real.negMulLog ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap B ⊤]) x)) =ᵐ[μ]
      (fun x => ∑ i : ι, Real.negMulLog (μ.real (P ⁻¹' {i} ∩ B ⁻¹' {B x}) / μ.real (B ⁻¹' {B x}))) := by
    have hall : ∀ᵐ x ∂μ, ∀ i : ι,
        (μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap B ⊤]) x =
          μ.real (P ⁻¹' {i} ∩ B ⁻¹' {B x}) / μ.real (B ⁻¹' {B x}) :=
      ae_all_iff.mpr hce_eq
    filter_upwards [hall] with x hx
    refine Finset.sum_congr rfl fun i _ => by rw [hx i]
  rw [integral_congr_ae hae]
  have huniv : (⋃ j ∈ (Finset.univ : Finset κ), B ⁻¹' {j}) = Set.univ := by
    ext x; simp
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset κ) : Set κ) (fun j => B ⁻¹' {j}) := by
    intro j₁ _ j₂ _ hne
    refine Set.disjoint_left.mpr fun x h1 h2 => hne ?_
    exact (Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2)
  have hint_g : Integrable (fun x => ∑ i : ι,
      Real.negMulLog (μ.real (P ⁻¹' {i} ∩ B ⁻¹' {B x}) / μ.real (B ⁻¹' {B x}))) μ := by
    refine integrable_finset_sum_t Finset.univ _ fun i _ => ?_
    have hmeas : Measurable (fun x => Real.negMulLog
        (μ.real (P ⁻¹' {i} ∩ B ⁻¹' {B x}) / μ.real (B ⁻¹' {B x}))) := by
      have hB_m : @Measurable X κ mX ⊤ B := fun s _ => hmB _ ⟨s, trivial, rfl⟩
      have hg_m : @Measurable κ ℝ ⊤ _
          (fun j : κ => Real.negMulLog (μ.real (P ⁻¹' {i} ∩ B ⁻¹' {j}) / μ.real (B ⁻¹' {j}))) :=
        fun _ _ => trivial
      exact hg_m.comp hB_m
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    have h0 : 0 ≤ μ.real (P ⁻¹' {i} ∩ B ⁻¹' {B x}) / μ.real (B ⁻¹' {B x}) :=
      div_nonneg measureReal_nonneg measureReal_nonneg
    have h1 : μ.real (P ⁻¹' {i} ∩ B ⁻¹' {B x}) / μ.real (B ⁻¹' {B x}) ≤ 1 := by
      by_cases h0' : μ.real (B ⁻¹' {B x}) = 0
      · simp [h0']
      · exact (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0'))).mpr
          (measureReal_mono Set.inter_subset_right (measure_ne_top μ _))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg h0 h1)]
    have := Real.self_sub_one_le_mul_log h0
    rw [Real.negMulLog, neg_mul]; linarith
  rw [← setIntegral_univ, ← huniv,
      integral_biUnion_finset Finset.univ (fun j _ => hB j) hdisj (fun j _ => hint_g.integrableOn)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst_on : Set.EqOn
      (fun x => ∑ i : ι, Real.negMulLog (μ.real (P ⁻¹' {i} ∩ B ⁻¹' {B x}) / μ.real (B ⁻¹' {B x})))
      (fun _ => ∑ i : ι, Real.negMulLog (μ.real (P ⁻¹' {i} ∩ B ⁻¹' {j}) / μ.real (B ⁻¹' {j})))
      (B ⁻¹' {j}) := fun x hx => by
    have : B x = j := Set.mem_singleton_iff.mp hx
    simp [this]
  rw [setIntegral_congr_fun (hB j) hconst_on, setIntegral_const, smul_eq_mul]

/-- **Full half-space tail theorem for `r = 1`** (the paper, Theorem 5(b)):
For any `0 < α < 1 / 2`, any stationary Gaussian `ℤ`-action `G` with Riesz spectral measure
`rieszProductMeasure α hα 1`, any finite measurable partition `P : X → ι`, and any nonzero
homomorphism `φ : GroupHomZ (Multiplicative (Fin 1 → ℤ))`, every set `A` measurable with respect
to `⨆ g, comap (P ∘ G.action.act g) inferInstance` agrees up to a `μ`-null set with a set `B`
measurable with respect to `halfSpaceTail G.action φ P`! -/
theorem halfSpaceTail_full_mod_null_of_riesz_1D {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (G : StationaryGaussianAction 1 X μ (rieszProductMeasure α hα0 1))
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {P : X → ι} (hP : Measurable P)
    (φ : GroupHomZ (Multiplicative (Fin 1 → ℤ)))
    (hφ : ∃ g, φ g ≠ 0) :
    ∀ A : Set X,
      MeasurableSet[⨆ g : Multiplicative (Fin 1 → ℤ),
        MeasurableSpace.comap (fun x => P (G.action.act g x)) inferInstance] A →
      ∃ B : Set X, MeasurableSet[halfSpaceTail G.action φ P] B ∧ μ (symmDiff A B) = 0 := by
  classical
  have hP_m : ∀ i, MeasurableSet (P ⁻¹' {i}) := fun i => hP (MeasurableSet.singleton i)
  -- Determine generator direction `s ∈ {1, -1}` with `c = φ (ofAdd ![s]) > 0`.
  let e1 : Multiplicative (Fin 1 → ℤ) := Multiplicative.ofAdd ![1]
  have hφ_zpow : ∀ n : ℤ, φ (Multiplicative.ofAdd ![n]) = n * φ e1 := by
    intro n
    have hmul : ∀ k : ℕ, φ (Multiplicative.ofAdd ![(k : ℤ)]) = (k : ℤ) * φ e1 := by
      intro k
      induction k with
      | zero =>
        have h1 := φ.map_mul' 1 1
        rw [mul_one] at h1
        have h0 : φ 1 = 0 := by linarith
        have heq : (Multiplicative.ofAdd ![((0 : ℕ) : ℤ)] : Multiplicative (Fin 1 → ℤ)) = 1 := by
          apply Multiplicative.toAdd.injective; ext c; fin_cases c; simp
        rw [heq, h0]; simp
      | succ k ih =>
        have hadd : Multiplicative.ofAdd ![((k + 1 : ℕ) : ℤ)] =
            Multiplicative.ofAdd ![(k : ℤ)] * e1 := by
          apply Multiplicative.toAdd.injective; ext c; fin_cases c; simp [e1]
        rw [hadd, φ.map_mul', ih]; push_cast; ring
    rcases Int.natAbs_eq n with hn | hn
    · rw [hn, hmul]
    · have h1 := φ.map_mul' (Multiplicative.ofAdd ![n]) (Multiplicative.ofAdd ![(n.natAbs : ℤ)])
      have hprod : Multiplicative.ofAdd ![n] * Multiplicative.ofAdd ![(n.natAbs : ℤ)] = 1 := by
        apply Multiplicative.toAdd.injective; funext c; fin_cases c
        change n + (n.natAbs : ℤ) = 0
        nth_rw 1 [hn]; ring
      have h0 : φ 1 = 0 := by have h := φ.map_mul' 1 1; rw [mul_one] at h; linarith
      rw [hprod, h0, hmul] at h1
      linarith [show (n : ℤ) * φ e1 = -((n.natAbs : ℤ) * φ e1) by nth_rw 1 [hn]; ring]
  have hφ_e1_ne : φ e1 ≠ 0 := by
    intro h0
    rcases hφ with ⟨g, hg⟩
    have hg_eq : g = Multiplicative.ofAdd ![Multiplicative.toAdd g 0] := by
      apply Multiplicative.toAdd.injective; funext c; fin_cases c
      change Multiplicative.toAdd g 0 = Multiplicative.toAdd g 0; rfl
    rw [hg_eq, hφ_zpow, h0, mul_zero] at hg
    exact hg rfl
  let s : ℤ := if 0 < φ e1 then 1 else -1
  let c : ℤ := φ (Multiplicative.ofAdd ![s])
  have hc_pos : 0 < c := by
    dsimp only [c, s]
    rw [hφ_zpow]
    split_ifs with hpos
    · simpa using hpos
    · push Not at hpos; have : φ e1 < 0 := lt_of_le_of_ne hpos hφ_e1_ne; linarith
  have hφ_mul_s : ∀ n : ℤ, φ (Multiplicative.ofAdd ![n * s]) = n * c := by
    intro n
    dsimp only [c]
    rw [hφ_zpow (n * s), hφ_zpow s]
    ring
  -- Step 1: `condEntropy μ P (halfSpaceSigma G.action φ P (-1)) = 0`!
  have hdir0 : dirEntropy1D G.action ![s] P = 0 :=
    dirEntropy1D_eq_zero_of_dynEntropyZr_eq_zero G.action hP
      (dynEntropyZr_eq_zero_of_riesz hα0 hα1 G hP)
      (fun h => by
        have := congrFun h 0
        simp only [Matrix.cons_val_zero, Pi.zero_apply, s] at this
        by_cases hpos : 0 < φ e1
        · simp [hpos] at this
        · simp [hpos] at this)
  have hmPast_le : halfSpaceSigma G.action φ P (-1) ≤ mX := by
    refine iSup₂_le fun g _ => ?_
    intro A hA
    rcases hA with ⟨t, _, rfl⟩
    exact ((hP.comp (G.action.mp g).measurable) (MeasurableSet.of_discrete (s := t)))
  have : Nonempty X := Measure.nonempty_of_neZero μ
  have : Nonempty ι := ⟨P (Classical.arbitrary X)⟩
  have hcond_past_zero : condEntropy μ P (halfSpaceSigma G.action φ P (-1)) = 0 := by
    -- For every `N ≥ 1`, `shannonEntropy (P_{[0, N-1]}) ≥ (N - 1) * condEntropy μ P (halfSpaceSigma G.action φ P (-1))`!
    have hlower : ∀ N : ℕ, 1 ≤ N →
        ((N - 1 : ℕ) : ℝ) * condEntropy μ P (halfSpaceSigma G.action φ P (-1)) ≤
          shannonEntropy μ
            (partitionJoin G.action
              ((Finset.range N).image fun j : ℕ => Multiplicative.ofAdd ((j : ℤ) • ![s])) P) := by
      intro N hN
      induction N with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simpa using shannonEntropy_nonneg μ _
        | succ k =>
          -- Split `Finset.range (k + 2)` into `Finset.range (k + 1)` and `{k + 1}`.
          let S_prev := (Finset.range (k + 1)).image fun j : ℕ =>
            Multiplicative.ofAdd ((j : ℤ) • ![s])
          let g_top : Multiplicative (Fin 1 → ℤ) := Multiplicative.ofAdd (((k + 1 : ℕ) : ℤ) • ![s])
          let S_all := (Finset.range (k + 2)).image fun j : ℕ =>
            Multiplicative.ofAdd ((j : ℤ) • ![s])
          have hg_not_mem : g_top ∉ S_prev := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
            have h0 := congrFun (congrArg Multiplicative.toAdd hjeq) 0
            simp only [toAdd_ofAdd, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, g_top] at h0
            have hjlt : j < k + 1 := Finset.mem_range.mp hj
            have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> omega
            have : (j : ℤ) = ((k + 1 : ℕ) : ℤ) := mul_right_cancel₀ hs_ne h0
            omega
          have hS_eq : S_all = insert g_top S_prev := by
            simp only [S_all, S_prev, g_top, Finset.range_add_one, Finset.image_insert]
          -- Equivalence `(S_all → ι) ≃ ι × (S_prev → ι)`.
          let eS : (S_all → ι) ≃ ι × (S_prev → ι) :=
            { toFun := fun f => (f ⟨g_top, hS_eq ▸ Finset.mem_insert_self _ _⟩,
                fun g => f ⟨g.1, hS_eq ▸ Finset.mem_insert_of_mem g.2⟩)
              invFun := fun p g =>
                if h : g.1 = g_top then p.1
                else p.2 ⟨g.1, by
                  have hg' : g.1 ∈ insert g_top S_prev := hS_eq ▸ g.2
                  rw [Finset.mem_insert] at hg'
                  exact hg'.resolve_left h⟩
              left_inv := fun f => by
                funext g
                by_cases h : g.1 = g_top
                · simp only [h, ↓reduceDIte]; congr 1; exact Subtype.ext h.symm
                · simp [h]
              right_inv := fun ⟨x, f⟩ => by
                ext
                · simp
                · rename_i g
                  have hne : g.1 ≠ g_top := fun h => hg_not_mem (h ▸ g.2)
                  simp [hne] }
          have hH_split : shannonEntropy μ (partitionJoin G.action S_all P) =
              shannonEntropy μ (partitionJoin G.action S_prev P) +
              discCondEntropy μ (fun x => P (G.action.act g_top x)) (partitionJoin G.action S_prev P) := by
            rw [← shannonEntropy_congr_equiv μ eS (partitionJoin G.action S_all P)]
            have hcomp_eS : eS ∘ partitionJoin G.action S_all P =
                fun x => (P (G.action.act g_top x), partitionJoin G.action S_prev P x) := by
              ext x <;> rfl
            rw [hcomp_eS]
            exact shannonEntropy_prod_eq μ
              (fun i => (hP_m i).preimage (G.action.mp g_top).measurable)
              (fun f => by
                have : partitionJoin G.action S_prev P ⁻¹' {f} =
                    ⋂ g : S_prev, (G.action.act g.1) ⁻¹' (P ⁻¹' {f g}) := by
                  ext x; simp [partitionJoin, funext_iff]
                rw [this]
                exact MeasurableSet.iInter fun g => (hP_m (f g)).preimage (G.action.mp g.1).measurable)
          -- Shift by `g_top⁻¹` to compare `discCondEntropy` with `condEntropy μ P (halfSpaceSigma G.action φ P (-1))`!
          let B_shift : X → (S_prev → ι) := fun x g => P (G.action.act (g_top⁻¹ * g.1) x)
          have hB_shift_m : ∀ f : S_prev → ι, MeasurableSet (B_shift ⁻¹' {f}) := fun f => by
            have : B_shift ⁻¹' {f} = ⋂ g : S_prev, (G.action.act (g_top⁻¹ * g.1)) ⁻¹' (P ⁻¹' {f g}) := by
              ext x; simp [B_shift, funext_iff]
            rw [this]
            exact MeasurableSet.iInter fun g => (hP_m (f g)).preimage (G.action.mp _).measurable
          have hshift_disc : discCondEntropy μ (fun x => P (G.action.act g_top x))
              (partitionJoin G.action S_prev P) = discCondEntropy μ P B_shift := by
            unfold discCondEntropy
            refine Finset.sum_congr rfl fun f _ => ?_
            have h1 : μ.real (partitionJoin G.action S_prev P ⁻¹' {f}) = μ.real (B_shift ⁻¹' {f}) := by
              have hpre : partitionJoin G.action S_prev P ⁻¹' {f} =
                  (G.action.act g_top) ⁻¹' (B_shift ⁻¹' {f}) := by
                ext x
                simp only [Set.mem_preimage, Set.mem_singleton_iff, partitionJoin, B_shift, funext_iff]
                refine forall_congr' fun g => ?_
                rw [← G.action.act_mul, mul_assoc, mul_comm g.1 g_top, ← mul_assoc, inv_mul_cancel, one_mul]
              rw [hpre, Measure.real, Measure.real, (G.action.mp g_top).measure_preimage (hB_shift_m f).nullMeasurableSet]
            rw [h1]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have h2 : μ.real ((fun x => P (G.action.act g_top x)) ⁻¹' {i} ∩
                partitionJoin G.action S_prev P ⁻¹' {f}) = μ.real (P ⁻¹' {i} ∩ B_shift ⁻¹' {f}) := by
              have hpre : (fun x => P (G.action.act g_top x)) ⁻¹' {i} ∩
                  partitionJoin G.action S_prev P ⁻¹' {f} =
                  (G.action.act g_top) ⁻¹' (P ⁻¹' {i} ∩ B_shift ⁻¹' {f}) := by
                ext x
                simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, partitionJoin,
                  B_shift, funext_iff]
                refine and_congr_right fun _ => forall_congr' fun g => ?_
                rw [← G.action.act_mul, mul_assoc, mul_comm g.1 g_top, ← mul_assoc, inv_mul_cancel, one_mul]
              rw [hpre, Measure.real, Measure.real,
                  (G.action.mp g_top).measure_preimage ((hP_m i).inter (hB_shift_m f)).nullMeasurableSet]
            rw [h2]
          have hcomap_le : MeasurableSpace.comap B_shift ⊤ ≤ halfSpaceSigma G.action φ P (-1) := by
            intro A hA
            rcases hA with ⟨t, _, rfl⟩
            have hpre : B_shift ⁻¹' t =
                ⋃ f ∈ Finset.univ.filter (fun f => f ∈ t), ⋂ g : S_prev,
                  (fun x => P (G.action.act (g_top⁻¹ * g.1) x)) ⁻¹' {f g} := by
              ext x
              simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Set.mem_iInter, Set.mem_singleton_iff]
              exact ⟨fun h => ⟨B_shift x, h, fun _ => rfl⟩,
                fun ⟨f, hf, hfg⟩ => by have : B_shift x = f := funext hfg; rwa [this]⟩
            rw [hpre]
            refine MeasurableSet.biUnion (Finset.countable_toSet _) fun f _ =>
              MeasurableSet.iInter fun g => ?_
            -- Check `φ (g_top⁻¹ * g.1) ≤ -1`!
            have hφ_le : φ (g_top⁻¹ * g.1) ≤ -1 := by
              rcases Finset.mem_image.mp g.2 with ⟨j, hj, hjeq⟩
              have hjlt : j < k + 1 := Finset.mem_range.mp hj
              have hval : g_top⁻¹ * g.1 = Multiplicative.ofAdd ![((j : ℤ) - ((k + 1 : ℕ) : ℤ)) * s] := by
                rw [← hjeq]
                apply Multiplicative.toAdd.injective
                funext c'; fin_cases c'
                change -(((k + 1 : ℕ) : ℤ) * s) + (j : ℤ) * s = ((j : ℤ) - ((k + 1 : ℕ) : ℤ)) * s
                ring
              rw [hval, hφ_mul_s]
              have : (j : ℤ) - ((k + 1 : ℕ) : ℤ) ≤ -1 := by omega
              nlinarith
            exact le_iSup₂ (f := fun g (_ : φ g ≤ -1) =>
              MeasurableSpace.comap (fun x => P (G.action.act g x)) inferInstance)
              (g_top⁻¹ * g.1) hφ_le _ ⟨{f g}, MeasurableSet.singleton (f g), rfl⟩
          have hcond_ge : condEntropy μ P (halfSpaceSigma G.action φ P (-1)) ≤ discCondEntropy μ P B_shift := by
            rw [← condEntropy_comap_eq_discCondEntropy hP_m hB_shift_m]
            exact condEntropy_antitone hP_m hcomap_le hmPast_le
          have hih := ih (Nat.succ_pos k)
          have hcast : (((k + 2 - 1 : ℕ) : ℝ)) = (((k + 1 - 1 : ℕ) : ℝ)) + 1 := by
            push_cast; ring
          rw [hcast, add_mul, one_mul]
          linarith
    -- Divide by `N` and let `N → ∞`: since `dirEntropy1D G.action ![s] P = 0`, `condEntropy μ P (halfSpaceSigma G.action φ P (-1)) ≤ 0`.
    have hle0 : condEntropy μ P (halfSpaceSigma G.action φ P (-1)) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      unfold dirEntropy1D at hdir0
      have hbd_hi : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ =>
          if N = 0 then (0 : ℝ)
          else shannonEntropy μ
            (partitionJoin G.action
              ((Finset.range N).image fun j : ℕ => Multiplicative.ofAdd ((j : ℤ) • ![s])) P) /
            (N : ℝ)) := by
        refine isBoundedUnder_of ⟨Real.log (Fintype.card ι : ℝ), fun N => ?_⟩
        split_ifs with h0N
        · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
        · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0N)
          have hcard_le : ((Finset.range N).image fun j : ℕ =>
              Multiplicative.ofAdd ((j : ℤ) • ![s])).card ≤ N :=
            (Finset.card_image_le).trans (by simp)
          have hle := shannonEntropy_le_log_card μ (A := partitionJoin G.action
            ((Finset.range N).image fun j : ℕ => Multiplicative.ofAdd ((j : ℤ) • ![s])) P)
            (fun f => by
              have : partitionJoin G.action _ P ⁻¹' {f} = ⋂ g : _, (G.action.act g.1) ⁻¹' (P ⁻¹' {f g}) := by
                ext x; simp [partitionJoin, funext_iff]
              rw [this]
              exact MeasurableSet.iInter fun g => (hP_m (f g)).preimage (G.action.mp g.1).measurable)
          rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.log_pow] at hle
          have hlog_nn : 0 ≤ Real.log (Fintype.card ι : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
          have hcard_leR : (((Finset.range N).image fun j : ℕ =>
              Multiplicative.ofAdd ((j : ℤ) • ![s])).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast hcard_le
          exact (div_le_iff₀ hNpos).mpr (by rw [mul_comm (Real.log _)]; exact le_trans hle (mul_le_mul_of_nonneg_right hcard_leR hlog_nn))
      have hev := eventually_lt_of_limsup_lt (b := condEntropy μ P (halfSpaceSigma G.action φ P (-1)) / 2)
        (by rw [hdir0]; exact half_pos hpos) hbd_hi
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
      let N := max N₀ 2
      have hN_lt := hN₀ N (le_max_left _ _)
      have hN2 : 2 ≤ N := le_max_right _ _
      have hN0' : N ≠ 0 := by omega
      simp only [hN0', ↓reduceIte] at hN_lt
      have hlo := hlower N (by omega)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hhalf : (1 / 2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hNpos]
        have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        rw [this]
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      have hge_half : condEntropy μ P (halfSpaceSigma G.action φ P (-1)) / 2 ≤
          shannonEntropy μ
            (partitionJoin G.action
              ((Finset.range N).image fun j : ℕ => Multiplicative.ofAdd ((j : ℤ) • ![s])) P) /
            (N : ℝ) := by
        calc
          condEntropy μ P (halfSpaceSigma G.action φ P (-1)) / 2 =
              (1 / 2 : ℝ) * condEntropy μ P (halfSpaceSigma G.action φ P (-1)) := by ring
          _ ≤ (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * condEntropy μ P (halfSpaceSigma G.action φ P (-1)) := by gcongr
          _ = (((N - 1 : ℕ) : ℝ) * condEntropy μ P (halfSpaceSigma G.action φ P (-1))) / (N : ℝ) := by ring
          _ ≤ shannonEntropy μ _ / (N : ℝ) := by gcongr
      linarith
    have hge0 : 0 ≤ condEntropy μ P (halfSpaceSigma G.action φ P (-1)) := by
      unfold condEntropy
      refine integral_nonneg_of_ae ?_
      have hall : ∀ᵐ x ∂μ, ∀ i : ι,
          0 ≤ (μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)]) x ∧
          (μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)]) x ≤ 1 := by
        refine ae_all_iff.mpr fun i => ?_
        have hnn : 0 ≤ᵐ[μ] μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)] :=
          condExp_nonneg (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        have hle1 : μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
          have h1 : (P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
            Filter.Eventually.of_forall fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x
          have h2 := condExp_mono (m := halfSpaceSigma G.action φ P (-1)) ((integrable_const (1 : ℝ)).indicator (hP_m i)) (integrable_const 1) h1
          rwa [condExp_const hmPast_le] at h2
        exact hnn.and hle1
      filter_upwards [hall] with x hx
      exact Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hx i).1 (hx i).2
    exact le_antisymm hle0 hge0
  -- Step 2: From `condEntropy μ P (halfSpaceSigma G.action φ P (-1)) = 0`, every fiber `P⁻¹' {i}` agrees mod null with a past-measurable set!
  have hfiber_past : ∀ i : ι,
      ∃ B : Set X, MeasurableSet[halfSpaceSigma G.action φ P (-1)] B ∧ μ (symmDiff (P ⁻¹' {i}) B) = 0 := by
    intro i
    let f := μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)]
    have : SigmaFinite (μ.trim hmPast_le) := isFiniteMeasure_trim hmPast_le |>.toSigmaFinite
    have hf_nn : 0 ≤ᵐ[μ] f :=
      condExp_nonneg (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hf_le1 : f ≤ᵐ[μ] fun _ => (1 : ℝ) := by
      have h1 : (P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
        Filter.Eventually.of_forall fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x
      have h2 := condExp_mono (m := halfSpaceSigma G.action φ P (-1)) ((integrable_const (1 : ℝ)).indicator (hP_m i)) (integrable_const 1) h1
      rwa [condExp_const hmPast_le] at h2
    -- Each summand `∫ negMulLog (f_j) ≥ 0` and their sum is `0`, so `∫ negMulLog (f i) = 0`.
    have hint_j : ∀ j : ι,
        Integrable (fun x => Real.negMulLog ((μ[(P ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)]) x)) μ := by
      intro j
      have hj_nn : 0 ≤ᵐ[μ] μ[(P ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)] :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      have hj_le1 : μ[(P ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
        have h1 : (P ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
          Filter.Eventually.of_forall fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x
        have h2 := condExp_mono (m := halfSpaceSigma G.action φ P (-1)) ((integrable_const (1 : ℝ)).indicator (hP_m j)) (integrable_const 1) h1
        rwa [condExp_const hmPast_le] at h2
      refine Integrable.of_bound (Real.continuous_negMulLog.comp_aestronglyMeasurable
        integrable_condExp.aestronglyMeasurable) 1 ?_
      filter_upwards [hj_nn, hj_le1] with x hx0 hx1
      simp only [Pi.zero_apply] at hx0
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg hx0 hx1)]
      have := Real.self_sub_one_le_mul_log hx0; rw [Real.negMulLog, neg_mul]; linarith
    have hint_zero : ∫ x, Real.negMulLog (f x) ∂μ = 0 := by
      have hsum0 : ∑ j : ι, ∫ x, Real.negMulLog ((μ[(P ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)]) x) ∂μ = 0 := by
        rw [← integral_finset_sum_t Finset.univ _ (fun j _ => hint_j j)]
        exact hcond_past_zero
      have hnn_j : ∀ j ∈ Finset.univ,
          0 ≤ ∫ x, Real.negMulLog ((μ[(P ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)]) x) ∂μ := by
        intro j _
        refine integral_nonneg_of_ae ?_
        have hj_nn : 0 ≤ᵐ[μ] μ[(P ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)] :=
          condExp_nonneg (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        have hj_le1 : μ[(P ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | halfSpaceSigma G.action φ P (-1)] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
          have h1 : (P ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
            Filter.Eventually.of_forall fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x
          have h2 := condExp_mono (m := halfSpaceSigma G.action φ P (-1)) ((integrable_const (1 : ℝ)).indicator (hP_m j)) (integrable_const 1) h1
          rwa [condExp_const hmPast_le] at h2
        filter_upwards [hj_nn, hj_le1] with x hx0 hx1
        exact Real.negMulLog_nonneg hx0 hx1
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn_j).mp hsum0 i (Finset.mem_univ i)
    have hae_01 : ∀ᵐ x ∂μ, f x = 0 ∨ f x = 1 := by
      have hae_nml0 : (fun x => Real.negMulLog (f x)) =ᵐ[μ] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hint_j i)).mp hint_zero
        filter_upwards [hf_nn, hf_le1] with x hx0 hx1
        exact Real.negMulLog_nonneg hx0 hx1
      filter_upwards [hf_nn, hf_le1, hae_nml0] with x hx0 hx1 h0
      simp only [Pi.zero_apply] at h0
      by_contra hnot
      push Not at hnot
      have hpos : 0 < f x := lt_of_le_of_ne hx0 (Ne.symm hnot.1)
      have hlt1 : f x < 1 := lt_of_le_of_ne hx1 hnot.2
      have hlog_neg : Real.log (f x) < 0 := Real.log_neg hpos hlt1
      have hmul_pos : 0 < Real.negMulLog (f x) := by
        unfold Real.negMulLog; nlinarith
      linarith
    -- Set `B = {x | 1 / 2 ≤ f x}`, which is `halfSpaceSigma G.action φ P (-1)`-measurable!
    let B : Set X := f ⁻¹' Set.Ici (1 / 2 : ℝ)
    have hB_meas : MeasurableSet[halfSpaceSigma G.action φ P (-1)] B :=
      stronglyMeasurable_condExp.measurable measurableSet_Ici
    refine ⟨B, hB_meas, ?_⟩
    -- Compute `∫_B 1_{P⁻¹{i}} = ∫_B f = μ.real B` and `∫_{Bᶜ} 1_{P⁻¹{i}} = ∫_{Bᶜ} f = 0`!
    have hB_int : ∫ x in B, (P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real B := by
      rw [← setIntegral_condExp hmPast_le ((integrable_const 1).indicator (hP_m i)) hB_meas]
      rw [setIntegral_congr_ae (hmPast_le B hB_meas) (by
        filter_upwards [hae_01] with x hx hmem
        rcases hx with h0 | h1'
        · exfalso; have : (1 / 2 : ℝ) ≤ f x := hmem; linarith
        · exact h1'), setIntegral_const, smul_eq_mul, mul_one]
    have hBc_int : ∫ x in Bᶜ, (P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) x ∂μ = 0 := by
      rw [← setIntegral_condExp hmPast_le ((integrable_const 1).indicator (hP_m i)) hB_meas.compl]
      rw [setIntegral_congr_ae (hmPast_le Bᶜ hB_meas.compl) (by
        filter_upwards [hae_01] with x hx hmem
        rcases hx with h0 | h1'
        · exact h0
        · exfalso; have : ¬ (1 / 2 : ℝ) ≤ f x := hmem; linarith), integral_zero]
    rw [setIntegral_indicator (hP_m i), setIntegral_const, smul_eq_mul, mul_one] at hB_int hBc_int
    have h1 : μ (B \ P ⁻¹' {i}) = 0 := by
      have hreal : μ.real (B \ P ⁻¹' {i}) = 0 := by
        have hdiff := measureReal_sdiff (μ := μ) Set.inter_subset_left
          ((hmPast_le B hB_meas).inter (hP_m i)) (measure_ne_top μ B)
        have hset : B \ (B ∩ P ⁻¹' {i}) = B \ P ⁻¹' {i} := by ext x; simp
        rw [hset, hB_int, sub_self] at hdiff
        exact hdiff
      exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top μ _)
    have h2 : μ (P ⁻¹' {i} \ B) = 0 := by
      have hset : Bᶜ ∩ P ⁻¹' {i} = P ⁻¹' {i} \ B := by ext x; simp [and_comm]
      rw [hset] at hBc_int
      exact (ENNReal.toReal_eq_zero_iff _).mp hBc_int |>.resolve_right (measure_ne_top μ _)
    have hsym : symmDiff (P ⁻¹' {i}) B = (P ⁻¹' {i} \ B) ∪ (B \ P ⁻¹' {i}) := rfl
    rw [hsym]
    exact measure_union_null h2 h1
  -- Step 3: For every `k : ℤ`, every `H_k`-measurable set agrees mod null with an `H_{k-1}`-measurable set!
  let H : ℤ → MeasurableSpace X := fun k => halfSpaceSigma G.action φ P (k * c)
  have hH_step : ∀ (k : ℤ) (E : Set X), MeasurableSet[H k] E →
      ∃ F : Set X, MeasurableSet[H (k - 1)] F ∧ μ (symmDiff E F) = 0 := by
    intro k
    have hle : H k ≤ modNullSigma μ (H (k - 1)) := by
      refine iSup₂_le fun g hg => ?_
      intro E hE
      rcases hE with ⟨t, _, rfl⟩
      have hpre : (fun x => P (G.action.act g x)) ⁻¹' t =
          ⋃ i ∈ Finset.univ.filter (fun i => i ∈ t), (fun x => P (G.action.act g x)) ⁻¹' {i} := by
        ext x; simp
      rw [hpre]
      -- Each fiber `(fun x => P (G.action.act g x)) ⁻¹' {i}` is in `modNullSigma μ (H (k - 1))`!
      refine @MeasurableSet.biUnion _ _ (modNullSigma μ (H (k - 1))) _ _ (Finset.countable_toSet _) fun i _ => ?_
      -- Write `g = ofAdd ![n * s]` for unique `n : ℤ`.
      let n : ℤ := Multiplicative.toAdd g 0 * s
      have hs_sq : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
      have hg_eq : g = Multiplicative.ofAdd ![n * s] := by
        apply Multiplicative.toAdd.injective; funext c'; fin_cases c'
        change Multiplicative.toAdd g 0 = Multiplicative.toAdd g 0 * s * s
        rw [mul_assoc, hs_sq, mul_one]
      have hn_le : n ≤ k := by
        rw [hg_eq, hφ_mul_s] at hg
        nlinarith
      rcases lt_or_eq_of_le hn_le with hlt | hnk
      · -- `n ≤ k - 1`, so `φ g = n * c ≤ (k - 1) * c`: already `H (k - 1)`-measurable!
        have hφg : φ g ≤ (k - 1) * c := by
          rw [hg_eq, hφ_mul_s]
          nlinarith
        refine ⟨(fun x => P (G.action.act g x)) ⁻¹' {i}, ?_, by simp⟩
        exact le_iSup₂ (f := fun g' (_ : φ g' ≤ (k - 1) * c) =>
          MeasurableSpace.comap (fun x => P (G.action.act g' x)) inferInstance)
          g hφg _ ⟨{i}, MeasurableSet.singleton i, rfl⟩
      · -- `n = k`: shift `hfiber_past i` by `g`!
        obtain ⟨B, hB_past, hB_null⟩ := hfiber_past i
        refine ⟨(G.action.act g) ⁻¹' B, ?_, ?_⟩
        · -- Show `comap (G.action.act g) (halfSpaceSigma G.action φ P (-1)) ≤ H (k - 1)`!
          have hcomap : MeasurableSpace.comap (G.action.act g) (halfSpaceSigma G.action φ P (-1)) ≤ H (k - 1) := by
            unfold halfSpaceSigma
            rw [MeasurableSpace.comap_iSup]
            refine iSup_le fun g' => ?_
            rw [MeasurableSpace.comap_iSup]
            refine iSup_le fun hg' => ?_
            rw [MeasurableSpace.comap_comp]
            have hcomp : (fun x => P (G.action.act g' x)) ∘ (G.action.act g) =
                fun x => P (G.action.act (g' * g) x) := by
              ext x; simp [G.action.act_mul]
            rw [hcomp]
            have hφ_sum : φ (g' * g) ≤ (k - 1) * c := by
              rw [φ.map_mul', hg_eq, hφ_mul_s, hnk]
              -- Since `φ g' ≤ -1` and `φ g'` is a multiple of `c`, `φ g' ≤ -c`!
              let m' : ℤ := Multiplicative.toAdd g' 0 * s
              have hg'_eq : g' = Multiplicative.ofAdd ![m' * s] := by
                apply Multiplicative.toAdd.injective; funext c'; fin_cases c'
                change Multiplicative.toAdd g' 0 = Multiplicative.toAdd g' 0 * s * s
                rw [mul_assoc, hs_sq, mul_one]
              rw [hg'_eq, hφ_mul_s] at hg' ⊢
              have hm'_neg : m' ≤ -1 := by nlinarith
              nlinarith
            exact le_iSup₂ (f := fun g'' (_ : φ g'' ≤ (k - 1) * c) =>
              MeasurableSpace.comap (fun x => P (G.action.act g'' x)) inferInstance)
              (g' * g) hφ_sum
          exact hcomap _ ⟨B, hB_past, rfl⟩
        · have hpre_sym : symmDiff ((fun x => P (G.action.act g x)) ⁻¹' {i}) ((G.action.act g) ⁻¹' B) =
              (G.action.act g) ⁻¹' (symmDiff (P ⁻¹' {i}) B) := by
            ext x; simp [symmDiff]
          rw [hpre_sym]
          have hsym_meas : MeasurableSet (symmDiff (P ⁻¹' {i}) B) :=
            (hP_m i).symmDiff (hmPast_le B hB_past)
          rw [(G.action.mp g).measure_preimage hsym_meas.nullMeasurableSet, hB_null]
    exact fun E hE => hle E hE
  -- Step 4: By induction on `N : ℕ`, every `H k`-measurable set agrees mod null with an `H (k - N)`-measurable set!
  have hH_drop : ∀ (k : ℤ) (N : ℕ) (E : Set X), MeasurableSet[H k] E →
      ∃ F : Set X, MeasurableSet[H (k - (N : ℤ))] F ∧ μ (symmDiff E F) = 0 := by
    intro k N
    induction N with
    | zero => intro E hE; exact ⟨E, by rw [Nat.cast_zero, sub_zero]; exact hE, by simp⟩
    | succ n ih =>
      intro E hE
      obtain ⟨F₁, hF₁m, hF₁0⟩ := ih E hE
      obtain ⟨F₂, hF₂m, hF₂0⟩ := hH_step (k - (n : ℤ)) F₁ hF₁m
      refine ⟨F₂, by rwa [show k - (n : ℤ) - 1 = k - ((n + 1 : ℕ) : ℤ) by push_cast; ring] at hF₂m, ?_⟩
      exact measure_mono_null (symmDiff_triangle_t E F₁ F₂) (measure_union_null hF₁0 hF₂0)
  -- Step 5: Every `H k`-measurable set agrees mod null with a `halfSpaceTail G.action φ P`-measurable set!
  have hH_to_tail : ∀ (k : ℤ) (E : Set X), MeasurableSet[H k] E →
      ∃ B : Set X, MeasurableSet[halfSpaceTail G.action φ P] B ∧ μ (symmDiff E B) = 0 := by
    intro k E hE
    have hexF : ∀ N : ℕ, ∃ F : Set X, MeasurableSet[H (k - (N : ℤ))] F ∧ μ (symmDiff E F) = 0 :=
      fun N => hH_drop k N E hE
    choose F hFm hF0 using hexF
    -- Take `B = ⋂ M : ℕ, ⋃ j : ℕ, F (M + j)` (limsup of `F N`)!
    let B : Set X := ⋂ M : ℕ, ⋃ j : ℕ, F (M + j)
    have hB_tail : MeasurableSet[halfSpaceTail G.action φ P] B := by
      unfold halfSpaceTail
      rw [MeasurableSpace.measurableSet_iInf]
      intro m
      -- Choose `M : ℕ` with `k - M ≤ min m 0 ≤ 0`, so `(k - (M + j)) * c ≤ min m 0 ≤ m`!
      let M : ℕ := (k - min m 0).toNat + 1
      have hM_le : ∀ j : ℕ, H (k - ((M + j : ℕ) : ℤ)) ≤ halfSpaceSigma G.action φ P m := by
        intro j
        refine iSup₂_le fun g hg => ?_
        have hle_m : φ g ≤ m := by
          have h1 : k - ((M + j : ℕ) : ℤ) ≤ min m 0 := by dsimp only [M]; omega
          have hle0 : k - ((M + j : ℕ) : ℤ) ≤ 0 := le_trans h1 (min_le_right m 0)
          have hlem : k - ((M + j : ℕ) : ℤ) ≤ m := le_trans h1 (min_le_left m 0)
          have h2 : (k - ((M + j : ℕ) : ℤ)) * c ≤ m := by nlinarith
          exact le_trans hg h2
        exact le_iSup₂ (f := fun g' (_ : φ g' ≤ m) =>
          MeasurableSpace.comap (fun x => P (G.action.act g' x)) inferInstance) g hle_m
      have hB_eq : B = ⋂ M' : ℕ, ⋃ j : ℕ, F ((M + M') + j) := by
        ext x
        simp only [B, Set.mem_iInter, Set.mem_iUnion]
        constructor
        · intro h M'; exact h (M + M')
        · intro h M'
          obtain ⟨j, hj⟩ := h M'
          exact ⟨M + j, by rwa [show M' + (M + j) = M + M' + j by omega]⟩
      rw [hB_eq]
      refine MeasurableSet.iInter fun M' => MeasurableSet.iUnion fun j => ?_
      have hFm' : MeasurableSet[H (k - ((M + (M' + j) : ℕ) : ℤ))] (F ((M + M') + j)) := by
        have heq : M + M' + j = M + (M' + j) := Nat.add_assoc M M' j
        rw [heq]
        exact hFm (M + (M' + j))
      exact hM_le (M' + j) _ hFm'
    have hB_null : μ (symmDiff E B) = 0 := by
      have hsub : symmDiff E B ⊆ ⋃ N : ℕ, symmDiff E (F N) := by
        intro x hx
        by_contra hnot
        simp only [Set.mem_iUnion, not_exists] at hnot
        have heq : ∀ N : ℕ, x ∈ E ↔ x ∈ F N := fun N => by
          constructor
          · intro hxE; by_contra hxF; exact hnot N (Or.inl ⟨hxE, hxF⟩)
          · intro hxF; by_contra hxE; exact hnot N (Or.inr ⟨hxF, hxE⟩)
        have hEB : x ∈ E ↔ x ∈ B := by
          simp only [B, Set.mem_iInter, Set.mem_iUnion]
          constructor
          · intro hxE M; exact ⟨0, (heq (M + 0)).mp hxE⟩
          · intro hB; obtain ⟨j, hj⟩ := hB 0; exact (heq (0 + j)).mpr hj
        rcases hx with ⟨hxE, hxB⟩ | ⟨hxB, hxE⟩
        · exact hxB (hEB.mp hxE)
        · exact hxE (hEB.mpr hxB)
      exact measure_mono_null hsub (measure_iUnion_null hF0)
    exact ⟨B, hB_tail, hB_null⟩
  -- Step 6: Finally, the sets agreeing mod null with a `halfSpaceTail`-measurable set form a σ-algebra
  -- containing every `comap (P ∘ G.action.act g) ⊤` (since every `g` lies in `H k` for some `k`)!
  have hle : (⨆ g : Multiplicative (Fin 1 → ℤ),
      MeasurableSpace.comap (fun x => P (G.action.act g x)) inferInstance) ≤
      modNullSigma μ (halfSpaceTail G.action φ P) := by
    refine iSup_le fun g => ?_
    let n : ℤ := Multiplicative.toAdd g 0 * s
    have hs_sq : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hg_eq : g = Multiplicative.ofAdd ![n * s] := by
      apply Multiplicative.toAdd.injective; funext c'; fin_cases c'
      change Multiplicative.toAdd g 0 = Multiplicative.toAdd g 0 * s * s
      rw [mul_assoc, hs_sq, mul_one]
    have hφg : φ g ≤ n * c := by rw [hg_eq, hφ_mul_s]
    intro E hE
    exact hH_to_tail n E
      (le_iSup₂ (f := fun g' (_ : φ g' ≤ n * c) =>
        MeasurableSpace.comap (fun x => P (G.action.act g' x)) inferInstance) g hφg E hE)
  exact fun A hA => hle A hA

end RieszEntropy

end BoxGowers
