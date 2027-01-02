/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs
public import BoxGowers.Proofs.Lemma7_Gowers
public import BoxGowers.Proofs.Remark8_Lacunary
public import BoxGowers.Proofs.Lemma10_EdgeCover
public import BoxGowers.Proofs.Lemma11_Collision
public import BoxGowers.Proofs.Theorem1_Box
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# BoxGowers.Proofs.Theorem5a_GaussianBoost — Edge-cover Gowers boosting for Gaussian `ℤ^r`-actions

Complete Lean 4 formalization of **Theorem 5(a)** (`thm:gaussian`(a))
of the paper, for BOTH the untwisted case (`prodSeq`) and the one-ratio unitary cocycle twisted
case (`twistedProdSeq`):
- `theorem5a_gaussian_reduction_untwisted`: untwisted reduction on arbitrary products
  `Y₀ = Z × X_dec` and extensions `π : Y → Y₀`, giving a single conull set on which
  (i) all finite-interval Gowers norms `U^q([1, N])` vanish (`q ≥ 1`) and
  (ii) weighted averages vanish simultaneously for all nilsequences `w` of every finite step;
  plus fixed bounded weight vanishing for `α > 1`.
- `theorem5a_gaussian_reduction_twisted`: one-ratio unitary-cocycle twisted counterpart.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace BoxGowers

/-! ### Section 1: Elementary helpers (scaling, nilsequence boundedness, lacunary summability, `vecSupNorm`) -/

private lemma tendsto_finset_sum_zero {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun N => ∑ i ∈ s, f i N) atTop (nhds 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [zero_add] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Fin.sum_univ_succ]
    rfl

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_map_toList_sum {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma parityConj_smul_real (m : ℕ) (c : ℝ) (z : ℂ) :
    parityConj m ((c : ℂ) * z) = (c : ℂ) * parityConj m z := by
  unfold parityConj
  split_ifs <;> simp

private lemma parityConj_mul_complex (m : ℕ) (c z : ℂ) :
    parityConj m (c * z) = parityConj m c * parityConj m z := by
  unfold parityConj
  split_ifs <;> simp

private lemma gowersNorm_smul_complex {r N : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) (c : ℂ) :
    gowersNorm r N (fun n => c * a n) = ‖c‖ * gowersNorm r N a := by
  have hN0 : N ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  by_cases hr1 : r = 1
  · subst hr1
    simp only [gowersNorm, hN0, Nat.one_ne_zero, or_self, ↓reduceIte]
    rw [← Finset.mul_sum, mul_left_comm, norm_mul]
  · have hr2 : 2 ≤ r := by omega
    have ha' : IsSupportedOnIcc N (fun n => c * a n) := fun n hn => by simp [ha n hn]
    have hpow : (gowersNorm r N (fun n => c * a n)) ^ (2 ^ r) =
        (‖c‖ * gowersNorm r N a) ^ (2 ^ r) := by
      rw [gowersNorm_pow_eq_norm_inner hN hr2 ha', mul_pow,
        gowersNorm_pow_eq_norm_inner hN hr2 ha]
      simp only [gowersInner, hN0, ↓reduceIte]
      have hfactor : ∀ (n : ℤ) (h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ)),
          ∏ ε : Fin r → Bool,
            parityConj (cubeWeight ε) (c * a (n + cubeDot ε (fun j => (h j).1))) =
          (∏ ε : Fin r → Bool, parityConj (cubeWeight ε) c) *
            ∏ ε : Fin r → Bool,
              parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1))) := by
        intro n h
        simp_rw [parityConj_mul_complex]
        exact Finset.prod_mul_distrib
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [mul_left_comm, norm_mul, norm_prod]
      congr 1
      calc
        ∏ ε : Fin r → Bool, ‖parityConj (cubeWeight ε) c‖
            = ∏ _ε : Fin r → Bool, ‖c‖ :=
              Finset.prod_congr rfl fun ε _ => parityConj_norm _ _
        _ = ‖c‖ ^ (2 ^ r) := by simp [Fintype.card_fin]
    have h1 : 0 ≤ gowersNorm r N (fun n => c * a n) := gowersNorm_nonneg ha'
    have h2 : 0 ≤ ‖c‖ * gowersNorm r N a := mul_nonneg (norm_nonneg _) (gowersNorm_nonneg ha)
    exact (pow_left_inj₀ h1 h2 (by positivity : 2 ^ r ≠ 0)).mp hpow

private lemma gowersNorm_finset_sum_le_gen {ι : Type*} {r N : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (S : Finset ι) (g : ι → ℤ → ℂ) (hg : ∀ i ∈ S, IsSupportedOnIcc N (g i)) :
    gowersNorm r N (fun n => ∑ i ∈ S, g i n) ≤ ∑ i ∈ S, gowersNorm r N (g i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simpa [Pi.zero_def] using le_of_eq (gowersNorm_zero r N)
  | @insert a S ha ih =>
    have hsupp_a : IsSupportedOnIcc N (g a) := hg a (Finset.mem_insert_self a S)
    have hsupp_S : IsSupportedOnIcc N (fun n => ∑ i ∈ S, g i n) := fun n hn =>
      Finset.sum_eq_zero fun i hi => hg i (Finset.mem_insert_of_mem hi) n hn
    have hfun : (fun n => ∑ i ∈ insert a S, g i n) = g a + fun n => ∑ i ∈ S, g i n := by
      ext n; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact le_trans (lemma7a_triangle hN hr hsupp_a hsupp_S)
      (add_le_add le_rfl (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma multAvg_eq_Icc_int (w : ℤ → ℂ) (g : ℤ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    multAvg (fun n => w (n : ℤ)) g N =
      ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * g n := by
  have hN0 : N ≠ 0 := by omega
  simp only [multAvg, hN0, ↓reduceIte]
  congr 1
  refine Finset.sum_nbij' (fun n : ℕ => (n : ℤ)) (fun n : ℤ => n.toNat) ?_ ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro n _; simp
  · intro n hn; simp only [Finset.mem_Icc] at hn; omega
  · intro n _; rfl

private lemma gowersNorm_one_truncSeq_eq (g : ℤ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    gowersNorm 1 N (truncSeq N g) =
      ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), g n‖ := by
  have hN0 : N ≠ 0 := by omega
  simp only [gowersNorm, hN0, Nat.one_ne_zero, or_self, ↓reduceIte]
  congr 2
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_Icc] at hn
  simp [truncSeq, hn.1, hn.2]

/-- Every nilsequence is bounded on `ℤ`. -/
private lemma isNilsequence_bounded {w : ℤ → ℂ} (hw : IsNilsequence w) :
    ∃ W : ℝ, 0 < W ∧ ∀ n : ℤ, ‖w n‖ ≤ W := by
  rcases hw with ⟨s, _, happrox⟩
  obtain ⟨v, ⟨_, M, F, hv⟩, hdist⟩ := happrox 1 zero_lt_one
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
  refine ⟨max C 0 + 1, by positivity, fun n => ?_⟩
  have hvn : ‖v n‖ ≤ C := by
    rw [hv n]
    exact hC (QuotientGroup.mk (M.g ^ n * M.x₀)) (Set.mem_univ _)
  calc
    ‖w n‖ = ‖(w n - v n) + v n‖ := by ring_nf
    _ ≤ ‖w n - v n‖ + ‖v n‖ := norm_add_le _ _
    _ ≤ 1 + C := add_le_add (hdist n).le hvn
    _ ≤ max C 0 + 1 := by linarith [le_max_left C 0]

private lemma vecSupNorm_add_le {r : ℕ} (u v : Fin r → ℤ) :
    vecSupNorm (fun c => u c + v c) ≤ vecSupNorm u + vecSupNorm v := by
  unfold vecSupNorm
  refine Finset.sup_le fun c _ => ?_
  calc
    (u c + v c).natAbs ≤ (u c).natAbs + (v c).natAbs := Int.natAbs_add_le _ _
    _ ≤ Finset.univ.sup (fun c => (u c).natAbs) + Finset.univ.sup (fun c => (v c).natAbs) :=
      Nat.add_le_add (Finset.le_sup (f := fun c : Fin r => (u c).natAbs) (Finset.mem_univ c))
        (Finset.le_sup (f := fun c : Fin r => (v c).natAbs) (Finset.mem_univ c))

private lemma vecSupNorm_neg {r : ℕ} (u : Fin r → ℤ) :
    vecSupNorm (fun c => -u c) = vecSupNorm u := by
  unfold vecSupNorm
  refine Finset.sup_congr rfl fun c _ => Int.natAbs_neg _

private lemma vecSupNorm_sub_le {r : ℕ} (u v : Fin r → ℤ) :
    vecSupNorm (fun c => u c - v c) ≤ vecSupNorm u + vecSupNorm v := by
  have h : (fun c => u c - v c) = fun c => u c + (-v c) := by ext c; ring
  rw [h]
  exact (vecSupNorm_add_le u (fun c => -v c)).trans (by rw [vecSupNorm_neg])

private lemma vecSupNorm_le_add_sub {r : ℕ} (u v : Fin r → ℤ) :
    vecSupNorm u ≤ vecSupNorm (fun c => u c + v c) + vecSupNorm v := by
  have h : u = fun c => (u c + v c) - v c := by ext c; ring
  conv_lhs => rw [h]
  exact vecSupNorm_sub_le (fun c => u c + v c) v

private lemma add_rpow_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    have := le_max_left a b
    have := le_max_right a b
    linarith
  have h2 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (add_nonneg ha hb) h1 hp
  rw [Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))] at h2
  have h3 : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left hba]
      linarith [Real.rpow_nonneg hb p]
  exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two p))

/-- Along `N_j = ⌊(1 + η)^j⌋` (`η > 0`), `(log N_j)^(-β) + N_j^(-γ)` is summable whenever
`β > 1` and `γ > 0`. -/
private lemma summable_lacunary_log_pow_add {η β γ : ℝ} (hη : 0 < η) (hβ : 1 < β) (hγ : 0 < γ) :
    Summable (fun j : ℕ =>
      (Real.log (Nat.floor ((1 + η) ^ j) : ℝ)) ^ (-β) +
        (Nat.floor ((1 + η) ^ j) : ℝ) ^ (-γ)) := by
  have h1η : (1 : ℝ) < 1 + η := by linarith
  have hc_pos : 0 < Real.log (1 + η) := Real.log_pos h1η
  set c : ℝ := Real.log (1 + η)
  obtain ⟨J₁, hJ₁⟩ := (tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt h1η)) (2 : ℝ)
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (2 * Real.log 2 / c)
  let J := max (max J₁ J₂) 2
  rw [← summable_nat_add_iff J]
  have hN_lower : ∀ m : ℕ, (1 / 2 : ℝ) * (1 + η) ^ (m + J) ≤ (Nat.floor ((1 + η) ^ (m + J)) : ℝ) := by
    intro m
    have hge2 : (2 : ℝ) ≤ (1 + η) ^ (m + J) := hJ₁ (m + J) (by omega)
    have hlt : (1 + η) ^ (m + J) < (Nat.floor ((1 + η) ^ (m + J)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hlog_lower : ∀ m : ℕ, (c / 2) * ((m + J : ℕ) : ℝ) ≤
      Real.log (Nat.floor ((1 + η) ^ (m + J)) : ℝ) := by
    intro m
    have hpos_half : (0 : ℝ) < (1 / 2 : ℝ) * (1 + η) ^ (m + J) := by positivity
    have hle := hN_lower m
    have hlog1 : Real.log ((1 / 2 : ℝ) * (1 + η) ^ (m + J)) ≤
        Real.log (Nat.floor ((1 + η) ^ (m + J)) : ℝ) := Real.log_le_log hpos_half hle
    have hlog_eq : Real.log ((1 / 2 : ℝ) * (1 + η) ^ (m + J)) =
        ((m + J : ℕ) : ℝ) * c - Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, one_div, Real.log_inv]
      ring
    rw [hlog_eq] at hlog1
    have hJ2_lt : 2 * Real.log 2 / c < ((m + J : ℕ) : ℝ) :=
      lt_of_lt_of_le hJ₂ (by exact_mod_cast (by omega : J₂ ≤ m + J))
    have h2log2 : Real.log 2 < (c / 2) * ((m + J : ℕ) : ℝ) := by
      have := (div_lt_iff₀ hc_pos).mp hJ2_lt
      linarith
    linarith
  -- Part 1: `(log N_{m+J})^(-β)` dominated by `C * (m + J)^(-β)`
  have hsum1 : Summable (fun m : ℕ => (Real.log (Nat.floor ((1 + η) ^ (m + J)) : ℝ)) ^ (-β)) := by
    have hdom : Summable (fun m : ℕ => (c / 2) ^ (-β) * (((m + J : ℕ) : ℝ) ^ β)⁻¹) := by
      have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ β)⁻¹) :=
        Real.summable_nat_rpow_inv.mpr hβ
      exact ((summable_nat_add_iff J).mpr hbase).mul_left ((c / 2) ^ (-β))
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hdom
    · have hge : (0 : ℝ) < Real.log (Nat.floor ((1 + η) ^ (m + J)) : ℝ) :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < (c / 2) * ((m + J : ℕ) : ℝ)) (hlog_lower m)
      exact Real.rpow_nonneg hge.le _
    · have hpos1 : (0 : ℝ) < (c / 2) * ((m + J : ℕ) : ℝ) := by positivity
      have hle := Real.rpow_le_rpow_of_nonpos hpos1 (hlog_lower m) (by linarith : -β ≤ 0)
      rw [Real.mul_rpow (by positivity) (by positivity)] at hle
      rwa [Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((m + J : ℕ) : ℝ))] at hle
  -- Part 2: `N_{m+J}^(-γ)` dominated by geometric series `2^γ * ((1 + η)^(-γ))^(m + J)`
  have hsum2 : Summable (fun m : ℕ => (Nat.floor ((1 + η) ^ (m + J)) : ℝ) ^ (-γ)) := by
    set q : ℝ := (1 + η) ^ (-γ)
    have hq_nn : 0 ≤ q := Real.rpow_nonneg (by linarith) _
    have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1η (by linarith)
    have hdom : Summable (fun m : ℕ => (2 : ℝ) ^ γ * q ^ (m + J)) :=
      ((summable_nat_add_iff J).mpr (summable_geometric_of_lt_one hq_nn hq_lt1)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hdom
    · have hpos : (0 : ℝ) < (Nat.floor ((1 + η) ^ (m + J)) : ℝ) :=
        lt_of_lt_of_le (by positivity) (hN_lower m)
      exact Real.rpow_nonneg hpos.le _
    · have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) * (1 + η) ^ (m + J) := by positivity
      have hle := Real.rpow_le_rpow_of_nonpos hpos1 (hN_lower m) (by linarith : -γ ≤ 0)
      rw [Real.mul_rpow (by positivity) (by positivity)] at hle
      have hhalf : (1 / 2 : ℝ) ^ (-γ) = (2 : ℝ) ^ γ := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
      have hpow : ((1 + η) ^ (m + J)) ^ (-γ) = q ^ (m + J) := by
        rw [← Real.rpow_natCast (1 + η), ← Real.rpow_mul (by linarith),
          mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
      rw [hhalf, hpow] at hle
      exact hle
  exact hsum1.add hsum2

/-! ### Section 2: Gaussian linear combinations, joint Gaussian laws, and covariance decay -/

/-- Finite real linear combination `W(x) = ∑_{p ∈ F} t_p X_p(x)` of Gaussian coordinates. -/
def gaussLinComb {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {σ : Measure (Torus r)} (gauss : StationaryGaussianAction r X μ σ)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) (x : X) : ℝ :=
  ∑ p ∈ F, t p * gauss.coord p x

/-- Centered complex exponential `b(x) = (1/2) * (e^{i W(x)} - E[e^{i W}])`. -/
noncomputable def gaussCenteredExp {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {σ : Measure (Torus r)} (gauss : StationaryGaussianAction r X μ σ)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) (x : X) : ℂ :=
  (1 / 2 : ℂ) *
    (Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ)) -
      ∫ x', Complex.exp (Complex.I * (gaussLinComb gauss F t x' : ℂ)) ∂μ)

private lemma measurable_gaussLinComb {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {σ : Measure (Torus r)} (gauss : StationaryGaussianAction r X μ σ)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) :
    Measurable (gaussLinComb gauss F t) :=
  Finset.measurable_sum F fun p _ => measurable_const.mul (gauss.coord_meas p)

private lemma measurable_gaussCenteredExp {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {σ : Measure (Torus r)} (gauss : StationaryGaussianAction r X μ σ)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) :
    Measurable (gaussCenteredExp gauss F t) := by
  unfold gaussCenteredExp
  refine measurable_const.mul ((Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_gaussLinComb gauss F t)))).sub measurable_const)

private lemma norm_gaussCenteredExp_le_one {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {σ : Measure (Torus r)} (gauss : StationaryGaussianAction r X μ σ)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) (x : X) :
    ‖gaussCenteredExp gauss F t x‖ ≤ 1 := by
  unfold gaussCenteredExp
  rw [norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have h1 : ‖Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖∫ x', Complex.exp (Complex.I * (gaussLinComb gauss F t x' : ℂ)) ∂μ‖ ≤ 1 := by
    calc
      ‖∫ x', Complex.exp (Complex.I * (gaussLinComb gauss F t x' : ℂ)) ∂μ‖
          ≤ ∫ x', ‖Complex.exp (Complex.I * (gaussLinComb gauss F t x' : ℂ))‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ = ∫ _x', (1 : ℝ) ∂μ := integral_congr_ae (ae_of_all _ fun x' => by
            dsimp only; rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
      _ = 1 := by simp
  have hsub : ‖Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ)) -
      ∫ x', Complex.exp (Complex.I * (gaussLinComb gauss F t x' : ℂ)) ∂μ‖ ≤ 2 := by
    calc
      ‖Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ)) -
          ∫ x', Complex.exp (Complex.I * (gaussLinComb gauss F t x' : ℂ)) ∂μ‖
          ≤ ‖Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ))‖ +
              ‖∫ x', Complex.exp (Complex.I * (gaussLinComb gauss F t x' : ℂ)) ∂μ‖ :=
            norm_sub_le _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  linarith

private lemma gaussLinComb_shift {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {σ : Measure (Torus r)} (gauss : StationaryGaussianAction r X μ σ)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) (u : Fin r → ℤ) (x : X) :
    gaussLinComb gauss F t (gauss.action.act (Multiplicative.ofAdd u) x) =
      ∑ p ∈ F, t p * gauss.coord (p + u) x := by
  unfold gaussLinComb
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [gauss.shift_eq]

/-- Any finite collection of shifts `(W(T^{u v} x))_{v ∈ V}` has a joint Gaussian law. -/
private lemma hasGaussianLaw_gaussLinComb_shifts {r : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {σ : Measure (Torus r)}
    (gauss : StationaryGaussianAction r X μ σ)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    {V : Type*} [Fintype V] (u : V → Fin r → ℤ) :
    HasGaussianLaw (fun x v => gaussLinComb gauss F t
      (gauss.action.act (Multiplicative.ofAdd (u v)) x)) μ := by
  classical
  let I : Finset (Fin r → ℤ) :=
    Finset.univ.biUnion fun v : V => F.image fun p => p + u v
  have hI : HasGaussianLaw (fun x => I.restrict (gauss.coord · x)) μ :=
    gauss.gaussian.hasGaussianLaw I
  have hmem : ∀ (v : V) (p : Fin r → ℤ), p ∈ F → p + u v ∈ I := fun v p hp =>
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  let L : (I → ℝ) →L[ℝ] (V → ℝ) :=
    ContinuousLinearMap.pi fun v =>
      ∑ p ∈ F.attach,
        t p.1 • ContinuousLinearMap.proj (R := ℝ) (⟨p.1 + u v, hmem v p.1 p.2⟩ : I)
  have hclm_sum : ∀ (s : Finset {q // q ∈ F}) (g : {q // q ∈ F} → (I → ℝ) →L[ℝ] ℝ) (z : I → ℝ),
      (∑ a ∈ s, g a) z = ∑ a ∈ s, g a z := by
    intro s g z
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hEq : (fun x v => gaussLinComb gauss F t
      (gauss.action.act (Multiplicative.ofAdd (u v)) x)) =
      L ∘ (fun x => I.restrict (gauss.coord · x)) := by
    funext x v
    rw [gaussLinComb_shift]
    simp only [Function.comp_apply, L, ContinuousLinearMap.pi_apply]
    rw [hclm_sum F.attach (fun p => t p.1 • ContinuousLinearMap.proj (R := ℝ) (⟨p.1 + u v, hmem v p.1 p.2⟩ : I))]
    have hterm : ∀ p : {q // q ∈ F},
        (t p.1 • ContinuousLinearMap.proj (R := ℝ) (⟨p.1 + u v, hmem v p.1 p.2⟩ : I))
          (I.restrict (gauss.coord · x)) =
        t p.1 * gauss.coord (p.1 + u v) x := fun p => rfl
    simp_rw [hterm]
    exact (Finset.sum_attach F (fun p => t p * gauss.coord (p + u v) x)).symm
  rw [hEq]
  exact hI.map L

private lemma integral_gaussLinComb_shift_eq_zero {r : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {σ : Measure (Torus r)}
    (gauss : StationaryGaussianAction r X μ σ)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) (u : Fin r → ℤ) :
    ∫ x, gaussLinComb gauss F t (gauss.action.act (Multiplicative.ofAdd u) x) ∂μ = 0 := by
  simp_rw [gaussLinComb_shift]
  have hint : ∀ p ∈ F, Integrable (fun x => t p * gauss.coord (p + u) x) μ := fun p _ =>
    (gauss.gaussian.hasGaussianLaw_eval (p + u)).integrable.const_mul (t p)
  rw [integral_finsetSum F hint]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [integral_const_mul, gauss.centered, mul_zero]

private lemma integral_exp_I_gaussLinComb_eq {r : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {σ : Measure (Torus r)}
    (gauss : StationaryGaussianAction r X μ σ)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) (u : Fin r → ℤ) :
    ∫ x, Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ)) ∂μ =
      (Real.exp (-(1 / 2 : ℝ) *
        ∫ x, (gaussLinComb gauss F t (gauss.action.act (Multiplicative.ofAdd u) x)) ^ 2 ∂μ) : ℂ) := by
  have hvar_eq :
      ∫ x, (gaussLinComb gauss F t (gauss.action.act (Multiplicative.ofAdd u) x)) ^ 2 ∂μ =
      ∫ x, (gaussLinComb gauss F t x) ^ 2 ∂μ :=
    (gauss.action.mp (Multiplicative.ofAdd u)).integral_comp'
      (g := fun x => (gaussLinComb gauss F t x) ^ 2)
  rw [hvar_eq]
  have hG := hasGaussianLaw_gaussLinComb_shifts gauss F t (fun _ : Fin 1 => (0 : Fin r → ℤ))
  have h0 : ∀ v : Fin 1, ∫ x, gaussLinComb gauss F t
      (gauss.action.act (Multiplicative.ofAdd (0 : Fin r → ℤ)) x) ∂μ = 0 :=
    fun _ => integral_gaussLinComb_shift_eq_zero gauss F t 0
  have hchar := integral_exp_I_sum_gaussian hG h0 (Finset.univ : Finset (Fin 1))
  have hzero_act : ∀ x : X, gauss.action.act (Multiplicative.ofAdd (0 : Fin r → ℤ)) x = x := by
    intro x
    change gauss.action.act 1 x = x
    exact gauss.action.act_one x
  have hce : completeEdges (Finset.univ : Finset (Fin 1)) = ∅ := by
    ext e
    simp only [completeEdges, Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_exists, not_and]
    rintro ⟨a, b⟩ hne _
    exact hne (Subsingleton.elim a b)
  simp only [hzero_act, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
    Fin.prod_univ_one, hce, Finset.prod_empty, mul_one] at hchar
  exact hchar

/-- Covariance decay (display (27), `eq:Wcov`) for shifted Gaussian linear combinations. -/
private lemma abs_cov_gaussLinComb_le {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {σ : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X μ σ) (hdecay : HasLogSpectralDecay σ C₀ α)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) :
    let R_F : ℕ := F.sup vecSupNorm
    let T_F : ℝ := ∑ p ∈ F, |t p|
    ∀ (N : ℕ), 16 ≤ N → (4 * (R_F : ℝ) ≤ Real.sqrt (N : ℝ)) →
    ∀ (u u' : Fin r → ℤ),
      Real.sqrt (N : ℝ) ≤ (vecSupNorm (fun c => u c - u' c) : ℝ) →
      |∫ x, gaussLinComb gauss F t (gauss.action.act (Multiplicative.ofAdd u) x) *
            gaussLinComb gauss F t (gauss.action.act (Multiplicative.ofAdd u') x) ∂μ| ≤
        (T_F ^ 2 * C₀ * (4 : ℝ) ^ α) * (Real.log (N : ℝ)) ^ (-α) := by
  intro R_F T_F N hN16 hRF u u' hsep
  rcases hdecay with ⟨hα, hC₀, hspec⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hexp :
      ∫ x, gaussLinComb gauss F t (gauss.action.act (Multiplicative.ofAdd u) x) *
          gaussLinComb gauss F t (gauss.action.act (Multiplicative.ofAdd u') x) ∂μ =
      ∑ p ∈ F, ∑ p' ∈ F, t p * t p' *
        ∫ x, gauss.coord (p + u) x * gauss.coord (p' + u') x ∂μ := by
    simp_rw [gaussLinComb_shift, Finset.sum_mul_sum]
    have hint_pair : ∀ p ∈ F, ∀ p' ∈ F,
        Integrable (fun x => (t p * gauss.coord (p + u) x) * (t p' * gauss.coord (p' + u') x)) μ := by
      intro p _ p' _
      have h1 := (gauss.gaussian.hasGaussianLaw_eval (p + u)).memLp_two.const_mul (t p)
      have h2 := (gauss.gaussian.hasGaussianLaw_eval (p' + u')).memLp_two.const_mul (t p')
      exact h1.integrable_mul h2
    rw [integral_finsetSum F fun p hp => integrable_finsetSum F fun p' hp' => hint_pair p hp p' hp']
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finsetSum F fun p' hp' => hint_pair p hp p' hp']
    refine Finset.sum_congr rfl fun p' _ => ?_
    have hmul : (fun x => (t p * gauss.coord (p + u) x) * (t p' * gauss.coord (p' + u') x)) =
        fun x => (t p * t p') * (gauss.coord (p + u) x * gauss.coord (p' + u') x) := by
      ext x; ring
    rw [hmul, integral_const_mul]
  rw [hexp]
  -- Bound each Fourier term by `C₀ * 4^α * (log N)^(-α)`
  have hterm : ∀ p ∈ F, ∀ p' ∈ F,
      |∫ x, gauss.coord (p + u) x * gauss.coord (p' + u') x ∂μ| ≤
        C₀ * (4 : ℝ) ^ α * (Real.log (N : ℝ)) ^ (-α) := by
    intro p hp p' hp'
    have hcov_norm :
        |∫ x, gauss.coord (p + u) x * gauss.coord (p' + u') x ∂μ| =
        ‖fourierCoeffTorus σ ((p + u) - (p' + u'))‖ := by
      rw [← gauss.cov_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [hcov_norm]
    refine (hspec ((p + u) - (p' + u'))).trans ?_
    have hp_le : vecSupNorm p ≤ R_F := Finset.le_sup hp
    have hp'_le : vecSupNorm p' ≤ R_F := Finset.le_sup hp'
    have hpp' : vecSupNorm (fun c => p c - p' c) ≤ 2 * R_F := by
      have := vecSupNorm_sub_le p p'
      omega
    have htri : vecSupNorm (fun c => u c - u' c) ≤
        vecSupNorm ((p + u) - (p' + u')) + vecSupNorm (fun c => p c - p' c) := by
      have heq : (fun c => u c - u' c) =
          fun c => (((p + u) - (p' + u')) c) - (p c - p' c) := by
        ext c; simp [Pi.sub_apply, Pi.add_apply]; ring
      conv_lhs => rw [heq]
      exact vecSupNorm_sub_le _ _
    have hdist_ge : (1 / 2 : ℝ) * Real.sqrt (N : ℝ) ≤
        (vecSupNorm ((p + u) - (p' + u')) : ℝ) := by
      have h1 : (vecSupNorm (fun c => u c - u' c) : ℝ) ≤
          (vecSupNorm ((p + u) - (p' + u')) : ℝ) + 2 * (R_F : ℝ) := by
        have hnat : vecSupNorm (fun c => u c - u' c) ≤
            vecSupNorm ((p + u) - (p' + u')) + 2 * R_F := le_trans htri (by omega)
        exact_mod_cast hnat
      linarith
    -- For `N ≥ 16`, `N^(1/4) ≥ 2`, so `2 + (1/2) * √N ≥ N^(1/4)`
    have hN14_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 / 4 : ℝ)) := by
      have h2pow : (2 : ℝ) = ((16 : ℝ) ^ ((1 / 4 : ℝ))) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
          ← Real.rpow_mul zero_le_two]
        norm_num
      rw [h2pow]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN16) (by positivity)
    have hN14_le : (N : ℝ) ^ ((1 / 4 : ℝ)) ≤ 2 + (vecSupNorm ((p + u) - (p' + u')) : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 / 4 : ℝ)) * (N : ℝ) ^ ((1 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
        norm_num
      have hmul : (N : ℝ) ^ ((1 / 4 : ℝ)) ≤ (1 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
        rw [hsq]
        have hnn : 0 ≤ (N : ℝ) ^ ((1 / 4 : ℝ)) := Real.rpow_nonneg hNpos.le _
        nlinarith
      linarith
    have hlog_ge : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤
        Real.log (2 + (vecSupNorm ((p + u) - (p' + u')) : ℝ)) := by
      have hlog1 := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hN14_le
      rw [Real.log_rpow hNpos] at hlog1
      linarith
    have hrpow_le : (Real.log (2 + (vecSupNorm ((p + u) - (p' + u')) : ℝ))) ^ (-α) ≤
        (4 : ℝ) ^ α * (Real.log (N : ℝ)) ^ (-α) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * Real.log (N : ℝ))
        hlog_ge (by linarith : -α ≤ 0)
      rw [Real.mul_rpow (by positivity) hlogN_pos.le] at h1
      have h4 : (1 / 4 : ℝ) ^ (-α) = (4 : ℝ) ^ α := by
        rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
      rw [h4] at h1
      exact h1
    calc
      C₀ * (Real.log (2 + (vecSupNorm ((p + u) - (p' + u')) : ℝ))) ^ (-α)
          ≤ C₀ * ((4 : ℝ) ^ α * (Real.log (N : ℝ)) ^ (-α)) :=
            mul_le_mul_of_nonneg_left hrpow_le hC₀
      _ = C₀ * (4 : ℝ) ^ α * (Real.log (N : ℝ)) ^ (-α) := by ring
  calc
    |∑ p ∈ F, ∑ p' ∈ F, t p * t p' *
        ∫ x, gauss.coord (p + u) x * gauss.coord (p' + u') x ∂μ|
        ≤ ∑ p ∈ F, |∑ p' ∈ F, t p * t p' *
            ∫ x, gauss.coord (p + u) x * gauss.coord (p' + u') x ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ F, ∑ p' ∈ F,
          |t p * t p' * ∫ x, gauss.coord (p + u) x * gauss.coord (p' + u') x ∂μ| :=
          Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ F, ∑ p' ∈ F,
          |t p| * |t p'| * (C₀ * (4 : ℝ) ^ α * (Real.log (N : ℝ)) ^ (-α)) := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun p' hp' => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hterm p hp p' hp') (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (T_F ^ 2 * C₀ * (4 : ℝ) ^ α) * (Real.log (N : ℝ)) ^ (-α) := by
          have hsum : ∑ p ∈ F, ∑ p' ∈ F, |t p| * |t p'| * (C₀ * (4 : ℝ) ^ α * (Real.log (N : ℝ)) ^ (-α)) =
              (∑ p ∈ F, |t p|) * (∑ p' ∈ F, |t p'|) * (C₀ * (4 : ℝ) ^ α * (Real.log (N : ℝ)) ^ (-α)) := by
            simp_rw [← Finset.sum_mul]
            rw [← Finset.sum_mul_sum]
          rw [hsum]; dsimp only [T_F]; ring

/-! ### Section 3: Extension pushforward, product factorization (26), and edge-cover cube average bound -/

private lemma abelianMPS_act_symm {G : Type*} [CommGroup G] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (act : AbelianMPS G X μ) (g : G) (x : X) :
    (act.act g).symm x = act.act g⁻¹ x := by
  have h : act.act g (act.act g⁻¹ x) = x := by
    rw [← act.act_mul, mul_inv_cancel, act.act_one]
  exact ((act.act g).symm_apply_eq).mpr h.symm

private lemma abelianMPS_zpowMap {G : Type*} [CommGroup G] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (act : AbelianMPS G X μ) (g : G) (n : ℤ) (x : X) :
    zpowMap (act.act g) n x = act.act (g ^ n) x := by
  have hnat : ∀ (g' : G) (k : ℕ) (y : X), ((act.act g').toEquiv ^ k) y = act.act (g' ^ k) y := by
    intro g' k
    induction k with
    | zero => intro y; simp [act.act_one]
    | succ k ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', act.act_mul, ih]
      rfl
  unfold zpowMap
  cases n with
  | ofNat k =>
    change ((act.act g).toEquiv ^ (k : ℤ)) x = act.act (g ^ (k : ℤ)) x
    rw [zpow_natCast, zpow_natCast]
    exact hnat g k x
  | negSucc k =>
    have hinv : ((act.act g).toEquiv ^ (Int.negSucc k)) x =
        ((act.act g⁻¹).toEquiv ^ (k + 1)) x := by
      have h1 : (act.act g).toEquiv⁻¹ = (act.act g⁻¹).toEquiv := by
        ext y; exact abelianMPS_act_symm act g y
      rw [zpow_negSucc, ← inv_pow, h1]
    rw [hinv, hnat g⁻¹ (k + 1) x, zpow_negSucc, inv_pow]

/-- Directions `wDir 0 = v l`, `wDir (m + 1) = v l - v (l.succAbove m)`. -/
def slotVecDirections {k r : ℕ} (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1)) :
    Fin (k + 1) → Fin r → ℤ :=
  Fin.cons (v l) (fun m : Fin k => v l - v (l.succAbove m))

private lemma slotVecDirections_ne_zero {k r : ℕ} {v : Fin (k + 1) → Fin r → ℤ} {l : Fin (k + 1)}
    (hvl0 : v l ≠ 0) (hvldist : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m) (j : Fin (k + 1)) :
    slotVecDirections v l j ≠ 0 := by
  refine Fin.cases ?_ ?_ j
  · simpa [slotVecDirections] using hvl0
  · intro m
    simp only [slotVecDirections, Fin.cons_succ]
    exact sub_ne_zero.mpr (hvldist (l.succAbove m) (Fin.succAbove_ne l m))

private lemma lift_symm_eq {r : ℕ} {Z X Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Z} {μ : Measure X}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {π : Y → Z × X} {T : Y ≃ᵐ Y} {w : Fin r → ℤ}
    (hlift : ∀ y, π (T y) = (actZ.act (Multiplicative.ofAdd w) (π y).1,
      actX.act (Multiplicative.ofAdd w) (π y).2)) (y : Y) :
    π (T.symm y) = (actZ.act (Multiplicative.ofAdd (-w)) (π y).1,
      actX.act (Multiplicative.ofAdd (-w)) (π y).2) := by
  have h := hlift (T.symm y)
  rw [MeasurableEquiv.apply_symm_apply] at h
  refine Prod.ext ?_ ?_
  · have h1 := congrArg Prod.fst h
    dsimp only at h1
    rw [h1, ← actZ.act_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, actZ.act_one]
  · have h2 := congrArg Prod.snd h
    dsimp only at h2
    rw [h2, ← actX.act_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, actX.act_one]

private lemma lift_zpowMap_eq {r : ℕ} {Z X Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Z} {μ : Measure X}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {π : Y → Z × X} {T : Y ≃ᵐ Y} {w : Fin r → ℤ}
    (hlift : ∀ y, π (T y) = (actZ.act (Multiplicative.ofAdd w) (π y).1,
      actX.act (Multiplicative.ofAdd w) (π y).2)) (n : ℤ) (y : Y) :
    π (zpowMap T n y) = (actZ.act (Multiplicative.ofAdd (n • w)) (π y).1,
      actX.act (Multiplicative.ofAdd (n • w)) (π y).2) := by
  have hnat : ∀ k : ℕ, ∀ y, π ((T.toEquiv ^ k) y) =
      (actZ.act (Multiplicative.ofAdd ((k : ℤ) • w)) (π y).1,
       actX.act (Multiplicative.ofAdd ((k : ℤ) • w)) (π y).2) := by
    intro k
    induction k with
    | zero =>
      intro y; simp [actZ.act_one, actX.act_one]
    | succ k ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply]
      change π (T ((T.toEquiv ^ k) y)) = _
      rw [hlift, ih]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [← actZ.act_mul, ← ofAdd_add]
        congr 2; ext c; simp; ring
      · dsimp only
        rw [← actX.act_mul, ← ofAdd_add]
        congr 2; ext c; simp; ring
  have hsymm : ∀ y, π (T.symm y) = (actZ.act (Multiplicative.ofAdd (-w)) (π y).1,
      actX.act (Multiplicative.ofAdd (-w)) (π y).2) :=
    lift_symm_eq actZ actX hlift
  have hnat_inv : ∀ k : ℕ, ∀ y, π ((T.symm.toEquiv ^ k) y) =
      (actZ.act (Multiplicative.ofAdd ((k : ℤ) • (-w))) (π y).1,
       actX.act (Multiplicative.ofAdd ((k : ℤ) • (-w))) (π y).2) := by
    intro k
    induction k with
    | zero =>
      intro y; simp [actZ.act_one, actX.act_one]
    | succ k ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply]
      change π (T.symm ((T.symm.toEquiv ^ k) y)) = _
      rw [hsymm, ih]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [← actZ.act_mul, ← ofAdd_add]
        congr 2; ext c; simp; ring
      · dsimp only
        rw [← actX.act_mul, ← ofAdd_add]
        congr 2; ext c; simp; ring
  cases n with
  | ofNat k => exact hnat k y
  | negSucc k =>
    change π ((T.toEquiv ^ (k + 1))⁻¹ y) = _
    rw [← inv_pow]
    have hinv : T.toEquiv⁻¹ = T.symm.toEquiv := rfl
    rw [hinv, hnat_inv (k + 1) y]
    refine Prod.ext ?_ ?_
    · dsimp only; congr 1; congr 1; ext c; simp [Int.negSucc_eq]; ring
    · dsimp only; congr 1; congr 1; ext c; simp [Int.negSucc_eq]; ring

private lemma lift_slotDirections_eq {k r : ℕ} {Z X Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Z} {μ : Measure X} {μY : Measure Y}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {sys : CommutingMPS Y μY (k + 1)} {v : Fin (k + 1) → Fin r → ℤ}
    {π : Y → Z × X}
    (hlift : ∀ m y, π (sys.T m y) = (actZ.act (Multiplicative.ofAdd (v m)) (π y).1,
      actX.act (Multiplicative.ofAdd (v m)) (π y).2))
    (l j : Fin (k + 1)) (y : Y) :
    π (slotDirections sys.T l j y) =
      (actZ.act (Multiplicative.ofAdd (slotVecDirections v l j)) (π y).1,
       actX.act (Multiplicative.ofAdd (slotVecDirections v l j)) (π y).2) := by
  refine Fin.cases ?_ ?_ j
  · simpa [slotDirections, slotVecDirections] using hlift l y
  · intro m
    simp only [slotDirections, slotVecDirections, Fin.cons_succ, MeasurableEquiv.trans_apply]
    rw [hlift l, lift_symm_eq actZ actX (hlift (l.succAbove m))]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [← actZ.act_mul, ← ofAdd_add, sub_eq_add_neg]
    · dsimp only
      rw [← actX.act_mul, ← ofAdd_add, sub_eq_add_neg]

private lemma lift_composeShifts_eq {m r : ℕ} {Z X Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Z} {μ : Measure X}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {π : Y → Z × X} {S : Fin m → Y ≃ᵐ Y} {w : Fin m → Fin r → ℤ}
    (hlift : ∀ j y, π (S j y) = (actZ.act (Multiplicative.ofAdd (w j)) (π y).1,
      actX.act (Multiplicative.ofAdd (w j)) (π y).2))
    (n : Fin m → ℤ) (y : Y) :
    π (composeShifts S n y) =
      (actZ.act (Multiplicative.ofAdd (∑ j : Fin m, n j • w j)) (π y).1,
       actX.act (Multiplicative.ofAdd (∑ j : Fin m, n j • w j)) (π y).2) := by
  induction m with
  | zero =>
    simp [composeShifts, actZ.act_one, actX.act_one]
  | succ m ih =>
    have hS : S = Fin.cons (S 0) (fun j : Fin m => S j.succ) := by
      funext j; refine Fin.cases ?_ ?_ j <;> simp
    have hn : n = Fin.cons (n 0) (fun j : Fin m => n j.succ) := by
      funext j; refine Fin.cases ?_ ?_ j <;> simp
    rw [hS, hn, composeShifts_cons]
    simp only [Equiv.Perm.mul_apply]
    change π (zpowMap (S 0) (n 0) (composeShifts (fun j : Fin m => S j.succ)
      (fun j => n j.succ) y)) = _
    rw [lift_zpowMap_eq actZ actX (hlift 0),
      ih (fun j => hlift j.succ) (fun j => n j.succ)]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [← actZ.act_mul, ← ofAdd_add]
      congr 1; congr 1
      rw [Fin.sum_univ_succ]; rfl
    · dsimp only
      rw [← actX.act_mul, ← ofAdd_add]
      congr 1; congr 1
      rw [Fin.sum_univ_succ]; rfl

private lemma sum_ite_smul_eq_cubeVertexVec {m r : ℕ}
    (w : Fin m → Fin r → ℤ) (n : Fin m → ℤ) (ε : Fin m → Bool) :
    (∑ j : Fin m, (if ε j then n j else 0) • w j) = cubeVertexVec w n ε := by
  ext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cubeVertexVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases ε j <;> simp

/-- Product factorization (display (26), `eq:prodfact`) lifted to any extension `π : Y → Z × X`. -/
private lemma product_factorization_bound {m r : ℕ} {Z X Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {π : Y → Z × X} (hπ : MeasurePreserving π μY (ν.prod μ))
    {S : Fin m → Y ≃ᵐ Y} {w : Fin m → Fin r → ℤ}
    (hlift : ∀ j y, π (S j y) = (actZ.act (Multiplicative.ofAdd (w j)) (π y).1,
      actX.act (Multiplicative.ofAdd (w j)) (π y).2))
    {a : Z → ℂ} (ha_meas : Measurable a) (ha_bdd : ∀ z, ‖a z‖ ≤ 1)
    {b : X → ℂ} (hb_meas : Measurable b) (_hb_bdd : ∀ x, ‖b x‖ ≤ 1)
    (n : Fin m → ℤ) :
    ‖∫ y, iterMapMulDiff S n (fun y => a (π y).1 * b (π y).2) y ∂μY‖ ≤
      ‖∫ x, (∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
        (b (actX.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x))) ∂μ‖ := by
  let Afun : Z → ℂ := fun z =>
    ∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
      (a (actZ.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) z))
  let Bfun : X → ℂ := fun x =>
    ∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
      (b (actX.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x))
  have hpt : ∀ y : Y,
      iterMapMulDiff S n (fun y => a (π y).1 * b (π y).2) y = Afun (π y).1 * Bfun (π y).2 := by
    intro y
    unfold iterMapMulDiff Afun Bfun
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ε _ => ?_
    dsimp only
    rw [lift_composeShifts_eq actZ actX hlift, sum_ite_smul_eq_cubeVertexVec]
    exact parityConj_mul (cubeWeight ε) _ _
  have hA_meas : Measurable Afun :=
    Finset.measurable_prod _ fun ε _ =>
      (measurable_parityConj _).comp (ha_meas.comp (actZ.act _).measurable)
  have hB_meas : Measurable Bfun :=
    Finset.measurable_prod _ fun ε _ =>
      (measurable_parityConj _).comp (hb_meas.comp (actX.act _).measurable)
  have hprod_eq :
      ∫ y, iterMapMulDiff S n (fun y => a (π y).1 * b (π y).2) y ∂μY =
        (∫ z, Afun z ∂ν) * (∫ x, Bfun x ∂μ) := by
    simp_rw [hpt]
    have hmap := integral_map (μ := μY) (φ := π) (f := fun p : Z × X => Afun p.1 * Bfun p.2)
      hπ.measurable.aemeasurable
      ((hA_meas.comp measurable_fst).mul (hB_meas.comp measurable_snd)).aestronglyMeasurable
    rw [hπ.map_eq] at hmap
    rw [← hmap, integral_prod_mul]
  rw [hprod_eq, norm_mul]
  have hA_le : ‖∫ z, Afun z ∂ν‖ ≤ 1 := by
    calc
      ‖∫ z, Afun z ∂ν‖ ≤ ∫ z, ‖Afun z‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _z, (1 : ℝ) ∂ν := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_const 1) (ae_of_all _ fun z => ?_)
            dsimp only [Afun]
            rw [norm_prod]
            exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ε _ => by
              rw [parityConj_norm]; exact ha_bdd _
      _ = 1 := by simp
  exact mul_le_of_le_one_left (norm_nonneg _) hA_le

/-- Core quantitative bound combining Lemma 11 (collision count) and Lemma 10 (edge-cover bound):
for any `m ≥ 1`, nonzero vectors `w : Fin m → Fin r → ℤ`, and centered Gaussian exponential `b`,
for all sufficiently large `N` we have
`N^{-m} ∑_{n ∈ (-N, N)^m} ‖E[∏_ε C^{|ε|} b(T^{u(ε; n)} x)]‖ ≤ C * ((log N)^{-α 2^{m-1}} + N^{-1/2})`. -/
private lemma gaussian_cube_avg_decay {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {σ : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X μ σ) (hdecay : HasLogSpectralDecay σ C₀ α)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (w : Fin m → Fin r → ℤ) (hw : ∀ j : Fin m, w j ≠ 0) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ((1 : ℝ) / (N : ℝ) ^ m) *
        ∑ n : Fin m → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ x, (∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
            (gaussCenteredExp gauss F t
              (gauss.action.act (Multiplicative.ofAdd
                (cubeVertexVec w (fun j => (n j).1) ε)) x))) ∂μ‖ ≤
        C * ((Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) + (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
  classical
  rcases hdecay with ⟨hα, hC₀, hspec⟩
  set R_F : ℕ := F.sup vecSupNorm
  set T_F : ℝ := ∑ p ∈ F, |t p|
  set C₁ : ℝ := T_F ^ 2 * C₀ * (4 : ℝ) ^ α
  have hC₁_nn : 0 ≤ C₁ := by positivity
  -- Choose `N₀ ≥ 16` so that `4 R_F ≤ √N` and `C₁ (log N)^(-α) ≤ 1/2` for all `N ≥ N₀`
  have hlim_cov : Tendsto (fun N : ℕ => C₁ * (Real.log (N : ℝ)) ^ (-α)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-α)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hα).comp h1
    simpa using h2.const_mul C₁
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_cov (1 / 2) (by norm_num))
  let N₀ : ℕ := max (max N₁ 16) ((4 * R_F) ^ 2 + 1)
  have hN₀_ge2 : 2 ≤ N₀ := le_trans (by norm_num : 2 ≤ 16) (le_trans (le_max_right _ _) (le_max_left _ _))
  let C_good : ℝ := (2 : ℝ) ^ m * (2 : ℝ) ^ (Nat.choose (2 ^ m) 2) *
    (Real.exp 1 - 1) ^ (2 ^ (m - 1)) * C₁ ^ (2 ^ (m - 1))
  let C_bad : ℝ := (6 : ℝ) ^ (m + 1)
  let C : ℝ := max C_good C_bad
  have he1_nn : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  have hC_good_nn : 0 ≤ C_good := by positivity
  have hC_bad_nn : 0 ≤ C_bad := by positivity
  refine ⟨C, N₀, le_trans hC_bad_nn (le_max_right _ _), hN₀_ge2, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hRF : 4 * (R_F : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hsq : (4 * (R_F : ℝ)) ^ 2 ≤ (N : ℝ) := by
      have hnat : (4 * R_F) ^ 2 ≤ N := le_trans (by omega : (4 * R_F) ^ 2 ≤ (4 * R_F) ^ 2 + 1)
        (le_trans (le_max_right _ _) hN)
      exact_mod_cast hnat
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (R_F : ℝ))]
    exact Real.sqrt_le_sqrt hsq
  have hδ_le : C₁ * (Real.log (N : ℝ)) ^ (-α) ≤ 1 / 2 := by
    have h := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  -- Reindex sum over `Fin m → Ioo (-N) N` to `box = piFinset (fun _ => Ioo (-N) N)`
  let box : Finset (Fin m → ℤ) :=
    Fintype.piFinset (fun _ : Fin m => Finset.Ioo (-(N : ℤ)) (N : ℤ))
  let term : (Fin m → ℤ) → ℝ := fun n =>
    ‖∫ x, (∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
      (gaussCenteredExp gauss F t
        (gauss.action.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x))) ∂μ‖
  have hreindex :
      (∑ n : Fin m → Finset.Ioo (-(N : ℤ)) (N : ℤ), term (fun j => (n j).1)) =
      ∑ n ∈ box, term n := by
    refine Finset.sum_bij (fun (n : Fin m → Finset.Ioo (-(N : ℤ)) (N : ℤ)) _ => fun j => (n j).1)
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n _
      exact Fintype.mem_piFinset.mpr fun j => (n j).2
    · intro n₁ _ n₂ _ heq
      funext j
      exact Subtype.ext (congrFun heq j)
    · intro n hn
      have hn' := Fintype.mem_piFinset.mp hn
      exact ⟨fun j => ⟨n j, hn' j⟩, Finset.mem_univ _, rfl⟩
  rw [show (∑ n : Fin m → Finset.Ioo (-(N : ℤ)) (N : ℤ),
      ‖∫ x, (∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
        (gaussCenteredExp gauss F t
          (gauss.action.act (Multiplicative.ofAdd
            (cubeVertexVec w (fun j => (n j).1) ε)) x))) ∂μ‖) =
      ∑ n ∈ box, term n from hreindex]
  -- Split `box` into `badCollisionSet w N` and `box \ badCollisionSet w N`
  have hbad_sub : badCollisionSet w N ⊆ box := Finset.filter_subset _ _
  rw [← Finset.sum_sdiff hbad_sub]
  -- Bound bad terms: each `term n ≤ 1`
  have hterm_le_one : ∀ n : Fin m → ℤ, term n ≤ 1 := by
    intro n
    calc
      term n ≤ ∫ x, ‖∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
          (gaussCenteredExp gauss F t
            (gauss.action.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x))‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (1 : ℝ) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (integrable_const 1) (ae_of_all _ fun x => ?_)
        dsimp only
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ε _ => by
          rw [parityConj_norm]; exact norm_gaussCenteredExp_le_one gauss F t _
      _ = 1 := by simp
  have hbad_sum : ((1 : ℝ) / (N : ℝ) ^ m) * ∑ n ∈ badCollisionSet w N, term n ≤
      C_bad * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : ∑ n ∈ badCollisionSet w N, term n ≤ ((badCollisionSet w N).card : ℝ) := by
      calc
        ∑ n ∈ badCollisionSet w N, term n ≤ ∑ _n ∈ badCollisionSet w N, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => hterm_le_one n
        _ = ((badCollisionSet w N).card : ℝ) := by simp
    have h2 := lemma11_collision_count hm hr w hw N hN2
    calc
      ((1 : ℝ) / (N : ℝ) ^ m) * ∑ n ∈ badCollisionSet w N, term n
          ≤ ((1 : ℝ) / (N : ℝ) ^ m) * ((6 : ℝ) ^ (m + 1) * (N : ℝ) ^ ((m : ℝ) - 1 / 2)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = C_bad * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            dsimp only [C_bad]
            rw [← Real.rpow_natCast (N : ℝ) m, one_div, mul_left_comm,
              ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
            congr 2; ring
  -- Bound good terms via Lemma 10
  have hgood_term : ∀ n ∈ box \ badCollisionSet w N,
      term n ≤ (2 : ℝ) ^ (Nat.choose (2 ^ m) 2) * (Real.exp 1 - 1) ^ (2 ^ (m - 1)) *
        C₁ ^ (2 ^ (m - 1)) * (Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    rcases hn with ⟨hn_box, hn_not_bad⟩
    have hsep_all : ∀ ε ε' : Fin m → Bool, ε ≠ ε' →
        Real.sqrt (N : ℝ) ≤
          (vecSupNorm (fun c => cubeVertexVec w n ε c - cubeVertexVec w n ε' c) : ℝ) := by
      intro ε ε' hne
      by_contra hlt
      push Not at hlt
      exact hn_not_bad (Finset.mem_filter.mpr ⟨hn_box, ε, ε', hne, hlt⟩)
    let Y : (Fin m → Bool) → X → ℝ := fun ε x =>
      gaussLinComb gauss F t (gauss.action.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x)
    have hG := hasGaussianLaw_gaussLinComb_shifts gauss F t (cubeVertexVec w n)
    have h0 : ∀ ε, ∫ x, Y ε x ∂μ = 0 := fun ε =>
      integral_gaussLinComb_shift_eq_zero gauss F t (cubeVertexVec w n ε)
    have hcard_V : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
    have hcard_ge2 : 2 ≤ Fintype.card (Fin m → Bool) := by
      rw [hcard_V]
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      simpa using this
    have hcard_even : Even (Fintype.card (Fin m → Bool)) := by
      rw [hcard_V]
      refine ⟨2 ^ (m - 1), ?_⟩
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hm]
    have hcard_div2 : Fintype.card (Fin m → Bool) / 2 = 2 ^ (m - 1) := by
      rw [hcard_V]
      have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      rw [this]; omega
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    set δ : ℝ := C₁ * (Real.log (N : ℝ)) ^ (-α)
    have hδ0 : 0 ≤ δ := mul_nonneg hC₁_nn (Real.rpow_nonneg hlogN_pos.le _)
    have hcov : ∀ ε ε' : Fin m → Bool, ε ≠ ε' → |∫ x, Y ε x * Y ε' x ∂μ| ≤ δ := by
      intro ε ε' hne
      exact abs_cov_gaussLinComb_le gauss ⟨hα, hC₀, hspec⟩ F t N hN16 hRF
        (cubeVertexVec w n ε) (cubeVertexVec w n ε') (hsep_all ε ε' hne)
    have h10 := lemma10_edgecover_bound_parityConj hG h0 cubeWeight hcard_ge2 hcard_even
      hδ0 hδ_le hcov
    dsimp only at h10
    have h2div2 : 2 ^ m / 2 = 2 ^ (m - 1) := by
      have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      rw [this]; omega
    rw [hcard_V, h2div2] at h10
    -- Connect `term n` to `(1/2)^(2^m) * LHS of h10`
    have hfactor_half :
        term n = (1 / 2 : ℝ) ^ (2 ^ m) *
          ‖∫ x, (∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
            (Complex.exp (Complex.I * (Y ε x : ℂ)) -
              (Real.exp (-(1 / 2 : ℝ) * ∫ x', (Y ε x') ^ 2 ∂μ) : ℂ))) ∂μ‖ := by
      have hpoint : ∀ x : X,
          (∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
            (gaussCenteredExp gauss F t
              (gauss.action.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x))) =
          ((1 / 2 : ℂ) ^ (2 ^ m)) *
            (∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
              (Complex.exp (Complex.I * (Y ε x : ℂ)) -
                (Real.exp (-(1 / 2 : ℝ) * ∫ x', (Y ε x') ^ 2 ∂μ) : ℂ))) := by
        intro x
        have h1 : ∀ ε : Fin m → Bool,
            parityConj (cubeWeight ε)
              (gaussCenteredExp gauss F t
                (gauss.action.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x)) =
            (1 / 2 : ℂ) * parityConj (cubeWeight ε)
              (Complex.exp (Complex.I * (Y ε x : ℂ)) -
                (Real.exp (-(1 / 2 : ℝ) * ∫ x', (Y ε x') ^ 2 ∂μ) : ℂ)) := by
          intro ε
          unfold gaussCenteredExp
          rw [integral_exp_I_gaussLinComb_eq gauss F t (cubeVertexVec w n ε)]
          simpa only [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl] using
            parityConj_smul_real (cubeWeight ε) (1 / 2 : ℝ) _
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_V]
      dsimp only [term]
      simp_rw [hpoint]
      rw [integral_const_mul, norm_mul, norm_pow]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]
    rw [hfactor_half]
    have hhalf_le1 : (1 / 2 : ℝ) ^ (2 ^ m) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hδ_pow : δ ^ (2 ^ (m - 1)) =
        C₁ ^ (2 ^ (m - 1)) * (Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) := by
      dsimp only [δ]
      rw [mul_pow, ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (-α)),
        ← Real.rpow_mul hlogN_pos.le, Nat.cast_pow, Nat.cast_ofNat]
    calc
      (1 / 2 : ℝ) ^ (2 ^ m) *
          ‖∫ x, (∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
            (Complex.exp (Complex.I * (Y ε x : ℂ)) -
              (Real.exp (-(1 / 2 : ℝ) * ∫ x', (Y ε x') ^ 2 ∂μ) : ℂ))) ∂μ‖
          ≤ 1 * ((2 : ℝ) ^ (Nat.choose (2 ^ m) 2) * (Real.exp 1 - 1) ^ (2 ^ (m - 1)) *
              δ ^ (2 ^ (m - 1))) :=
            mul_le_mul hhalf_le1 h10 (norm_nonneg _) zero_le_one
      _ = (2 : ℝ) ^ (Nat.choose (2 ^ m) 2) * (Real.exp 1 - 1) ^ (2 ^ (m - 1)) *
            C₁ ^ (2 ^ (m - 1)) * (Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) := by
            rw [one_mul, hδ_pow]; ring
  have hgood_sum : ((1 : ℝ) / (N : ℝ) ^ m) * ∑ n ∈ box \ badCollisionSet w N, term n ≤
      C_good * (Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) := by
    have hcard_box : ((box \ badCollisionSet w N).card : ℝ) ≤ (2 * (N : ℝ)) ^ m := by
      have hnat : (box \ badCollisionSet w N).card ≤ (2 * N) ^ m := by
        calc
          (box \ badCollisionSet w N).card ≤ box.card :=
            Finset.card_le_card Finset.sdiff_subset
          _ = (Finset.Ioo (-(N : ℤ)) (N : ℤ)).card ^ m := by
            simp [box, Fintype.card_piFinset]
          _ ≤ (2 * N) ^ m := Nat.pow_le_pow_left (card_Ioo_neg_nat_le N) m
      exact_mod_cast hnat
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    calc
      ((1 : ℝ) / (N : ℝ) ^ m) * ∑ n ∈ box \ badCollisionSet w N, term n
          ≤ ((1 : ℝ) / (N : ℝ) ^ m) *
              (((box \ badCollisionSet w N).card : ℝ) *
                ((2 : ℝ) ^ (Nat.choose (2 ^ m) 2) * (Real.exp 1 - 1) ^ (2 ^ (m - 1)) *
                  C₁ ^ (2 ^ (m - 1)) * (Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)))) := by
            gcongr
            calc
              ∑ n ∈ box \ badCollisionSet w N, term n
                  ≤ ∑ _n ∈ box \ badCollisionSet w N,
                      ((2 : ℝ) ^ (Nat.choose (2 ^ m) 2) * (Real.exp 1 - 1) ^ (2 ^ (m - 1)) *
                        C₁ ^ (2 ^ (m - 1)) * (Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1))) :=
                    Finset.sum_le_sum hgood_term
              _ = _ := by simp
      _ ≤ ((1 : ℝ) / (N : ℝ) ^ m) *
              ((2 * (N : ℝ)) ^ m *
                ((2 : ℝ) ^ (Nat.choose (2 ^ m) 2) * (Real.exp 1 - 1) ^ (2 ^ (m - 1)) *
                  C₁ ^ (2 ^ (m - 1)) * (Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)))) := by
            gcongr
      _ = C_good * (Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) := by
            dsimp only [C_good]
            rw [mul_pow]
            field_simp
  rw [mul_add]
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  calc
    ((1 : ℝ) / (N : ℝ) ^ m) * ∑ n ∈ box \ badCollisionSet w N, term n +
        ((1 : ℝ) / (N : ℝ) ^ m) * ∑ n ∈ badCollisionSet w N, term n
        ≤ C_good * (Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) +
            C_bad * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
          add_le_add hgood_sum hbad_sum
    _ ≤ C * (Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) +
          C * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ = C * ((Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) + (N : ℝ) ^ (-(1 / 2 : ℝ))) := by ring

/-! ### Section 4: Steps 1 & 2 for product functions `a ⊗ b` (untwisted and twisted) -/

/-- Shared lacunary summability conclusion from a box-seminorm bound of the form
`(I N)^(2^k) ≤ K * (N^{-m} ∑_n ‖∫ iterMapMulDiff ... (a ⊗ b)‖)`. -/
private lemma summable_of_box_bound {k m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {σ : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X μ σ) (hdecay : HasLogSpectralDecay σ C₀ α)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (w : Fin m → Fin r → ℤ) (hw : ∀ j : Fin m, w j ≠ 0)
    (hbeta : 1 < α * (2 : ℝ) ^ (m - 1) / (2 : ℝ) ^ k)
    {K : ℝ} (hK : 0 ≤ K) {I : ℕ → ℝ} (hI_nn : ∀ N, 0 ≤ I N)
    (hI_bd : ∀ N : ℕ, 1 ≤ N →
      (I N) ^ (2 ^ k) ≤ K * (((1 : ℝ) / (N : ℝ) ^ m) *
        ∑ n : Fin m → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ x, (∏ ε : Fin m → Bool, parityConj (cubeWeight ε)
            (gaussCenteredExp gauss F t
              (gauss.action.act (Multiplicative.ofAdd
                (cubeVertexVec w (fun j => (n j).1) ε)) x))) ∂μ‖))
    {η : ℚ} (hη : 0 < (η : ℝ)) :
    Summable (fun j : ℕ => I (Nat.floor ((1 + (η : ℝ)) ^ j))) := by
  obtain ⟨C, N₀, hC_nn, hN₀_ge2, hcube⟩ :=
    gaussian_cube_avg_decay hm hr gauss hdecay F t w hw
  set p : ℝ := (1 : ℝ) / (2 ^ k : ℝ)
  have hp_pos : 0 < p := by positivity
  set β : ℝ := α * (2 : ℝ) ^ (m - 1) / (2 : ℝ) ^ k
  set γ : ℝ := (1 / 2 : ℝ) / (2 : ℝ) ^ k
  have hγ_pos : 0 < γ := by positivity
  have hsum_base := summable_lacunary_log_pow_add hη hbeta hγ_pos
  -- Find `J` so that `N_j ≥ N₀` for all `j ≥ J`
  obtain ⟨J, hJ⟩ := (tendsto_atTop_atTop.mp (lacunarySeq_tendsto_atTop hη)) N₀
  rw [← summable_nat_add_iff J]
  set M : ℝ := (K * C) ^ p * (2 : ℝ) ^ p
  have hdom : Summable (fun j : ℕ => M *
      ((Real.log (Nat.floor ((1 + (η : ℝ)) ^ (j + J)) : ℝ)) ^ (-β) +
        (Nat.floor ((1 + (η : ℝ)) ^ (j + J)) : ℝ) ^ (-γ))) :=
    ((summable_nat_add_iff J).mpr hsum_base).mul_left M
  refine Summable.of_nonneg_of_le (fun j => hI_nn _) (fun j => ?_) hdom
  set N : ℕ := Nat.floor ((1 + (η : ℝ)) ^ (j + J))
  have hN_ge : N₀ ≤ N := hJ (j + J) (by omega)
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1 : (I N) ^ (2 ^ k) ≤ (K * C) *
      ((Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) + (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
    calc
      (I N) ^ (2 ^ k) ≤ K * (C * ((Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) +
            (N : ℝ) ^ (-(1 / 2 : ℝ)))) :=
          (hI_bd N hN1).trans (mul_le_mul_of_nonneg_left (hcube N hN_ge) hK)
      _ = (K * C) * ((Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) +
            (N : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
  have h2 : I N = ((I N) ^ (2 ^ k)) ^ p := by
    rw [← Real.rpow_natCast (I N), ← Real.rpow_mul (hI_nn N)]
    have : ((2 ^ k : ℕ) : ℝ) * p = 1 := by
      dsimp only [p]; push_cast; field_simp
    rw [this, Real.rpow_one]
  rw [h2]
  have ha_nn : 0 ≤ (Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) :=
    Real.rpow_nonneg hlogN_pos.le _
  have hb_nn : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hNpos.le _
  calc
    ((I N) ^ (2 ^ k)) ^ p
        ≤ ((K * C) * ((Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) +
            (N : ℝ) ^ (-(1 / 2 : ℝ)))) ^ p :=
          Real.rpow_le_rpow (pow_nonneg (hI_nn N) _) h1 hp_pos.le
    _ = (K * C) ^ p *
          ((Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1)) + (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p :=
          Real.mul_rpow (mul_nonneg hK hC_nn) (add_nonneg ha_nn hb_nn)
    _ ≤ (K * C) ^ p * ((2 : ℝ) ^ p *
          (((Real.log (N : ℝ)) ^ (-α * (2 : ℝ) ^ (m - 1))) ^ p +
            ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p)) :=
          mul_le_mul_of_nonneg_left (add_rpow_le_two_rpow ha_nn hb_nn hp_pos.le)
            (Real.rpow_nonneg (mul_nonneg hK hC_nn) _)
    _ = M * ((Real.log (N : ℝ)) ^ (-β) + (N : ℝ) ^ (-γ)) := by
          rw [← mul_assoc, ← Real.rpow_mul hlogN_pos.le, ← Real.rpow_mul hNpos.le]
          have hβ_eq : -α * (2 : ℝ) ^ (m - 1) * p = -β := by dsimp only [p, β]; ring
          have hγ_eq : -(1 / 2 : ℝ) * p = -γ := by dsimp only [p, γ]; ring
          rw [hβ_eq, hγ_eq]

/-- **Step 1 (untwisted)** for `f_l = a ⊗ b`: single conull set on which
`gowersNorm q N (truncSeq N (prodSeq sys.T f y)) → 0` for all `q ≥ 1`. -/
private lemma step1_product_gowers_untwisted {k r : ℕ} (hr : 1 ≤ r)
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μX : Measure X} [IsProbabilityMeasure μX]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    {σ : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X μX σ) (hdecay : HasLogSpectralDecay σ C₀ α)
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    {π : Y → Z × X} (hπ : MeasurePreserving π μY (ν.prod μX))
    (sys : CommutingMPS Y μY (k + 1)) (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = (actZ.act (Multiplicative.ofAdd (v m)) (π y).1,
      gauss.action.act (Multiplicative.ofAdd (v m)) (π y).2))
    (hvl0 : v l ≠ 0) (hvldist : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (a : Z → ℂ) (ha_meas : Measurable a) (ha_bdd : ∀ z, ‖a z‖ ≤ 1)
    (f : Fin (k + 1) → Y → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m y, ‖f m y‖ ≤ 1)
    (hfl : ∀ y, f l y = a (π y).1 * gaussCenteredExp gauss F t (π y).2) :
    ∀ᵐ y ∂μY, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (prodSeq sys.T f y))) atTop (nhds 0) := by
  have hα : 0 < α := hdecay.1
  -- Pick `s₀ ≥ 1` with `α * 2^s₀ > 1`
  obtain ⟨s₀_raw, hs₀_raw⟩ := exists_nat_gt (1 / α)
  let s₀ : ℕ := max s₀_raw 1
  have hs₀_ge1 : 1 ≤ s₀ := le_max_right _ _
  have hpow_gt : ∀ s : ℕ, s₀ ≤ s → 1 < α * (2 : ℝ) ^ s := by
    intro s hs
    have hlt : 1 / α < (2 : ℝ) ^ s := by
      have h1 : (s₀_raw : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hs
      have h2 : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    have := (div_lt_iff₀ hα).mp hlt
    linarith
  -- For each `s ≥ s₀`, prove `gowersNorm (s + 1) N → 0` a.e. via Theorem 1(a) + Remark 8
  have hae_s : ∀ s : ℕ, s₀ ≤ s →
      ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T f y)))
        atTop (nhds 0) := by
    intro s hs
    have hs1 : 1 ≤ s := le_trans hs₀_ge1 hs
    refine remark8_lacunary_gowers (by omega : 1 ≤ s + 1)
      (fun n => measurable_prodSeq_at sys.T hf_meas n)
      (fun y n => norm_prodSeq_le sys.T hf_bdd y n)
      (fun η hη0 _ => ?_)
    let m : ℕ := (s + 1) + k
    let w : Fin m → Fin r → ℤ :=
      Fin.append (fun _ : Fin (s + 1) => slotVecDirections v l 0)
        (fun j : Fin k => slotVecDirections v l j.succ)
    have hw : ∀ j : Fin m, w j ≠ 0 := fun j => by
      refine Fin.addCases ?_ ?_ j
      · intro i; simp only [w, Fin.append_left]; exact slotVecDirections_ne_zero hvl0 hvldist 0
      · intro i; simp only [w, Fin.append_right]; exact slotVecDirections_ne_zero hvl0 hvldist i.succ
    have hbeta : 1 < α * (2 : ℝ) ^ (m - 1) / (2 : ℝ) ^ k := by
      have hm1 : m - 1 = s + k := by omega
      rw [hm1, pow_add, mul_div_assoc, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]
      exact hpow_gt s hs
    let S_dir : Fin m → Y ≃ᵐ Y :=
      Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
        (fun j : Fin k => slotDirections sys.T l j.succ)
    have hS_lift : ∀ j y, π (S_dir j y) =
        (actZ.act (Multiplicative.ofAdd (w j)) (π y).1,
         gauss.action.act (Multiplicative.ofAdd (w j)) (π y).2) := fun j y => by
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp only [S_dir, w, Fin.append_left]
        exact lift_slotDirections_eq actZ gauss.action hlift l 0 y
      · intro i
        simp only [S_dir, w, Fin.append_right]
        exact lift_slotDirections_eq actZ gauss.action hlift l i.succ y
    refine summable_of_box_bound (k := k) (m := m) (by omega) hr gauss hdecay F t w hw hbeta
      (K := Dconst (k + 1) s) (by unfold Dconst Bconst; split_ifs <;> positivity)
      (I := fun N => ∫ y, (gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T f y))) ^ (2 ^ (s + 1)) ∂μY)
      (fun N => integral_nonneg fun y => pow_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _)) _)
      (fun N hN => ?_) hη0
    have hI_eq :
        ∫ y, (gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T f y))) ^ (2 ^ (s + 1)) ∂μY =
        ∫ y, (gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f y))).re ∂μY :=
      integral_congr_ae (ae_of_all _ fun y =>
        gowersNorm_pow_eq_re hN (by omega) (IsSupportedOnIcc.truncSeq _ _))
    rw [hI_eq]
    have h1a := theorem1a_gowers sys l f hf_meas hf_bdd hN hs1
    refine h1a.trans ?_
    have hm_eq : s + (k + 1) = m := by omega
    rw [hm_eq, div_eq_mul_one_div, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold Dconst Bconst; split_ifs <;> positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Reindex `(Fin (s+1) → Ioo) × (Fin k → Ioo)` to `Fin m → Ioo`
    let e : ((Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) ×
        (Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ))) ≃
        (Fin m → Finset.Ioo (-(N : ℤ)) (N : ℤ)) :=
      { toFun := fun p => Fin.append p.1 p.2
        invFun := fun n => (fun i => n (Fin.castAdd k i), fun j => n (Fin.natAdd (s + 1) j))
        left_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun i => by simp [Fin.append_left])
          (funext fun j => by simp [Fin.append_right])
        right_inv := fun n => funext fun j =>
          Fin.addCases (fun i => by simp [Fin.append_left])
            (fun i => by simp [Fin.append_right]) j }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    refine Finset.sum_le_sum fun p _ => ?_
    have hfl_eq : f l = fun y => a (π y).1 * gaussCenteredExp gauss F t (π y).2 := funext hfl
    have happ_eq : (fun j : Fin m => (e p j).1) =
        Fin.append (fun j => (p.1 j).1) (fun j => (p.2 j).1) := by
      funext j
      refine Fin.addCases (fun i => by simp [e, Fin.append_left])
        (fun i => by simp [e, Fin.append_right]) j
    rw [hfl_eq, ← happ_eq]
    exact product_factorization_bound actZ gauss.action hπ hS_lift ha_meas ha_bdd
      (measurable_gaussCenteredExp gauss F t) (norm_gaussCenteredExp_le_one gauss F t) _
  -- Intersect over all `s ≥ s₀` and apply Gowers monotonicity for `1 ≤ q ≤ s₀`
  have hae_all : ∀ᵐ y ∂μY, ∀ s : ℕ, s₀ ≤ s →
      Tendsto (fun N : ℕ => gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T f y)))
        atTop (nhds 0) :=
    ae_all_iff.mpr fun s => by
      by_cases hs : s₀ ≤ s
      · filter_upwards [hae_s s hs] with y hy _; exact hy
      · exact ae_of_all _ fun _ h => (hs h).elim
  filter_upwards [hae_all] with y hy q hq
  by_cases hqs : s₀ + 1 ≤ q
  · have hq_eq : q = (q - 1) + 1 := by omega
    rw [hq_eq]
    exact hy (q - 1) (by omega)
  · have hq_le : q ≤ s₀ + 1 := by omega
    refine squeeze_zero_norm' (a := fun N => ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (s₀ + 1 - q) *
        gowersNorm (s₀ + 1) N (truncSeq N (prodSeq sys.T f y))) ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
      rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _))]
      exact gowersNorm_le_of_le hN hq hq_le (IsSupportedOnIcc.truncSeq _ _)
    · simpa using (hy s₀ le_rfl).const_mul (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (s₀ + 1 - q))

/-- **Step 1 (twisted)** for `f_l = a ⊗ b`: single conull set on which
`gowersNorm q N (truncSeq N (twistedProdSeq sys.T i j A a b f y)) → 0` for all `q ≥ 1`. -/
private lemma step1_product_gowers_twisted {k r d : ℕ} (hr : 1 ≤ r)
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μX : Measure X} [IsProbabilityMeasure μX]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    {σ : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X μX σ) (hdecay : HasLogSpectralDecay σ C₀ α)
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    {π : Y → Z × X} (hπ : MeasurePreserving π μY (ν.prod μX))
    (sys : CommutingMPS Y μY (k + 1)) (v : Fin (k + 1) → Fin r → ℤ)
    (l i j : Fin (k + 1)) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hlift : ∀ m y, π (sys.T m y) = (actZ.act (Multiplicative.ofAdd (v m)) (π y).1,
      gauss.action.act (Multiplicative.ofAdd (v m)) (π y).2))
    (hvl0 : v l ≠ 0) (hvldist : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (A : Y → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A) (ia ib : Fin d)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (a : Z → ℂ) (ha_meas : Measurable a) (ha_bdd : ∀ z, ‖a z‖ ≤ 1)
    (f : Fin (k + 1) → Y → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m y, ‖f m y‖ ≤ 1)
    (hfl : ∀ y, f l y = a (π y).1 * gaussCenteredExp gauss F t (π y).2) :
    ∀ᵐ y ∂μY, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (twistedProdSeq sys.T i j A ia ib f y)))
        atTop (nhds 0) := by
  have hα : 0 < α := hdecay.1
  have htw_meas : ∀ n : ℤ, Measurable (fun y => twistedProdSeq sys.T i j A ia ib f y n) := by
    intro n
    unfold twistedProdSeq
    split_ifs
    · have hcoc : ∀ m : ℕ, Measurable (fun y => cocycleIterate ((sys.T j).symm.trans (sys.T i)) A m y) := by
        intro m
        induction m with
        | zero => exact measurable_const
        | succ m ihm =>
          exact (hA.comp (measurable_zpowMap _ _)).mul ihm
      have hentry : Measurable (fun y =>
          (cocycleIterate ((sys.T j).symm.trans (sys.T i)) A n.toNat (zpowMap (sys.T j) n y)).1 ia ib) :=
        (Matrix.measurable_apply.comp measurable_subtypeVal).comp
          ((hcoc n.toNat).comp (measurable_zpowMap (sys.T j) n))
      exact hentry.mul (Finset.measurable_prod _ fun m _ =>
        (hf_meas m).comp (measurable_zpowMap (sys.T m) n))
    · exact measurable_const
  have htw_bdd : ∀ y n, ‖twistedProdSeq sys.T i j A ia ib f y n‖ ≤ 1 := by
    intro y n
    unfold twistedProdSeq
    split_ifs
    · rw [norm_mul, norm_prod]
      have h1 : ‖(cocycleIterate ((sys.T j).symm.trans (sys.T i)) A n.toNat
          (zpowMap (sys.T j) n y)).1 ia ib‖ ≤ 1 := norm_unitary_entry_le_one _ ia ib
      have h2 : ∏ m : Fin (k + 1), ‖f m (zpowMap (sys.T m) n y)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => hf_bdd m _
      nlinarith [norm_nonneg ((cocycleIterate ((sys.T j).symm.trans (sys.T i)) A n.toNat
          (zpowMap (sys.T j) n y)).1 ia ib), Finset.prod_nonneg (s := Finset.univ)
            (f := fun m : Fin (k + 1) => ‖f m (zpowMap (sys.T m) n y)‖) (fun _ _ => norm_nonneg _)]
    · simp
  obtain ⟨s₀_raw, hs₀_raw⟩ := exists_nat_gt (1 / α)
  let s₀ : ℕ := max s₀_raw 1
  have hs₀_ge1 : 1 ≤ s₀ := le_max_right _ _
  have hpow_gt : ∀ s : ℕ, s₀ ≤ s → 1 < α * (2 : ℝ) ^ s := by
    intro s hs
    have hlt : 1 / α < (2 : ℝ) ^ s := by
      have h1 : (s₀_raw : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hs
      have h2 : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    have := (div_lt_iff₀ hα).mp hlt
    linarith
  have hae_s : ∀ s : ℕ, s₀ ≤ s →
      ∀ᵐ y ∂μY, Tendsto (fun N : ℕ =>
          gowersNorm (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A ia ib f y)))
        atTop (nhds 0) := by
    intro s hs
    have hs1 : 1 ≤ s := le_trans hs₀_ge1 hs
    refine remark8_lacunary_gowers (by omega : 1 ≤ s + 1) htw_meas htw_bdd (fun η hη0 _ => ?_)
    let m : ℕ := (s + 1) + k
    let w : Fin m → Fin r → ℤ :=
      Fin.append (fun _ : Fin (s + 1) => slotVecDirections v l 0)
        (fun q : Fin k => slotVecDirections v l q.succ)
    have hw : ∀ q : Fin m, w q ≠ 0 := fun q => by
      refine Fin.addCases ?_ ?_ q
      · intro idx; simp only [w, Fin.append_left]; exact slotVecDirections_ne_zero hvl0 hvldist 0
      · intro idx; simp only [w, Fin.append_right]; exact slotVecDirections_ne_zero hvl0 hvldist idx.succ
    have hbeta : 1 < α * (2 : ℝ) ^ (m - 1) / (2 : ℝ) ^ k := by
      have hm1 : m - 1 = s + k := by omega
      rw [hm1, pow_add, mul_div_assoc, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]
      exact hpow_gt s hs
    let S_dir : Fin m → Y ≃ᵐ Y :=
      Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
        (fun q : Fin k => slotDirections sys.T l q.succ)
    have hS_lift : ∀ q y, π (S_dir q y) =
        (actZ.act (Multiplicative.ofAdd (w q)) (π y).1,
         gauss.action.act (Multiplicative.ofAdd (w q)) (π y).2) := fun q y => by
      refine Fin.addCases ?_ ?_ q
      · intro idx; simp only [S_dir, w, Fin.append_left]
        exact lift_slotDirections_eq actZ gauss.action hlift l 0 y
      · intro idx; simp only [S_dir, w, Fin.append_right]
        exact lift_slotDirections_eq actZ gauss.action hlift l idx.succ y
    have hK_nn : 0 ≤ (d : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s := by
      unfold Dconst Bconst; split_ifs <;> positivity
    refine summable_of_box_bound (k := k) (m := m) (by omega) hr gauss hdecay F t w hw hbeta
      (K := (d : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s) hK_nn
      (I := fun N => ∫ y, (gowersNorm (s + 1) N
        (truncSeq N (twistedProdSeq sys.T i j A ia ib f y))) ^ (2 ^ (s + 1)) ∂μY)
      (fun N => integral_nonneg fun y => pow_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _)) _)
      (fun N hN => ?_) hη0
    have hI_eq :
        ∫ y, (gowersNorm (s + 1) N
          (truncSeq N (twistedProdSeq sys.T i j A ia ib f y))) ^ (2 ^ (s + 1)) ∂μY =
        ∫ y, (gowersPow (s + 1) N
          (truncSeq N (twistedProdSeq sys.T i j A ia ib f y))).re ∂μY :=
      integral_congr_ae (ae_of_all _ fun y =>
        gowersNorm_pow_eq_re hN (by omega) (IsSupportedOnIcc.truncSeq _ _))
    rw [hI_eq]
    have h1b := theorem1b_cocycle_gowers_of_triangle sys l i j hij hil hjl A hA ia ib f
      hf_meas hf_bdd hN hs1
      (fun g hg => lemma7a_re_nonneg hN (by omega) hg)
      (fun g₁ g₂ h1 h2 => lemma7a_triangle hN (by omega) h1 h2)
    refine h1b.trans ?_
    have hm_eq : s + (k + 1) = m := by omega
    rw [hm_eq, div_eq_mul_one_div, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold Dconst Bconst; split_ifs <;> positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let e : ((Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) ×
        (Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ))) ≃
        (Fin m → Finset.Ioo (-(N : ℤ)) (N : ℤ)) :=
      { toFun := fun p => Fin.append p.1 p.2
        invFun := fun n => (fun idx => n (Fin.castAdd k idx), fun idx => n (Fin.natAdd (s + 1) idx))
        left_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun idx => by simp [Fin.append_left])
          (funext fun idx => by simp [Fin.append_right])
        right_inv := fun n => funext fun idx =>
          Fin.addCases (fun q => by simp [Fin.append_left])
            (fun q => by simp [Fin.append_right]) idx }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    refine Finset.sum_le_sum fun p _ => ?_
    have hfl_eq : f l = fun y => a (π y).1 * gaussCenteredExp gauss F t (π y).2 := funext hfl
    have happ_eq : (fun idx : Fin m => (e p idx).1) =
        Fin.append (fun idx => (p.1 idx).1) (fun idx => (p.2 idx).1) := by
      funext idx
      refine Fin.addCases (fun q => by simp [e, Fin.append_left])
        (fun q => by simp [e, Fin.append_right]) idx
    rw [hfl_eq, ← happ_eq]
    exact product_factorization_bound actZ gauss.action hπ hS_lift ha_meas ha_bdd
      (measurable_gaussCenteredExp gauss F t) (norm_gaussCenteredExp_le_one gauss F t) _
  have hae_all : ∀ᵐ y ∂μY, ∀ s : ℕ, s₀ ≤ s →
      Tendsto (fun N : ℕ =>
          gowersNorm (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A ia ib f y)))
        atTop (nhds 0) :=
    ae_all_iff.mpr fun s => by
      by_cases hs : s₀ ≤ s
      · filter_upwards [hae_s s hs] with y hy _; exact hy
      · exact ae_of_all _ fun _ h => (hs h).elim
  filter_upwards [hae_all] with y hy q hq
  by_cases hqs : s₀ + 1 ≤ q
  · have hq_eq : q = (q - 1) + 1 := by omega
    rw [hq_eq]
    exact hy (q - 1) (by omega)
  · have hq_le : q ≤ s₀ + 1 := by omega
    refine squeeze_zero_norm' (a := fun N => ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (s₀ + 1 - q) *
        gowersNorm (s₀ + 1) N (truncSeq N (twistedProdSeq sys.T i j A ia ib f y))) ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
      rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _))]
      exact gowersNorm_le_of_le hN hq hq_le (IsSupportedOnIcc.truncSeq _ _)
    · simpa using (hy s₀ le_rfl).const_mul (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (s₀ + 1 - q))

/-- **Step 2 (untwisted)** for `f_l = a ⊗ b` when `1 < α`: fixed `1`-bounded weight `w`. -/
private lemma step2_product_avg_untwisted {k r : ℕ} (hr : 1 ≤ r)
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μX : Measure X} [IsProbabilityMeasure μX]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    {σ : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X μX σ) (hdecay : HasLogSpectralDecay σ C₀ α)
    (hα1 : 1 < α)
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    {π : Y → Z × X} (hπ : MeasurePreserving π μY (ν.prod μX))
    (sys : CommutingMPS Y μY (k + 1)) (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = (actZ.act (Multiplicative.ofAdd (v m)) (π y).1,
      gauss.action.act (Multiplicative.ofAdd (v m)) (π y).2))
    (hvl0 : v l ≠ 0) (hvldist : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (a : Z → ℂ) (ha_meas : Measurable a) (ha_bdd : ∀ z, ‖a z‖ ≤ 1)
    (f : Fin (k + 1) → Y → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m y, ‖f m y‖ ≤ 1)
    (hfl : ∀ y, f l y = a (π y).1 * gaussCenteredExp gauss F t (π y).2)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f y) N) atTop (nhds 0) := by
  refine remark8_lacunary_avg hw (fun n => measurable_prodSeq_at sys.T hf_meas n)
    (fun y n => norm_prodSeq_le sys.T hf_bdd y n) (fun η hη0 _ => ?_)
  have hbeta : 1 < α * (2 : ℝ) ^ ((k + 1) - 1) / (2 : ℝ) ^ k := by
    simp only [Nat.add_sub_cancel, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]
    exact hα1
  refine summable_of_box_bound (k := k) (m := k + 1) (by omega) hr gauss hdecay F t
    (slotVecDirections v l) (slotVecDirections_ne_zero hvl0 hvldist) hbeta
    (K := Bconst (k + 1)) (by unfold Bconst; positivity)
    (I := fun N => ∫ y, ‖multAvg w (prodSeq sys.T f y) N‖ ^ 2 ∂μY)
    (fun N => integral_nonneg fun y => sq_nonneg _)
    (fun N hN => ?_) hη0
  have h1a := theorem1a_l2 sys l f hf_meas hf_bdd hN w hw
  refine h1a.trans ?_
  rw [div_eq_mul_one_div, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold Bconst; positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun u _ => ?_
  have hfl_eq : f l = fun y => a (π y).1 * gaussCenteredExp gauss F t (π y).2 := funext hfl
  rw [hfl_eq]
  exact product_factorization_bound actZ gauss.action hπ
    (lift_slotDirections_eq actZ gauss.action hlift l) ha_meas ha_bdd
    (measurable_gaussCenteredExp gauss F t) (norm_gaussCenteredExp_le_one gauss F t) _

/-- **Step 2 (twisted)** for `f_l = a ⊗ b` when `1 < α`: fixed `1`-bounded weight `w`. -/
private lemma step2_product_avg_twisted {k r d : ℕ} (hr : 1 ≤ r)
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μX : Measure X} [IsProbabilityMeasure μX]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    {σ : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X μX σ) (hdecay : HasLogSpectralDecay σ C₀ α)
    (hα1 : 1 < α)
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    {π : Y → Z × X} (hπ : MeasurePreserving π μY (ν.prod μX))
    (sys : CommutingMPS Y μY (k + 1)) (v : Fin (k + 1) → Fin r → ℤ)
    (l i j : Fin (k + 1)) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hlift : ∀ m y, π (sys.T m y) = (actZ.act (Multiplicative.ofAdd (v m)) (π y).1,
      gauss.action.act (Multiplicative.ofAdd (v m)) (π y).2))
    (hvl0 : v l ≠ 0) (hvldist : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (A : Y → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A) (ia ib : Fin d)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (a : Z → ℂ) (ha_meas : Measurable a) (ha_bdd : ∀ z, ‖a z‖ ≤ 1)
    (f : Fin (k + 1) → Y → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m y, ‖f m y‖ ≤ 1)
    (hfl : ∀ y, f l y = a (π y).1 * gaussCenteredExp gauss F t (π y).2)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (twistedProdSeq sys.T i j A ia ib f y) N)
      atTop (nhds 0) := by
  have htw_meas : ∀ n : ℤ, Measurable (fun y => twistedProdSeq sys.T i j A ia ib f y n) := by
    intro n
    unfold twistedProdSeq
    split_ifs
    · have hcoc : ∀ m : ℕ, Measurable (fun y => cocycleIterate ((sys.T j).symm.trans (sys.T i)) A m y) := by
        intro m
        induction m with
        | zero => exact measurable_const
        | succ m ihm => exact (hA.comp (measurable_zpowMap _ _)).mul ihm
      exact ((Matrix.measurable_apply.comp measurable_subtypeVal).comp
        ((hcoc n.toNat).comp (measurable_zpowMap (sys.T j) n))).mul
        (Finset.measurable_prod _ fun m _ => (hf_meas m).comp (measurable_zpowMap (sys.T m) n))
    · exact measurable_const
  have htw_bdd : ∀ y n, ‖twistedProdSeq sys.T i j A ia ib f y n‖ ≤ 1 := by
    intro y n
    unfold twistedProdSeq
    split_ifs
    · rw [norm_mul, norm_prod]
      have h1 := norm_unitary_entry_le_one
        (cocycleIterate ((sys.T j).symm.trans (sys.T i)) A n.toNat (zpowMap (sys.T j) n y)) ia ib
      have h2 : ∏ m : Fin (k + 1), ‖f m (zpowMap (sys.T m) n y)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => hf_bdd m _
      nlinarith [norm_nonneg ((cocycleIterate ((sys.T j).symm.trans (sys.T i)) A n.toNat
          (zpowMap (sys.T j) n y)).1 ia ib), Finset.prod_nonneg (s := Finset.univ)
            (f := fun m : Fin (k + 1) => ‖f m (zpowMap (sys.T m) n y)‖) (fun _ _ => norm_nonneg _)]
    · simp
  refine remark8_lacunary_avg hw htw_meas htw_bdd (fun η hη0 _ => ?_)
  have hbeta : 1 < α * (2 : ℝ) ^ ((k + 1) - 1) / (2 : ℝ) ^ k := by
    simp only [Nat.add_sub_cancel, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]
    exact hα1
  have hK_nn : 0 ≤ (d : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) := by unfold Bconst; positivity
  refine summable_of_box_bound (k := k) (m := k + 1) (by omega) hr gauss hdecay F t
    (slotVecDirections v l) (slotVecDirections_ne_zero hvl0 hvldist) hbeta
    (K := (d : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1)) hK_nn
    (I := fun N => ∫ y, ‖multAvg w (twistedProdSeq sys.T i j A ia ib f y) N‖ ^ 2 ∂μY)
    (fun N => integral_nonneg fun y => sq_nonneg _)
    (fun N hN => ?_) hη0
  have h1b := theorem1b_cocycle_l2 sys l i j hij hil hjl A hA ia ib f hf_meas hf_bdd hN w hw
  refine h1b.trans ?_
  rw [div_eq_mul_one_div, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK_nn
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun u _ => ?_
  have hfl_eq : f l = fun y => a (π y).1 * gaussCenteredExp gauss F t (π y).2 := funext hfl
  rw [hfl_eq]
  exact product_factorization_bound actZ gauss.action hπ
    (lift_slotDirections_eq actZ gauss.action hlift l) ha_meas ha_bdd
    (measurable_gaussCenteredExp gauss F t) (norm_gaussCenteredExp_le_one gauss F t) _

/-! ### Section 5: Step 3 — Simultaneous nilsequence vanishing for product functions `a ⊗ b` -/

/-- Expansion of `B_h(x) - E[B_h]` into a finite linear combination of centered Gaussian exponentials. -/
private lemma centered_diff_gaussCenteredExp_decomp {q r : ℕ}
    {X : Type*} [MeasurableSpace X] {μX : Measure X} [IsProbabilityMeasure μX]
    {σ : Measure (Torus r)} (gauss : StationaryGaussianAction r X μX σ)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (v₀ : Fin r → ℤ) (h : Fin q → ℕ) :
    let B_h : X → ℂ := fun x =>
      ∏ η : Fin q → Bool, parityConj (cubeWeight η)
        (gaussCenteredExp gauss F t
          (gauss.action.act (Multiplicative.ofAdd
            (cubeDot η (fun j => (h j : ℤ)) • v₀)) x))
    ∃ (S_idx : Finset (Finset (Fin q → Bool)))
      (coeff : Finset (Fin q → Bool) → ℂ)
      (F_S : Finset (Fin q → Bool) → Finset (Fin r → ℤ))
      (t_S : Finset (Fin q → Bool) → (Fin r → ℤ) → ℝ),
      ∀ x : X,
        B_h x - ∫ x', B_h x' ∂μX =
          ∑ S ∈ S_idx, coeff S * gaussCenteredExp gauss (F_S S) (t_S S) x := by
  classical
  intro B_h
  let cW : ℂ := ∫ x', Complex.exp (Complex.I * (gaussLinComb gauss F t x' : ℂ)) ∂μX
  have hcW_real : starRingEnd ℂ cW = cW := by
    rw [show cW = (Real.exp (-(1 / 2 : ℝ) *
        ∫ x, (gaussLinComb gauss F t (gauss.action.act (Multiplicative.ofAdd 0) x)) ^ 2 ∂μX) : ℂ) from
      integral_exp_I_gaussLinComb_eq gauss F t 0]
    exact Complex.conj_ofReal _
  let sgn : (Fin q → Bool) → ℝ := fun η => if Even (cubeWeight η) then 1 else -1
  let shiftVec : (Fin q → Bool) → Fin r → ℤ := fun η => cubeDot η (fun j => (h j : ℤ)) • v₀
  have hfactor_eta : ∀ (x : X) (η : Fin q → Bool),
      parityConj (cubeWeight η)
        (gaussCenteredExp gauss F t (gauss.action.act (Multiplicative.ofAdd (shiftVec η)) x)) =
      (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * ((sgn η * gaussLinComb gauss F t
          (gauss.action.act (Multiplicative.ofAdd (shiftVec η)) x) : ℝ) : ℂ)) + (-cW)) := by
    intro x η
    unfold gaussCenteredExp parityConj sgn
    split_ifs with hev
    · simp [cW, sub_eq_add_neg]
    · simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, hcW_real, cW]
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, sub_eq_add_neg]
      congr 3
      push_cast
      ring
  -- For each subset `S ⊆ (Fin q → Bool)`, define `F_S S` and `t_S S` so `gaussLinComb (F_S S) (t_S S)`
  -- equals `∑ η ∈ S, sgn η * W(T^{shiftVec η} x)`.
  let F_S : Finset (Fin q → Bool) → Finset (Fin r → ℤ) := fun S =>
    S.biUnion fun η => F.image fun p => p + shiftVec η
  let t_S : Finset (Fin q → Bool) → (Fin r → ℤ) → ℝ := fun S qv =>
    ∑ η ∈ S, if qv - shiftVec η ∈ F then sgn η * t (qv - shiftVec η) else 0
  have hlin_eq : ∀ (S : Finset (Fin q → Bool)) (x : X),
      gaussLinComb gauss (F_S S) (t_S S) x =
        ∑ η ∈ S, sgn η * gaussLinComb gauss F t
          (gauss.action.act (Multiplicative.ofAdd (shiftVec η)) x) := by
    intro S x
    simp_rw [gaussLinComb_shift]
    unfold gaussLinComb
    simp_rw [t_S, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η hη => ?_
    rw [Finset.mul_sum]
    have hsub : F.image (fun p => p + shiftVec η) ⊆ F_S S :=
      Finset.subset_biUnion_of_mem (fun η => F.image fun p => p + shiftVec η) hη
    have hsum_eq :
        ∑ qv ∈ F_S S, (if qv - shiftVec η ∈ F then sgn η * t (qv - shiftVec η) else 0) * gauss.coord qv x =
        ∑ qv ∈ F.image (fun p => p + shiftVec η), (sgn η * t (qv - shiftVec η)) * gauss.coord qv x := by
      symm
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun qv hqv => ?_
        rcases Finset.mem_image.mp hqv with ⟨p, hp, rfl⟩
        simp [hp]
      · intro qv _ hnot
        have hnotF : qv - shiftVec η ∉ F := fun hmem =>
          hnot (Finset.mem_image.mpr ⟨qv - shiftVec η, hmem, sub_add_cancel qv _⟩)
        simp [hnotF]
    rw [hsum_eq, Finset.sum_image (fun p₁ _ p₂ _ heq => add_right_cancel heq)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [add_sub_cancel_right]
    ring
  have hB_expand : ∀ x : X,
      B_h x = ∑ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
        ((1 / 2 : ℂ) ^ (2 ^ q) * (-cW) ^ (Finset.univ \ S).card) *
          Complex.exp (Complex.I * (gaussLinComb gauss (F_S S) (t_S S) x : ℂ)) := by
    intro x
    change ∏ η : Fin q → Bool, parityConj (cubeWeight η)
        (gaussCenteredExp gauss F t
          (gauss.action.act (Multiplicative.ofAdd (shiftVec η)) x)) = _
    simp_rw [hfactor_eta x]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const, ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum,
      ← hlin_eq S x]
    ring
  have hInt_S : ∀ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
      Integrable (fun x =>
        ((1 / 2 : ℂ) ^ (2 ^ q) * (-cW) ^ (Finset.univ \ S).card) *
          Complex.exp (Complex.I * (gaussLinComb gauss (F_S S) (t_S S) x : ℂ))) μX := by
    intro S _
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound
      ((Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (measurable_gaussLinComb gauss (F_S S) (t_S S))))).aestronglyMeasurable) 1
      (ae_of_all _ fun x => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  refine ⟨(Finset.univ : Finset (Fin q → Bool)).powerset,
    fun S => 2 * ((1 / 2 : ℂ) ^ (2 ^ q) * (-cW) ^ (Finset.univ \ S).card), F_S, t_S, fun x => ?_⟩
  simp_rw [hB_expand]
  rw [integral_finsetSum _ hInt_S, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_const_mul]
  unfold gaussCenteredExp
  ring

/-- Helper: given a `1`-bounded sequence `a : ℤ → ℂ` on `[1, ∞)` whose `q`-fold correlation averages
for every `h : Fin q → ℕ` with positive entries have `limsup_N ≤ ‖μ_h‖`, where `μ_h` is the
Gaussian cube integral of `b` along `v₀ ≠ 0`, `hkCorrAvg q H N a` vanishes as `N → ∞` then `H → ∞`. -/
private lemma tendsto_limsup_hkCorrAvg_zero_of_gaussian {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    {X : Type*} [MeasurableSpace X] {μX : Measure X} [IsProbabilityMeasure μX]
    {σ : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X μX σ) (hdecay : HasLogSpectralDecay σ C₀ α)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    {v₀ : Fin r → ℤ} (hv₀ : v₀ ≠ 0)
    {a : ℤ → ℂ} (ha_bdd : ∀ n, ‖a n‖ ≤ 1)
    (hlim : ∀ (h : Fin q → ℕ), (∀ j, 1 ≤ h j) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        ‖((1 : ℂ) / (N : ℂ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), iterSeqMulDiff (fun j => (h j : ℤ)) a n‖ ≤
        ‖∫ x, (∏ η : Fin q → Bool, parityConj (cubeWeight η)
          (gaussCenteredExp gauss F t
            (gauss.action.act (Multiplicative.ofAdd
              (cubeDot η (fun j => (h j : ℤ)) • v₀)) x))) ∂μX‖ + ε) :
    Tendsto (fun H : ℕ => limsup (fun N : ℕ => hkCorrAvg q H N a) atTop) atTop (nhds 0) := by
  classical
  have hα : 0 < α := hdecay.1
  let μh : (Fin q → ℕ) → ℝ := fun h =>
    ‖∫ x, (∏ η : Fin q → Bool, parityConj (cubeWeight η)
      (gaussCenteredExp gauss F t
        (gauss.action.act (Multiplicative.ofAdd
          (cubeDot η (fun j => (h j : ℤ)) • v₀)) x))) ∂μX‖
  -- Step A: For each `H ≥ 1`, `limsup_N hkCorrAvg q H N a ≤ q / H + H^{-q} ∑_{h positive} μh h`
  have hlimsup_le : ∀ H : ℕ, 1 ≤ H →
      limsup (fun N : ℕ => hkCorrAvg q H N a) atTop ≤
        (q : ℝ) / (H : ℝ) +
          ((1 : ℝ) / (H : ℝ) ^ q) *
            ∑ h ∈ Finset.univ.filter (fun h : Fin q → Fin H => ∀ j, 1 ≤ (h j).1),
              μh (fun j => (h j).1) := by
    intro H hH
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    let posSet := Finset.univ.filter (fun h : Fin q → Fin H => ∀ j, 1 ≤ (h j).1)
    let zeroSet := Finset.univ.filter (fun h : Fin q → Fin H => ¬ ∀ j, 1 ≤ (h j).1)
    have hzero_card : (zeroSet.card : ℝ) ≤ (q : ℝ) * (H : ℝ) ^ (q - 1) := by
      have hsub : zeroSet ⊆ Finset.univ.biUnion
          (fun j₀ : Fin q => Finset.univ.filter (fun h : Fin q → Fin H => (h j₀).1 = 0)) := by
        intro h hh
        simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hh
        rcases hh with ⟨j₀, hj₀⟩
        exact Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, by simp; omega⟩
      have hslice : ∀ j₀ : Fin q,
          (Finset.univ.filter (fun h : Fin q → Fin H => (h j₀).1 = 0)).card = H ^ (q - 1) := by
        intro j₀
        let e : ({h : Fin q → Fin H // (h j₀).1 = 0}) ≃ ({j : Fin q // j ≠ j₀} → Fin H) :=
          { toFun := fun h j => h.1 j.1
            invFun := fun g => ⟨fun j => if hj : j = j₀ then ⟨0, by omega⟩ else g ⟨j, hj⟩, by simp⟩
            left_inv := fun ⟨h, hh⟩ => Subtype.ext (funext fun j => by
              by_cases hj : j = j₀
              · subst hj; ext; simp [hh]
              · simp [hj])
            right_inv := fun g => funext fun ⟨j, hj⟩ => by simp [hj] }
        rw [← Fintype.card_coe]
        have h1 : Fintype.card (Finset.univ.filter (fun h : Fin q → Fin H => (h j₀).1 = 0)) =
            Fintype.card {h : Fin q → Fin H // (h j₀).1 = 0} :=
          Fintype.card_congr ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
            fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
            fun _ => rfl, fun _ => rfl⟩
        have h1card : Fintype.card {j : Fin q // j = j₀} = 1 := Fintype.card_unique
        rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_fin, h1card]
      have hnat : zeroSet.card ≤ q * H ^ (q - 1) := by
        calc
          zeroSet.card ≤ (Finset.univ.biUnion fun j₀ : Fin q =>
              Finset.univ.filter (fun h : Fin q → Fin H => (h j₀).1 = 0)).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ j₀ : Fin q, (Finset.univ.filter (fun h : Fin q → Fin H => (h j₀).1 = 0)).card :=
            Finset.card_biUnion_le
          _ = ∑ _j₀ : Fin q, H ^ (q - 1) := Finset.sum_congr rfl fun j₀ _ => hslice j₀
          _ = q * H ^ (q - 1) := by simp
      exact_mod_cast hnat
    -- Show `limsup ≤ RHS + ε` for every `ε > 0`
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev_all : ∀ᶠ N : ℕ in atTop,
        ∀ h ∈ posSet,
          ‖((1 : ℂ) / (N : ℂ)) *
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              iterSeqMulDiff (fun j => ((h j).1 : ℤ)) a n‖ ≤
          μh (fun j => (h j).1) + ε := by
      rw [Filter.eventually_all_finset]
      intro h hh
      exact hlim (fun j => (h j).1) (Finset.mem_filter.mp hh).2 ε hε
    have hev_bound : ∀ᶠ N : ℕ in atTop,
        hkCorrAvg q H N a ≤
          (q : ℝ) / (H : ℝ) +
            ((1 : ℝ) / (H : ℝ) ^ q) * ∑ h ∈ posSet, μh (fun j => (h j).1) + ε := by
      filter_upwards [hev_all, Filter.eventually_ge_atTop 1] with N hNpos hN1
      unfold hkCorrAvg
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : Fin q → Fin H => ∀ j, 1 ≤ (h j).1)]
      have hterm1 : ∀ h : Fin q → Fin H,
          ‖((1 : ℂ) / (N : ℂ)) *
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              iterSeqMulDiff (fun j => ((h j).1 : ℤ)) a n‖ ≤ 1 := by
        intro h
        have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        rw [norm_mul]
        have hc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
        rw [hc]
        calc
          ((1 : ℝ) / (N : ℝ)) *
              ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                iterSeqMulDiff (fun j => ((h j).1 : ℤ)) a n‖
              ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
                gcongr
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
                unfold iterSeqMulDiff
                rw [norm_prod]
                exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
                  rw [parityConj_norm]; exact ha_bdd _
          _ = 1 := by simp [hNposR.ne']
      have hsum_zero :
          ((1 : ℝ) / (H : ℝ) ^ q) *
            ∑ h ∈ zeroSet,
              ‖((1 : ℂ) / (N : ℂ)) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  iterSeqMulDiff (fun j => ((h j).1 : ℤ)) a n‖ ≤ (q : ℝ) / (H : ℝ) := by
        calc
          ((1 : ℝ) / (H : ℝ) ^ q) * ∑ h ∈ zeroSet, _
              ≤ ((1 : ℝ) / (H : ℝ) ^ q) * (zeroSet.card : ℝ) := by
                gcongr
                calc ∑ h ∈ zeroSet, _ ≤ ∑ _h ∈ zeroSet, (1 : ℝ) :=
                      Finset.sum_le_sum fun h _ => hterm1 h
                  _ = _ := by simp
          _ ≤ ((1 : ℝ) / (H : ℝ) ^ q) * ((q : ℝ) * (H : ℝ) ^ (q - 1)) := by gcongr
          _ = (q : ℝ) / (H : ℝ) := by
                have hHq : (H : ℝ) ^ q = (H : ℝ) ^ (q - 1) * (H : ℝ) := by
                  rw [← pow_succ, Nat.sub_add_cancel hq]
                rw [hHq]
                field_simp
      have hsum_pos :
          ((1 : ℝ) / (H : ℝ) ^ q) *
            ∑ h ∈ posSet,
              ‖((1 : ℂ) / (N : ℂ)) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  iterSeqMulDiff (fun j => ((h j).1 : ℤ)) a n‖ ≤
            ((1 : ℝ) / (H : ℝ) ^ q) * ∑ h ∈ posSet, μh (fun j => (h j).1) + ε := by
        have hcard_le : (posSet.card : ℝ) ≤ (H : ℝ) ^ q := by
          have hnat : posSet.card ≤ H ^ q := by
            calc posSet.card ≤ (Finset.univ : Finset (Fin q → Fin H)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = H ^ q := by simp
          exact_mod_cast hnat
        calc
          ((1 : ℝ) / (H : ℝ) ^ q) * ∑ h ∈ posSet, _
              ≤ ((1 : ℝ) / (H : ℝ) ^ q) * ∑ h ∈ posSet, (μh (fun j => (h j).1) + ε) := by
                gcongr with h hh
                exact hNpos h hh
          _ = ((1 : ℝ) / (H : ℝ) ^ q) * ∑ h ∈ posSet, μh (fun j => (h j).1) +
                ((1 : ℝ) / (H : ℝ) ^ q) * ((posSet.card : ℝ) * ε) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
          _ ≤ ((1 : ℝ) / (H : ℝ) ^ q) * ∑ h ∈ posSet, μh (fun j => (h j).1) +
                ((1 : ℝ) / (H : ℝ) ^ q) * ((H : ℝ) ^ q * ε) := by gcongr
          _ = ((1 : ℝ) / (H : ℝ) ^ q) * ∑ h ∈ posSet, μh (fun j => (h j).1) + ε := by
                field_simp
      rw [mul_add]
      linarith
    exact Filter.limsup_le_of_le
      ⟨0, fun b hb => by
        rw [Filter.eventually_map] at hb
        obtain ⟨N, hN⟩ := hb.exists
        exact le_trans (hkCorrAvg_nonneg q H N a) hN⟩
      hev_bound
  -- Step B: Bound `H^{-q} ∑_{h positive} μh h` using `gaussian_cube_avg_decay` with `w := fun _ => v₀`
  obtain ⟨C, H₀, hC_nn, _, hcube⟩ :=
    gaussian_cube_avg_decay hq hr gauss hdecay F t (fun _ : Fin q => v₀) (fun _ => hv₀)
  refine squeeze_zero_norm'
    (a := fun H : ℕ => (q : ℝ) / (H : ℝ) +
      C * ((Real.log (H : ℝ)) ^ (-α * (2 : ℝ) ^ (q - 1)) + (H : ℝ) ^ (-(1 / 2 : ℝ)))) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨max H₀ 1, fun H hH => ?_⟩
    have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
    have hH0 : H₀ ≤ H := le_trans (le_max_left _ _) hH
    have hlimsup_nn : 0 ≤ limsup (fun N : ℕ => hkCorrAvg q H N a) atTop := by
      refine Filter.le_limsup_of_le ?_ (fun b hb => ?_)
      · exact ⟨1, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr
          ⟨1, fun N hN => hkCorrAvg_le_one hH1 hN ha_bdd⟩)⟩
      · obtain ⟨N, hN⟩ := hb.exists
        exact le_trans (hkCorrAvg_nonneg q H N a) hN
    rw [Real.norm_of_nonneg hlimsup_nn]
    refine (hlimsup_le H hH1).trans (add_le_add le_rfl ?_)
    -- Embed `posSet` into `Fin q → Ioo (-H) H`
    let emb : (Fin q → Fin H) → (Fin q → Finset.Ioo (-(H : ℤ)) (H : ℤ)) :=
      fun h j => ⟨((h j).1 : ℤ), Finset.mem_Ioo.mpr ⟨by omega, by exact_mod_cast (h j).2⟩⟩
    have hemb_inj : Function.Injective emb := by
      intro h₁ h₂ heq
      funext j
      apply Fin.ext
      have hval : ((h₁ j).1 : ℤ) = ((h₂ j).1 : ℤ) := congrArg Subtype.val (congrFun heq j)
      exact_mod_cast hval
    have hcube_eq : ∀ h : Fin q → Fin H,
        μh (fun j => (h j).1) =
          ‖∫ x, (∏ η : Fin q → Bool, parityConj (cubeWeight η)
            (gaussCenteredExp gauss F t
              (gauss.action.act (Multiplicative.ofAdd
                (cubeVertexVec (fun _ : Fin q => v₀) (fun j => (emb h j).1) η)) x))) ∂μX‖ := by
      intro h
      dsimp only [μh]
      have hvec : ∀ η : Fin q → Bool,
          cubeDot η (fun j => ((h j).1 : ℤ)) • v₀ =
            cubeVertexVec (fun _ : Fin q => v₀) (fun j => (emb h j).1) η := by
        intro η; ext c
        simp only [Pi.smul_apply, smul_eq_mul, cubeDot, cubeVertexVec, emb, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases η j <;> simp
      simp_rw [hvec]
    have hsum_le :
        ∑ h ∈ Finset.univ.filter (fun h : Fin q → Fin H => ∀ j, 1 ≤ (h j).1),
          μh (fun j => (h j).1) ≤
        ∑ n : Fin q → Finset.Ioo (-(H : ℤ)) (H : ℤ),
          ‖∫ x, (∏ η : Fin q → Bool, parityConj (cubeWeight η)
            (gaussCenteredExp gauss F t
              (gauss.action.act (Multiplicative.ofAdd
                (cubeVertexVec (fun _ : Fin q => v₀) (fun j => (n j).1) η)) x))) ∂μX‖ := by
      simp_rw [hcube_eq]
      let fsum : (Fin q → Finset.Ioo (-(H : ℤ)) (H : ℤ)) → ℝ := fun n =>
        ‖∫ x, (∏ η : Fin q → Bool, parityConj (cubeWeight η)
          (gaussCenteredExp gauss F t
            (gauss.action.act (Multiplicative.ofAdd
              (cubeVertexVec (fun _ : Fin q => v₀) (fun j => (n j).1) η)) x))) ∂μX‖
      change ∑ h ∈ Finset.univ.filter (fun h : Fin q → Fin H => ∀ j, 1 ≤ (h j).1), fsum (emb h) ≤
        ∑ n : Fin q → Finset.Ioo (-(H : ℤ)) (H : ℤ), fsum n
      rw [← Finset.sum_image (fun _ _ _ _ heq => hemb_inj heq)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans (hcube H hH0)
  · have h1 : Tendsto (fun H : ℕ => (q : ℝ) / (H : ℝ)) atTop (nhds 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (q : ℝ))
    have h2 : Tendsto (fun H : ℕ => (Real.log (H : ℝ)) ^ (-α * (2 : ℝ) ^ (q - 1))) atTop (nhds 0) := by
      have hexp_pos : 0 < α * (2 : ℝ) ^ (q - 1) := by positivity
      have h := (tendsto_rpow_neg_atTop hexp_pos).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def, neg_mul] using h
    have h3 : Tendsto (fun H : ℕ => (H : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    simpa using h1.add ((h2.add h3).const_mul C)

/-- **Step 3 (untwisted)** for `f_l = a ⊗ b`: single conull set on which all nilsequence averages
vanish simultaneously (for arbitrary `α > 0`). -/
private lemma step3_product_nilsequence_untwisted {k r : ℕ} (hr : 1 ≤ r)
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μX : Measure X} [IsProbabilityMeasure μX]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    {σ : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X μX σ) (hdecay : HasLogSpectralDecay σ C₀ α)
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    {π : Y → Z × X} (hπ : MeasurePreserving π μY (ν.prod μX))
    (sys : CommutingMPS Y μY (k + 1)) (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = (actZ.act (Multiplicative.ofAdd (v m)) (π y).1,
      gauss.action.act (Multiplicative.ofAdd (v m)) (π y).2))
    (hvl0 : v l ≠ 0) (hvldist : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (a : Z → ℂ) (ha_meas : Measurable a) (ha_bdd : ∀ z, ‖a z‖ ≤ 1)
    (f : Fin (k + 1) → Y → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m y, ‖f m y‖ ≤ 1)
    (hfl : ∀ y, f l y = a (π y).1 * gaussCenteredExp gauss F t (π y).2)
    (hHK : HostKraLocalCriterion) :
    ∀ᵐ y ∂μY, ∀ w : ℤ → ℂ, IsNilsequence w →
      Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq sys.T f y) N)
        atTop (nhds 0) := by
  classical
  -- For fixed `q ≥ 1` and `h : Fin q → ℕ` (positive), prove the `limsup` bound a.e.
  have hae_qh : ∀ (q : ℕ), 1 ≤ q → ∀ (h : Fin q → ℕ), (∀ j, 1 ≤ h j) →
      ∀ᵐ y ∂μY, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        ‖((1 : ℂ) / (N : ℂ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iterSeqMulDiff (fun j => (h j : ℤ)) (prodSeq sys.T f y) n‖ ≤
        ‖∫ x, (∏ η : Fin q → Bool, parityConj (cubeWeight η)
          (gaussCenteredExp gauss F t
            (gauss.action.act (Multiplicative.ofAdd
              (cubeDot η (fun j => (h j : ℤ)) • v l)) x))) ∂μX‖ + ε := by
    intro q hq h hh
    let A_h : Z → ℂ := fun z =>
      ∏ η : Fin q → Bool, parityConj (cubeWeight η)
        (a (actZ.act (Multiplicative.ofAdd (cubeDot η (fun j => (h j : ℤ)) • v l)) z))
    let B_h : X → ℂ := fun x =>
      ∏ η : Fin q → Bool, parityConj (cubeWeight η)
        (gaussCenteredExp gauss F t
          (gauss.action.act (Multiplicative.ofAdd (cubeDot η (fun j => (h j : ℤ)) • v l)) x))
    let μ_h : ℂ := ∫ x', B_h x' ∂μX
    have hAh_meas : Measurable A_h :=
      Finset.measurable_prod _ fun η _ =>
        (measurable_parityConj _).comp (ha_meas.comp (actZ.act _).measurable)
    have hAh_bdd : ∀ z, ‖A_h z‖ ≤ 1 := fun z => by
      dsimp only [A_h]; rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
        rw [parityConj_norm]; exact ha_bdd _
    let F_h : Fin (k + 1) → Y → ℂ := fun m =>
      iterMapMulDiff (fun _ : Fin q => sys.T m) (fun j => (h j : ℤ)) (f m)
    have hFh_meas : ∀ m, Measurable (F_h m) := fun m =>
      measurable_iterMapMulDiff _ _ (hf_meas m)
    have hFh_bdd : ∀ m y, ‖F_h m y‖ ≤ 1 := fun m y =>
      norm_iterMapMulDiff_le _ _ (hf_bdd m) y
    -- Decompose `B_h - μ_h` into centered Gaussian exponentials
    obtain ⟨S_idx, coeff, F_S, t_S, hdecomp⟩ :=
      centered_diff_gaussCenteredExp_decomp gauss F t (v l) h
    -- For each `S ∈ S_idx`, apply Step 1 (at `q = 1`)
    have hae_S : ∀ S ∈ S_idx,
        ∀ᵐ y ∂μY, Tendsto (fun N : ℕ =>
          ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            prodSeq sys.T
              (Function.update F_h l (fun y => A_h (π y).1 * gaussCenteredExp gauss (F_S S) (t_S S) (π y).2))
              y n) atTop (nhds 0) := by
      intro S _
      let fS := Function.update F_h l
        (fun y => A_h (π y).1 * gaussCenteredExp gauss (F_S S) (t_S S) (π y).2)
      have hfS_meas : ∀ m, Measurable (fS m) := fun m => by
        by_cases hm : m = l
        · subst hm; simp only [fS, Function.update_self]
          exact (hAh_meas.comp (measurable_fst.comp hπ.measurable)).mul
            ((measurable_gaussCenteredExp gauss (F_S S) (t_S S)).comp
              (measurable_snd.comp hπ.measurable))
        · simp only [fS, Function.update_of_ne hm]; exact hFh_meas m
      have hfS_bdd : ∀ m y, ‖fS m y‖ ≤ 1 := fun m y => by
        by_cases hm : m = l
        · subst hm; simp only [fS, Function.update_self, norm_mul]
          have h1 := hAh_bdd (π y).1
          have h2 := norm_gaussCenteredExp_le_one gauss (F_S S) (t_S S) (π y).2
          nlinarith [norm_nonneg (A_h (π y).1), norm_nonneg (gaussCenteredExp gauss (F_S S) (t_S S) (π y).2)]
        · simp only [fS, Function.update_of_ne hm]; exact hFh_bdd m y
      have hstep1 := step1_product_gowers_untwisted hr gauss hdecay actZ hπ sys v l hlift hvl0 hvldist
        (F_S S) (t_S S) A_h hAh_meas hAh_bdd fS hfS_meas hfS_bdd (fun y => by simp [fS])
      filter_upwards [hstep1] with y hy
      have h1 := hy 1 le_rfl
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      exact gowersNorm_one_truncSeq_eq _ hN
    have hae_allS : ∀ᵐ y ∂μY, ∀ S ∈ S_idx,
        Tendsto (fun N : ℕ =>
          ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            prodSeq sys.T
              (Function.update F_h l (fun y => A_h (π y).1 * gaussCenteredExp gauss (F_S S) (t_S S) (π y).2))
              y n) atTop (nhds 0) :=
      (ae_ball_iff S_idx.countable_toSet).mpr hae_S
    -- Key algebraic identity for `n ≥ 1`
    have hsplit_n : ∀ (y : Y) (n : ℤ), 1 ≤ n →
        iterSeqMulDiff (fun j => (h j : ℤ)) (prodSeq sys.T f y) n =
          μ_h * prodSeq sys.T (Function.update F_h l (fun y => A_h (π y).1)) y n +
          ∑ S ∈ S_idx, coeff S *
            prodSeq sys.T
              (Function.update F_h l (fun y => A_h (π y).1 * gaussCenteredExp gauss (F_S S) (t_S S) (π y).2))
              y n := by
      intro y n hn
      have hiter_eq :
          iterSeqMulDiff (fun j => (h j : ℤ)) (prodSeq sys.T f y) n = prodSeq sys.T F_h y n := by
        unfold iterSeqMulDiff prodSeq
        simp only [hn, ↓reduceIte]
        have hpos_all : ∀ η : Fin q → Bool, 1 ≤ n + cubeDot η (fun j => (h j : ℤ)) := by
          intro η
          have hdot_nn : 0 ≤ cubeDot η (fun j => (h j : ℤ)) :=
            Finset.sum_nonneg fun j _ => by cases η j <;> positivity
          omega
        have h1 : ∀ η : Fin q → Bool,
            parityConj (cubeWeight η)
              (if 1 ≤ n + cubeDot η (fun j => (h j : ℤ)) then
                ∏ m : Fin (k + 1), f m (zpowMap (sys.T m) (n + cubeDot η (fun j => (h j : ℤ))) y)
              else 0) =
            ∏ m : Fin (k + 1), parityConj (cubeWeight η)
              (f m (composeShifts (fun _ : Fin q => sys.T m)
                (fun j => if η j then (h j : ℤ) else 0) (zpowMap (sys.T m) n y))) := by
          intro η
          simp only [hpos_all η, ↓reduceIte, parityConj_prod]
          refine Finset.prod_congr rfl fun m _ => ?_
          congr 2
          rw [composeShifts_const]
          change zpowMap (sys.T m) (n + cubeDot η (fun j => (h j : ℤ))) y =
            zpowMap (sys.T m) (cubeDot η (fun j => (h j : ℤ))) (zpowMap (sys.T m) n y)
          rw [add_comm n, zpowMap_add]
        simp_rw [h1]
        rw [Finset.prod_comm]
        rfl
      have hFl_eq : ∀ y' : Y, F_h l y' = A_h (π y').1 * B_h (π y').2 := by
        intro y'
        unfold F_h iterMapMulDiff A_h B_h
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun η _ => ?_
        rw [hfl, lift_composeShifts_eq actZ gauss.action (fun _ => hlift l),
          sum_ite_smul_eq_cubeVertexVec]
        have hv_eq : cubeVertexVec (fun _ : Fin q => v l) (fun j => (h j : ℤ)) η =
            cubeDot η (fun j => (h j : ℤ)) • v l := by
          ext c
          simp only [cubeVertexVec, Pi.smul_apply, smul_eq_mul, cubeDot, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases η j <;> simp
        rw [hv_eq]
        exact parityConj_mul (cubeWeight η) _ _
      rw [hiter_eq]
      simp only [prodSeq, hn, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      have hbase_l :
          ∏ m : Fin (k + 1), Function.update F_h l (fun y => A_h (π y).1) m (zpowMap (sys.T m) n y) =
          A_h (π (zpowMap (sys.T l) n y)).1 *
            ∏ m ∈ Finset.univ.erase l, F_h m (zpowMap (sys.T m) n y) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun m hm => ?_
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      have hS_l : ∀ S ∈ S_idx,
          ∏ m : Fin (k + 1),
            Function.update F_h l (fun y => A_h (π y).1 * gaussCenteredExp gauss (F_S S) (t_S S) (π y).2) m
              (zpowMap (sys.T m) n y) =
          (A_h (π (zpowMap (sys.T l) n y)).1 * gaussCenteredExp gauss (F_S S) (t_S S) (π (zpowMap (sys.T l) n y)).2) *
            ∏ m ∈ Finset.univ.erase l, F_h m (zpowMap (sys.T m) n y) := by
        intro S _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun m hm => ?_
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      rw [hbase_l, Finset.sum_congr rfl fun S hS => by rw [hS_l S hS]]
      rw [hFl_eq]
      have hBh : B_h (π (zpowMap (sys.T l) n y)).2 =
          μ_h + ∑ S ∈ S_idx, coeff S * gaussCenteredExp gauss (F_S S) (t_S S) (π (zpowMap (sys.T l) n y)).2 := by
        have := hdecomp (π (zpowMap (sys.T l) n y)).2
        dsimp only [μ_h]
        linear_combination this
      rw [hBh, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun S _ => by ring
    filter_upwards [hae_allS] with y hy ε hε
    have hsum_tendsto :
        Tendsto (fun N : ℕ =>
          ∑ S ∈ S_idx, coeff S * (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            prodSeq sys.T
              (Function.update F_h l (fun y => A_h (π y).1 * gaussCenteredExp gauss (F_S S) (t_S S) (π y).2))
              y n)) atTop (nhds 0) := by
      exact tendsto_finset_sum_zero S_idx fun S hS => by
        simpa using (hy S hS).const_mul (coeff S)
    have hev_small : ∀ᶠ N : ℕ in atTop,
        dist (∑ S ∈ S_idx, coeff S * (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            prodSeq sys.T
              (Function.update F_h l (fun y => A_h (π y).1 * gaussCenteredExp gauss (F_S S) (t_S S) (π y).2))
              y n)) 0 < ε :=
      Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hsum_tendsto) ε hε)
    filter_upwards [hev_small, Filter.eventually_ge_atTop 1] with N hN_small hN1
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have havg_eq :
        ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          iterSeqMulDiff (fun j => (h j : ℤ)) (prodSeq sys.T f y) n =
        μ_h * (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          prodSeq sys.T (Function.update F_h l (fun y => A_h (π y).1)) y n) +
        ∑ S ∈ S_idx, coeff S * (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          prodSeq sys.T
            (Function.update F_h l (fun y => A_h (π y).1 * gaussCenteredExp gauss (F_S S) (t_S S) (π y).2))
            y n) := by
      have hsum_n :
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iterSeqMulDiff (fun j => (h j : ℤ)) (prodSeq sys.T f y) n =
          μ_h * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            prodSeq sys.T (Function.update F_h l (fun y => A_h (π y).1)) y n) +
          ∑ S ∈ S_idx, coeff S * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            prodSeq sys.T
              (Function.update F_h l (fun y => A_h (π y).1 * gaussCenteredExp gauss (F_S S) (t_S S) (π y).2))
              y n) := by
        rw [Finset.sum_congr rfl fun n hn => hsplit_n y n (Finset.mem_Icc.mp hn).1,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
      rw [hsum_n, mul_add]
      congr 1
      · ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
    rw [havg_eq]
    have hbase_le :
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          prodSeq sys.T (Function.update F_h l (fun y => A_h (π y).1)) y n‖ ≤ 1 := by
      rw [norm_mul]
      have hc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
      rw [hc]
      calc
        ((1 : ℝ) / (N : ℝ)) *
            ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              prodSeq sys.T (Function.update F_h l (fun y => A_h (π y).1)) y n‖
            ≤ ((1 : ℝ) / (N : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
              gcongr
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
              refine norm_prodSeq_le sys.T (fun m y' => ?_) y n
              by_cases hm : m = l
              · subst hm; simp [hAh_bdd]
              · simp [Function.update_of_ne hm, hFh_bdd m y']
        _ = 1 := by simp [hNposR.ne']
    rw [dist_zero_right] at hN_small
    calc
      ‖μ_h * _ + _‖ ≤ ‖μ_h * _‖ + ‖_‖ := norm_add_le _ _
      _ = ‖μ_h‖ * ‖_‖ + ‖_‖ := by rw [norm_mul]
      _ ≤ ‖μ_h‖ * 1 + ε := add_le_add (mul_le_mul_of_nonneg_left hbase_le (norm_nonneg _)) hN_small.le
      _ = ‖μ_h‖ + ε := by ring
  -- Intersect over countable `(q, h)`
  have hae_all : ∀ᵐ y ∂μY, ∀ (q : ℕ), 1 ≤ q → ∀ (h : Fin q → ℕ), (∀ j, 1 ≤ h j) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        ‖((1 : ℂ) / (N : ℂ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iterSeqMulDiff (fun j => (h j : ℤ)) (prodSeq sys.T f y) n‖ ≤
        ‖∫ x, (∏ η : Fin q → Bool, parityConj (cubeWeight η)
          (gaussCenteredExp gauss F t
            (gauss.action.act (Multiplicative.ofAdd
              (cubeDot η (fun j => (h j : ℤ)) • v l)) x))) ∂μX‖ + ε := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 1 ≤ q
    · have : ∀ᵐ y ∂μY, ∀ h : Fin q → ℕ, (∀ j, 1 ≤ h j) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            ‖((1 : ℂ) / (N : ℂ)) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                iterSeqMulDiff (fun j => (h j : ℤ)) (prodSeq sys.T f y) n‖ ≤
            ‖∫ x, (∏ η : Fin q → Bool, parityConj (cubeWeight η)
              (gaussCenteredExp gauss F t
                (gauss.action.act (Multiplicative.ofAdd
                  (cubeDot η (fun j => (h j : ℤ)) • v l)) x))) ∂μX‖ + ε := by
        rw [ae_all_iff]
        intro h
        by_cases hh : ∀ j, 1 ≤ h j
        · filter_upwards [hae_qh q hq h hh] with y hy _; exact hy
        · exact ae_of_all _ fun _ h' => (hh h').elim
      filter_upwards [this] with y hy _; exact hy
    · exact ae_of_all _ fun _ hq' => (hq hq').elim
  filter_upwards [hae_all] with y hy w hw
  rcases hw with ⟨s, hs⟩
  have hs1 : 1 ≤ s := hs.1
  have hcond := tendsto_limsup_hkCorrAvg_zero_of_gaussian (q := s + 1) (by omega) hr
    gauss hdecay F t hvl0 (norm_prodSeq_le sys.T hf_bdd y) (hy (s + 1) (by omega))
  have hnil := lemma7c_nilsequence hHK (r := s + 1) (by omega)
    (norm_prodSeq_le sys.T hf_bdd y) hcond hs
  refine hnil.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  exact (multAvg_eq_Icc_int w (prodSeq sys.T f y) hN).symm

/-- **Step 3 (twisted)** for `f_l = a ⊗ b`: single conull set on which all nilsequence averages
vanish simultaneously (for arbitrary `α > 0`), via the free Haar lift and `Measure.ae_ae_of_ae_prod`. -/
private lemma step3_product_nilsequence_twisted {k r d : ℕ} (hr : 1 ≤ r)
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μX : Measure X} [IsProbabilityMeasure μX]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    {σ : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X μX σ) (hdecay : HasLogSpectralDecay σ C₀ α)
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    {π : Y → Z × X} (hπ : MeasurePreserving π μY (ν.prod μX))
    (sys : CommutingMPS Y μY (k + 1)) (v : Fin (k + 1) → Fin r → ℤ)
    (l i j : Fin (k + 1)) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hlift : ∀ m y, π (sys.T m y) = (actZ.act (Multiplicative.ofAdd (v m)) (π y).1,
      gauss.action.act (Multiplicative.ofAdd (v m)) (π y).2))
    (hvl0 : v l ≠ 0) (hvldist : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (A : Y → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A) (ia ib : Fin d)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (a : Z → ℂ) (ha_meas : Measurable a) (ha_bdd : ∀ z, ‖a z‖ ≤ 1)
    (f : Fin (k + 1) → Y → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m y, ‖f m y‖ ≤ 1)
    (hfl : ∀ y, f l y = a (π y).1 * gaussCenteredExp gauss F t (π y).2)
    (hHK : HostKraLocalCriterion) :
    ∀ᵐ y ∂μY, ∀ w : ℤ → ℂ, IsNilsequence w →
      Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
        (twistedProdSeq sys.T i j A ia ib f y) N) atTop (nhds 0) := by
  classical
  have htw_bdd_fn : ∀ (f' : Fin (k + 1) → Y → ℂ), (∀ m y, ‖f' m y‖ ≤ 1) →
      ∀ y n, ‖twistedProdSeq sys.T i j A ia ib f' y n‖ ≤ 1 := by
    intro f' hf' y n
    unfold twistedProdSeq
    split_ifs
    · rw [norm_mul, norm_prod]
      have h1 := norm_unitary_entry_le_one
        (cocycleIterate ((sys.T j).symm.trans (sys.T i)) A n.toNat (zpowMap (sys.T j) n y)) ia ib
      have h2 : ∏ m : Fin (k + 1), ‖f' m (zpowMap (sys.T m) n y)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => hf' m _
      nlinarith [norm_nonneg ((cocycleIterate ((sys.T j).symm.trans (sys.T i)) A n.toNat
          (zpowMap (sys.T j) n y)).1 ia ib), Finset.prod_nonneg (s := Finset.univ)
            (f := fun m : Fin (k + 1) => ‖f' m (zpowMap (sys.T m) n y)‖) (fun _ _ => norm_nonneg _)]
    · simp
  -- Free Haar lift system on `Y × HaarFiber k d`
  let sysLift := haarLiftMPS sys i j hij A hA
  let μLift := haarLiftMeasure μY k d
  let πLift : Y × HaarFiber k d → Z × X := fun p => π p.1
  have hπLift : MeasurePreserving πLift μLift (ν.prod μX) :=
    hπ.comp MeasureTheory.measurePreserving_fst
  have hlift_Lift : ∀ m p, πLift (sysLift.T m p) =
      (actZ.act (Multiplicative.ofAdd (v m)) (πLift p).1,
       gauss.action.act (Multiplicative.ofAdd (v m)) (πLift p).2) := fun m p => by
    dsimp only [πLift, sysLift]
    rw [haarLiftMPS_fst]
    exact hlift m p.1
  let Flift := haarLiftFun i j f ia ib
  have hFlift_meas : ∀ c m, Measurable (Flift c m) := fun c m =>
    measurable_haarLiftFun i j hf_meas ia ib c m
  have hFlift_bdd : ∀ c m p, ‖Flift c m p‖ ≤ 1 := fun c m p =>
    norm_haarLiftFun_le i j hf_bdd ia ib c m p
  have hae_qh : ∀ (q : ℕ), 1 ≤ q → ∀ (h : Fin q → ℕ), (∀ idx, 1 ≤ h idx) →
      ∀ᵐ y ∂μY, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        ‖((1 : ℂ) / (N : ℂ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iterSeqMulDiff (fun idx => (h idx : ℤ))
              (twistedProdSeq sys.T i j A ia ib f y) n‖ ≤
        ‖∫ x, (∏ η : Fin q → Bool, parityConj (cubeWeight η)
          (gaussCenteredExp gauss F t
            (gauss.action.act (Multiplicative.ofAdd
              (cubeDot η (fun idx => (h idx : ℤ)) • v l)) x))) ∂μX‖ + ε := by
    intro q hq h hh
    let A_h : Z → ℂ := fun z =>
      ∏ η : Fin q → Bool, parityConj (cubeWeight η)
        (a (actZ.act (Multiplicative.ofAdd (cubeDot η (fun idx => (h idx : ℤ)) • v l)) z))
    let B_h : X → ℂ := fun x =>
      ∏ η : Fin q → Bool, parityConj (cubeWeight η)
        (gaussCenteredExp gauss F t
          (gauss.action.act (Multiplicative.ofAdd (cubeDot η (fun idx => (h idx : ℤ)) • v l)) x))
    let μ_h : ℂ := ∫ x', B_h x' ∂μX
    have hAh_meas : Measurable A_h :=
      Finset.measurable_prod _ fun η _ =>
        (measurable_parityConj _).comp (ha_meas.comp (actZ.act _).measurable)
    have hAh_bdd : ∀ z, ‖A_h z‖ ≤ 1 := fun z => by
      dsimp only [A_h]; rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
        rw [parityConj_norm]; exact ha_bdd _
    -- For each `cf : (Fin q → Bool) → Fin d`, define the lifted factor functions `G_c`
    let G_c : ((Fin q → Bool) → Fin d) → Fin (k + 1) → Y × HaarFiber k d → ℂ := fun cf m p =>
      ∏ η : Fin q → Bool, parityConj (cubeWeight η)
        (Flift (cf η) m (zpowMap (sysLift.T m) (cubeDot η (fun idx => (h idx : ℤ))) p))
    have hGc_meas : ∀ cf m, Measurable (G_c cf m) := fun cf m =>
      Finset.measurable_prod _ fun η _ =>
        (measurable_parityConj _).comp ((hFlift_meas (cf η) m).comp (measurable_zpowMap _ _))
    have hGc_bdd : ∀ cf m p, ‖G_c cf m p‖ ≤ 1 := fun cf m p => by
      dsimp only [G_c]; rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
        rw [parityConj_norm]; exact hFlift_bdd (cf η) m _
    -- Decompose `B_h - μ_h` into centered Gaussian exponentials
    obtain ⟨S_idx, coeff, F_S, t_S, hdecomp⟩ :=
      centered_diff_gaussCenteredExp_decomp gauss F t (v l) h
    -- Apply untwisted Step 1 on `(Y × HaarFiber k d, μLift, sysLift)` to each `(cf, S)`
    have hae_cS : ∀ cf : (Fin q → Bool) → Fin d, ∀ S ∈ S_idx,
        ∀ᵐ p ∂μLift, Tendsto (fun N : ℕ =>
          ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            prodSeq sysLift.T
              (Function.update (G_c cf) l
                (fun p => A_h (πLift p).1 * gaussCenteredExp gauss (F_S S) (t_S S) (πLift p).2))
              p n) atTop (nhds 0) := by
      intro cf S _
      let gCS := Function.update (G_c cf) l
        (fun p => A_h (πLift p).1 * gaussCenteredExp gauss (F_S S) (t_S S) (πLift p).2)
      have hgCS_meas : ∀ m, Measurable (gCS m) := fun m => by
        by_cases hm : m = l
        · subst hm; simp only [gCS, Function.update_self]
          exact (hAh_meas.comp (measurable_fst.comp hπLift.measurable)).mul
            ((measurable_gaussCenteredExp gauss (F_S S) (t_S S)).comp
              (measurable_snd.comp hπLift.measurable))
        · simp only [gCS, Function.update_of_ne hm]; exact hGc_meas cf m
      have hgCS_bdd : ∀ m p, ‖gCS m p‖ ≤ 1 := fun m p => by
        by_cases hm : m = l
        · subst hm; simp only [gCS, Function.update_self, norm_mul]
          have h1 := hAh_bdd (πLift p).1
          have h2 := norm_gaussCenteredExp_le_one gauss (F_S S) (t_S S) (πLift p).2
          nlinarith [norm_nonneg (A_h (πLift p).1),
            norm_nonneg (gaussCenteredExp gauss (F_S S) (t_S S) (πLift p).2)]
        · simp only [gCS, Function.update_of_ne hm]; exact hGc_bdd cf m p
      have hstep1 := step1_product_gowers_untwisted hr gauss hdecay actZ hπLift sysLift v l
        hlift_Lift hvl0 hvldist (F_S S) (t_S S) A_h hAh_meas hAh_bdd gCS hgCS_meas hgCS_bdd
        (fun p => by simp [gCS])
      filter_upwards [hstep1] with p hp
      have h1 := hp 1 le_rfl
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      exact gowersNorm_one_truncSeq_eq _ hN
    -- Combine over finitely many `(cf, S)` on `μLift = μY.prod (haarFiberMeasure k d)`
    have hae_lift : ∀ᵐ p ∂μLift,
        Tendsto (fun N : ℕ =>
          ∑ cf : (Fin q → Bool) → Fin d, ∑ S ∈ S_idx, coeff S *
            (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              prodSeq sysLift.T
                (Function.update (G_c cf) l
                  (fun p => A_h (πLift p).1 * gaussCenteredExp gauss (F_S S) (t_S S) (πLift p).2))
                p n)) atTop (nhds 0) := by
      have hall : ∀ᵐ p ∂μLift, ∀ cf : (Fin q → Bool) → Fin d, ∀ S ∈ S_idx,
          Tendsto (fun N : ℕ =>
            ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              prodSeq sysLift.T
                (Function.update (G_c cf) l
                  (fun p => A_h (πLift p).1 * gaussCenteredExp gauss (F_S S) (t_S S) (πLift p).2))
                p n) atTop (nhds 0) :=
        ae_all_iff.mpr fun cf => (ae_ball_iff S_idx.countable_toSet).mpr (hae_cS cf)
      filter_upwards [hall] with p hp
      exact tendsto_finset_sum_zero _ fun cf _ =>
        tendsto_finset_sum_zero _ fun S hS => by simpa using (hp cf S hS).const_mul (coeff S)
    -- Pointwise identity for any `(y, ω)` and `n ≥ 1`, using `f' := Function.update f l (a ∘ fst ∘ π)`
    let f' : Fin (k + 1) → Y → ℂ := Function.update f l (fun y => a (π y).1)
    have hf'_bdd : ∀ m y, ‖f' m y‖ ≤ 1 := fun m y => by
      by_cases hm : m = l
      · subst hm; simp [f', ha_bdd]
      · simp [f', Function.update_of_ne hm, hf_bdd m y]
    have hsplit_n : ∀ (p : Y × HaarFiber k d) (n : ℤ), 1 ≤ n →
        iterSeqMulDiff (fun idx => (h idx : ℤ)) (twistedProdSeq sys.T i j A ia ib f p.1) n =
          μ_h * iterSeqMulDiff (fun idx => (h idx : ℤ))
            (twistedProdSeq sys.T i j A ia ib f' p.1) n +
          ∑ cf : (Fin q → Bool) → Fin d, ∑ S ∈ S_idx, coeff S *
            prodSeq sysLift.T
              (Function.update (G_c cf) l
                (fun q_pt => A_h (πLift q_pt).1 * gaussCenteredExp gauss (F_S S) (t_S S) (πLift q_pt).2))
              p n := by
      intro p n hn
      have hpos_all : ∀ η : Fin q → Bool, 1 ≤ n + cubeDot η (fun idx => (h idx : ℤ)) := by
        intro η
        have hdot_nn : 0 ≤ cubeDot η (fun idx => (h idx : ℤ)) :=
          Finset.sum_nonneg fun idx _ => by cases η idx <;> positivity
        omega
      -- Helper expanding `iterSeqMulDiff` of any `twistedProdSeq` via `haarLift_pointwise_split`
      have hexpand_tw : ∀ (gfun : Fin (k + 1) → Y → ℂ),
          iterSeqMulDiff (fun idx => (h idx : ℤ)) (twistedProdSeq sys.T i j A ia ib gfun p.1) n =
          ∑ cf : (Fin q → Bool) → Fin d,
            ∏ m : Fin (k + 1),
              ∏ η : Fin q → Bool, parityConj (cubeWeight η)
                (haarLiftFun i j gfun ia ib (cf η) m
                  (zpowMap (sysLift.T m) (cubeDot η (fun idx => (h idx : ℤ)))
                    (zpowMap (sysLift.T m) n p))) := by
        intro gfun
        unfold iterSeqMulDiff
        have h1 : ∀ η : Fin q → Bool,
            parityConj (cubeWeight η)
              (twistedProdSeq sys.T i j A ia ib gfun p.1
                (n + cubeDot η (fun idx => (h idx : ℤ)))) =
            ∑ c : Fin d, parityConj (cubeWeight η)
              (prodSeq sysLift.T (haarLiftFun i j gfun ia ib c) p
                (n + cubeDot η (fun idx => (h idx : ℤ)))) := by
          intro η
          rw [haarLift_pointwise_split sys i j hij A hA ia ib gfun p]
          unfold parityConj
          split_ifs
          · rfl
          · exact map_sum _ _ _
        simp_rw [h1]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun cf _ => ?_
        have h2 : ∀ η : Fin q → Bool,
            parityConj (cubeWeight η)
              (prodSeq sysLift.T (haarLiftFun i j gfun ia ib (cf η)) p
                (n + cubeDot η (fun idx => (h idx : ℤ)))) =
            ∏ m : Fin (k + 1), parityConj (cubeWeight η)
              (haarLiftFun i j gfun ia ib (cf η) m
                (zpowMap (sysLift.T m) (cubeDot η (fun idx => (h idx : ℤ)))
                  (zpowMap (sysLift.T m) n p))) := by
          intro η
          simp only [prodSeq, hpos_all η, ↓reduceIte, parityConj_prod]
          refine Finset.prod_congr rfl fun m _ => ?_
          rw [add_comm n, zpowMap_add]
        simp_rw [h2]
        exact Finset.prod_comm
      rw [hexpand_tw f, hexpand_tw f', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun cf _ => ?_
      -- Split slot `l` out of `∏ m : Fin (k + 1)`
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      have hrest_eq :
          (∏ m ∈ Finset.univ.erase l, ∏ η : Fin q → Bool, parityConj (cubeWeight η)
            (haarLiftFun i j f' ia ib (cf η) m
              (zpowMap (sysLift.T m) (cubeDot η (fun idx => (h idx : ℤ)))
                (zpowMap (sysLift.T m) n p)))) =
          ∏ m ∈ Finset.univ.erase l, G_c cf m (zpowMap (sysLift.T m) n p) := by
        refine Finset.prod_congr rfl fun m hm => Finset.prod_congr rfl fun η _ => ?_
        have hml : m ≠ l := Finset.ne_of_mem_erase hm
        have hfun_eq : haarLiftFun i j f' ia ib (cf η) m = Flift (cf η) m := by
          ext q_pt; dsimp only [Flift]; unfold haarLiftFun
          split_ifs with hmi hmj
          · simp [f', hil]
          · simp [f', hjl]
          · simp [f', hml]
        rw [hfun_eq]
      have hl_f :
          (∏ η : Fin q → Bool, parityConj (cubeWeight η)
            (haarLiftFun i j f ia ib (cf η) l
              (zpowMap (sysLift.T l) (cubeDot η (fun idx => (h idx : ℤ)))
                (zpowMap (sysLift.T l) n p)))) =
          A_h (πLift (zpowMap (sysLift.T l) n p)).1 *
            B_h (πLift (zpowMap (sysLift.T l) n p)).2 := by
        dsimp only [A_h, B_h]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun η _ => ?_
        have hFl : ∀ q_pt, haarLiftFun i j f ia ib (cf η) l q_pt =
            a (πLift q_pt).1 * gaussCenteredExp gauss F t (πLift q_pt).2 := fun q_pt => by
          simp [haarLiftFun, hil.symm, hjl.symm, hfl, πLift]
        rw [hFl, lift_zpowMap_eq actZ gauss.action (hlift_Lift l)]
        exact parityConj_mul (cubeWeight η) _ _
      have hl_f' :
          (∏ η : Fin q → Bool, parityConj (cubeWeight η)
            (haarLiftFun i j f' ia ib (cf η) l
              (zpowMap (sysLift.T l) (cubeDot η (fun idx => (h idx : ℤ)))
                (zpowMap (sysLift.T l) n p)))) =
          A_h (πLift (zpowMap (sysLift.T l) n p)).1 := by
        dsimp only [A_h]
        refine Finset.prod_congr rfl fun η _ => ?_
        have hFl' : ∀ q_pt, haarLiftFun i j f' ia ib (cf η) l q_pt = a (πLift q_pt).1 := fun q_pt => by
          simp [haarLiftFun, hil.symm, hjl.symm, f', πLift]
        rw [hFl', lift_zpowMap_eq actZ gauss.action (hlift_Lift l)]
      have hS_term : ∀ S ∈ S_idx,
          prodSeq sysLift.T
            (Function.update (G_c cf) l
              (fun q_pt => A_h (πLift q_pt).1 * gaussCenteredExp gauss (F_S S) (t_S S) (πLift q_pt).2))
            p n =
          (A_h (πLift (zpowMap (sysLift.T l) n p)).1 *
              gaussCenteredExp gauss (F_S S) (t_S S) (πLift (zpowMap (sysLift.T l) n p)).2) *
            ∏ m ∈ Finset.univ.erase l, G_c cf m (zpowMap (sysLift.T m) n p) := by
        intro S _
        simp only [prodSeq, hn, ↓reduceIte]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun m hm => ?_
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      rw [hrest_eq, hl_f, hl_f', Finset.sum_congr rfl fun S hS => by rw [hS_term S hS]]
      have hBh : B_h (πLift (zpowMap (sysLift.T l) n p)).2 =
          μ_h + ∑ S ∈ S_idx, coeff S *
            gaussCenteredExp gauss (F_S S) (t_S S) (πLift (zpowMap (sysLift.T l) n p)).2 := by
        have := hdecomp (πLift (zpowMap (sysLift.T l) n p)).2
        dsimp only [μ_h]
        linear_combination this
      rw [hBh, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun S _ => by ring
    -- Project from `μLift = μY.prod (haarFiberMeasure k d)` to `μY` via `Measure.ae_ae_of_ae_prod`
    have hae_proj : ∀ᵐ y ∂μY, ∃ ω : HaarFiber k d,
        Tendsto (fun N : ℕ =>
          ∑ cf : (Fin q → Bool) → Fin d, ∑ S ∈ S_idx, coeff S *
            (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              prodSeq sysLift.T
                (Function.update (G_c cf) l
                  (fun p => A_h (πLift p).1 * gaussCenteredExp gauss (F_S S) (t_S S) (πLift p).2))
                (y, ω) n)) atTop (nhds 0) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hae_lift] with y hy_fiber
      exact hy_fiber.exists
    filter_upwards [hae_proj] with y ⟨ω, hω_lim⟩ ε hε
    have hev_small : ∀ᶠ N : ℕ in atTop,
        dist (∑ cf : (Fin q → Bool) → Fin d, ∑ S ∈ S_idx, coeff S *
            (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              prodSeq sysLift.T
                (Function.update (G_c cf) l
                  (fun p => A_h (πLift p).1 * gaussCenteredExp gauss (F_S S) (t_S S) (πLift p).2))
                (y, ω) n)) 0 < ε :=
      Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hω_lim) ε hε)
    filter_upwards [hev_small, Filter.eventually_ge_atTop 1] with N hN_small hN1
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have havg_eq :
        ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          iterSeqMulDiff (fun idx => (h idx : ℤ))
            (twistedProdSeq sys.T i j A ia ib f y) n =
        μ_h * (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          iterSeqMulDiff (fun idx => (h idx : ℤ))
            (twistedProdSeq sys.T i j A ia ib f' y) n) +
        ∑ cf : (Fin q → Bool) → Fin d, ∑ S ∈ S_idx, coeff S *
          (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            prodSeq sysLift.T
              (Function.update (G_c cf) l
                (fun p => A_h (πLift p).1 * gaussCenteredExp gauss (F_S S) (t_S S) (πLift p).2))
              (y, ω) n) := by
      have hsum_n :
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iterSeqMulDiff (fun idx => (h idx : ℤ))
              (twistedProdSeq sys.T i j A ia ib f y) n =
          μ_h * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iterSeqMulDiff (fun idx => (h idx : ℤ))
              (twistedProdSeq sys.T i j A ia ib f' y) n) +
          ∑ cf : (Fin q → Bool) → Fin d, ∑ S ∈ S_idx, coeff S *
            (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              prodSeq sysLift.T
                (Function.update (G_c cf) l
                  (fun p => A_h (πLift p).1 * gaussCenteredExp gauss (F_S S) (t_S S) (πLift p).2))
                (y, ω) n) := by
        rw [Finset.sum_congr rfl fun n hn => hsplit_n (y, ω) n (Finset.mem_Icc.mp hn).1,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun cf _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
      rw [hsum_n, mul_add]
      congr 1
      · ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun cf _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
    rw [havg_eq]
    have hbase_le :
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          iterSeqMulDiff (fun idx => (h idx : ℤ))
            (twistedProdSeq sys.T i j A ia ib f' y) n‖ ≤ 1 := by
      rw [norm_mul]
      have hc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
      rw [hc]
      calc
        ((1 : ℝ) / (N : ℝ)) *
            ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              iterSeqMulDiff (fun idx => (h idx : ℤ))
                (twistedProdSeq sys.T i j A ia ib f' y) n‖
            ≤ ((1 : ℝ) / (N : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
              gcongr
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
              unfold iterSeqMulDiff
              rw [norm_prod]
              exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
                rw [parityConj_norm]; exact htw_bdd_fn f' hf'_bdd y _
        _ = 1 := by simp [hNposR.ne']
    rw [dist_zero_right] at hN_small
    calc
      ‖μ_h * _ + _‖ ≤ ‖μ_h * _‖ + ‖_‖ := norm_add_le _ _
      _ = ‖μ_h‖ * ‖_‖ + ‖_‖ := by rw [norm_mul]
      _ ≤ ‖μ_h‖ * 1 + ε := add_le_add (mul_le_mul_of_nonneg_left hbase_le (norm_nonneg _)) hN_small.le
      _ = ‖μ_h‖ + ε := by ring
  have hae_all : ∀ᵐ y ∂μY, ∀ (q : ℕ), 1 ≤ q → ∀ (h : Fin q → ℕ), (∀ idx, 1 ≤ h idx) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        ‖((1 : ℂ) / (N : ℂ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iterSeqMulDiff (fun idx => (h idx : ℤ))
              (twistedProdSeq sys.T i j A ia ib f y) n‖ ≤
        ‖∫ x, (∏ η : Fin q → Bool, parityConj (cubeWeight η)
          (gaussCenteredExp gauss F t
            (gauss.action.act (Multiplicative.ofAdd
              (cubeDot η (fun idx => (h idx : ℤ)) • v l)) x))) ∂μX‖ + ε := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 1 ≤ q
    · have : ∀ᵐ y ∂μY, ∀ h : Fin q → ℕ, (∀ idx, 1 ≤ h idx) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            ‖((1 : ℂ) / (N : ℂ)) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                iterSeqMulDiff (fun idx => (h idx : ℤ))
                  (twistedProdSeq sys.T i j A ia ib f y) n‖ ≤
            ‖∫ x, (∏ η : Fin q → Bool, parityConj (cubeWeight η)
              (gaussCenteredExp gauss F t
                (gauss.action.act (Multiplicative.ofAdd
                  (cubeDot η (fun idx => (h idx : ℤ)) • v l)) x))) ∂μX‖ + ε := by
        rw [ae_all_iff]
        intro h
        by_cases hh : ∀ idx, 1 ≤ h idx
        · filter_upwards [hae_qh q hq h hh] with y hy _; exact hy
        · exact ae_of_all _ fun _ h' => (hh h').elim
      filter_upwards [this] with y hy _; exact hy
    · exact ae_of_all _ fun _ hq' => (hq hq').elim
  filter_upwards [hae_all] with y hy w hw
  rcases hw with ⟨s, hs⟩
  have hs1 : 1 ≤ s := hs.1
  have hcond := tendsto_limsup_hkCorrAvg_zero_of_gaussian (q := s + 1) (by omega) hr
    gauss hdecay F t hvl0 (htw_bdd_fn f hf_bdd y) (hy (s + 1) (by omega))
  have hnil := lemma7c_nilsequence hHK (r := s + 1) (by omega)
    (htw_bdd_fn f hf_bdd y) hcond hs
  refine hnil.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  exact (multAvg_eq_Icc_int w (twistedProdSeq sys.T i j A ia ib f y) hN).symm

/-! ### Section 6: Step 4 — `L^1` density of centered Gaussian exponentials on `Z × X` -/

/-- A single term `c * a(z) * e^{i ∑_{p ∈ F} t_p X_p(x)}` (before centering). -/
private structure TrigProdTerm (r : ℕ) (Z : Type*) [MeasurableSpace Z] where
  coeff : ℂ
  a : Z → ℂ
  ha_meas : Measurable a
  ha_bdd : ∀ z, ‖a z‖ ≤ 1
  F : Finset (Fin r → ℤ)
  t : (Fin r → ℤ) → ℝ

/-- A single centered term `c * a(z) * gaussCenteredExp gauss F t x`. -/
private structure CenteredProdTerm (r : ℕ) (Z : Type*) [MeasurableSpace Z] where
  coeff : ℂ
  a : Z → ℂ
  ha_meas : Measurable a
  ha_bdd : ∀ z, ‖a z‖ ≤ 1
  F : Finset (Fin r → ℤ)
  t : (Fin r → ℤ) → ℝ

private noncomputable def evalTrigTerm {r : ℕ} {Z X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] {μX : Measure X} [IsProbabilityMeasure μX] {σ : Measure (Torus r)}
    (gauss : StationaryGaussianAction r X μX σ) (u : TrigProdTerm r Z) (p : Z × X) : ℂ :=
  u.coeff * u.a p.1 * Complex.exp (Complex.I * (gaussLinComb gauss u.F u.t p.2 : ℂ))

private noncomputable def evalCenteredTerm {r : ℕ} {Z X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] {μX : Measure X} [IsProbabilityMeasure μX] {σ : Measure (Torus r)}
    (gauss : StationaryGaussianAction r X μX σ) (u : CenteredProdTerm r Z) (p : Z × X) : ℂ :=
  u.coeff * u.a p.1 * gaussCenteredExp gauss u.F u.t p.2

private lemma measurable_evalTrigTerm {r : ℕ} {Z X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] {μX : Measure X} [IsProbabilityMeasure μX]
    {σ : Measure (Torus r)} (gauss : StationaryGaussianAction r X μX σ) (u : TrigProdTerm r Z) :
    Measurable (evalTrigTerm gauss u) :=
  (measurable_const.mul (u.ha_meas.comp measurable_fst)).mul
    (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_gaussLinComb gauss u.F u.t).comp measurable_snd))))

private lemma measurable_evalCenteredTerm {r : ℕ} {Z X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] {μX : Measure X} [IsProbabilityMeasure μX]
    {σ : Measure (Torus r)} (gauss : StationaryGaussianAction r X μX σ) (u : CenteredProdTerm r Z) :
    Measurable (evalCenteredTerm gauss u) :=
  (measurable_const.mul (u.ha_meas.comp measurable_fst)).mul
    ((measurable_gaussCenteredExp gauss u.F u.t).comp measurable_snd)

private lemma norm_evalTrigTerm_le {r : ℕ} {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {μX : Measure X} [IsProbabilityMeasure μX] {σ : Measure (Torus r)}
    (gauss : StationaryGaussianAction r X μX σ) (u : TrigProdTerm r Z) (p : Z × X) :
    ‖evalTrigTerm gauss u p‖ ≤ ‖u.coeff‖ := by
  unfold evalTrigTerm
  rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (u.ha_bdd p.1)

private lemma norm_evalCenteredTerm_le {r : ℕ} {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {μX : Measure X} [IsProbabilityMeasure μX] {σ : Measure (Torus r)}
    (gauss : StationaryGaussianAction r X μX σ) (u : CenteredProdTerm r Z) (p : Z × X) :
    ‖evalCenteredTerm gauss u p‖ ≤ ‖u.coeff‖ := by
  unfold evalCenteredTerm
  rw [norm_mul, norm_mul]
  have h1 := u.ha_bdd p.1
  have h2 := norm_gaussCenteredExp_le_one gauss u.F u.t p.2
  have h12 : ‖u.a p.1‖ * ‖gaussCenteredExp gauss u.F u.t p.2‖ ≤ 1 := by
    nlinarith [norm_nonneg (u.a p.1), norm_nonneg (gaussCenteredExp gauss u.F u.t p.2)]
  calc
    ‖u.coeff‖ * ‖u.a p.1‖ * ‖gaussCenteredExp gauss u.F u.t p.2‖
        = ‖u.coeff‖ * (‖u.a p.1‖ * ‖gaussCenteredExp gauss u.F u.t p.2‖) := by ring
    _ ≤ ‖u.coeff‖ * 1 := mul_le_mul_of_nonneg_left h12 (norm_nonneg _)
    _ = ‖u.coeff‖ := mul_one _

/-- Any finite-dimensional Borel probability measure `ρ` on `F → ℝ` admits `L^1`-approximation of
every compactly supported continuous `φ` by a finite real trigonometric polynomial. -/
private lemma exists_trigPoly_l1_approx_of_hasCompactSupport
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ]
    {φ : (ι → ℝ) → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (ℂ × (ι → ℝ))),
      ∫ u, ‖φ u - (L.map fun p => p.1 * Complex.exp (Complex.I * ((∑ i : ι, p.2 i * u i : ℝ) : ℂ))).sum‖ ∂ρ < ε := by
  classical
  -- Step 1: Uniform bound `M` on `φ` and radius `R₀` containing `tsupport φ`
  obtain ⟨M₀, hM₀⟩ := hφ_supp.exists_bound_of_continuousOn hφ_cont.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := by positivity
  have hφ_le : ∀ u, ‖φ u‖ ≤ M := fun u => by
    by_cases hu : u ∈ tsupport φ
    · exact (hM₀ u hu).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hu, norm_zero]; exact hM_pos.le
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isBounded.subset_closedBall (0 : ι → ℝ)
  -- Step 2: Choose `R > max R₀ 1` so `ρ.real (([-2R, 2R]^ι)ᶜ) < ε / (4 * (M + 1))`
  let cube : ℕ → Set (ι → ℝ) := fun n => Set.pi Set.univ fun _ : ι => Set.Ioc (-(2 * (n : ℝ))) (2 * (n : ℝ))
  have hcube_mono : Monotone cube := by
    intro a b hab u hu i _
    have hi := hu i (Set.mem_univ i)
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hcube_union : (⋃ n : ℕ, cube n) = Set.univ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hex : ∃ n : ℕ, ∀ i : ι, |u i| < (n : ℝ) := by
      obtain ⟨n, hn⟩ := exists_nat_gt (∑ i : ι, |u i|)
      refine ⟨n, fun i => lt_of_le_of_lt ?_ hn⟩
      exact Finset.single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    obtain ⟨n, hn⟩ := hex
    refine ⟨n, fun i _ => ?_⟩
    have hi := abs_lt.mp (hn i)
    exact ⟨by linarith, by linarith⟩
  have hmeas_tendsto : Tendsto (fun n : ℕ => ρ (cube n)) atTop (nhds (ρ Set.univ)) := by
    rw [← hcube_union]
    exact tendsto_measure_iUnion_atTop hcube_mono
  have hreal_tendsto : Tendsto (fun n : ℕ => ρ.real (cube n)ᶜ) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ρ.real (cube n)) atTop (nhds 1) := by
      have := (ENNReal.continuousAt_toReal (measure_ne_top ρ Set.univ)).tendsto.comp hmeas_tendsto
      simpa [Function.comp_def, measureReal_def] using this
    have h2 : ∀ n : ℕ, ρ.real (cube n)ᶜ = 1 - ρ.real (cube n) := by
      intro n
      have hcm : MeasurableSet (cube n) :=
        MeasurableSet.univ_pi fun _ => measurableSet_Ioc
      rw [measureReal_compl hcm, probReal_univ]
    simp_rw [h2]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  obtain ⟨N_R, hNR⟩ := (Metric.tendsto_atTop.mp hreal_tendsto) (ε / (4 * (M + 1))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max R₀ 1)
  let N_pick : ℕ := max N_R N₀
  let R : ℝ := (N_pick : ℝ)
  have hN0_le_R : (N₀ : ℝ) ≤ R := by dsimp only [R, N_pick]; exact_mod_cast le_max_right N_R N₀
  have hR_gt_R0 : R₀ < R := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN₀ hN0_le_R)
  have hR_gt1 : 1 < R := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₀ hN0_le_R)
  have hR_pos : 0 < R := by linarith
  have htail : ρ.real (cube N_pick)ᶜ < ε / (4 * (M + 1)) := by
    have h := hNR N_pick (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    exact h
  -- Step 3: Periodize `φ` onto `UnitAddTorus ι = ι → AddCircle (1 : ℝ)`
  let liftCoord : UnitAddCircle → ℝ := fun θ =>
    4 * R * ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) θ).1)
  let ψ_fun : UnitAddTorus ι → ℂ := fun θ => φ (fun i => liftCoord (θ i))
  -- Prove `ψ_fun` is continuous using the open quotient map `q : (ι → ℝ) → UnitAddTorus ι`
  let q : (ι → ℝ) → UnitAddTorus ι := fun x i => (x i : UnitAddCircle)
  have hq_cont : Continuous q := continuous_pi fun i =>
    QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hq_surj : Function.Surjective q := fun θ =>
    ⟨fun i => (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (θ i)).1,
      funext fun i => AddCircle.coe_equivIoc⟩
  have hq_open : IsOpenMap q := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hxU, rfl⟩
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, V, hV, hsub⟩ := hU x hxU
    refine Filter.mem_of_superset
      (IsOpen.mem_nhds (isOpen_set_pi I.finite_toSet fun i hi =>
        QuotientAddGroup.isOpenMap_coe _ (hV i hi).1)
        (fun i hi => ⟨x i, (hV i hi).2, rfl⟩)) ?_
    intro θ hθ
    have hex : ∀ i : ι, ∃ r : ℝ, (i ∈ I → r ∈ V i) ∧ (r : UnitAddCircle) = θ i := by
      intro i
      by_cases hi : i ∈ I
      · rcases hθ i hi with ⟨r, hrV, hrθ⟩
        exact ⟨r, fun _ => hrV, hrθ⟩
      · exact ⟨(AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (θ i)).1,
          fun h => (hi h).elim, AddCircle.coe_equivIoc⟩
    choose r hrV hrθ using hex
    refine ⟨r, hsub fun i hi => hrV i hi, funext hrθ⟩
  have hq_quot : Topology.IsQuotientMap q := hq_open.isQuotientMap hq_cont hq_surj
  have hψ_comp_cont : Continuous (ψ_fun ∘ q) := by
    rw [continuous_iff_continuousAt]
    intro x
    let y : ι → ℝ := fun i => (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (x i : UnitAddCircle)).1
    have hy_mem : ∀ i, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := fun i =>
      (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (x i : UnitAddCircle)).2
    have hdiff_int : ∀ i, ∃ k : ℤ, x i - y i = (k : ℝ) := by
      intro i
      have hcoe : ((y i : ℝ) : UnitAddCircle) = (x i : UnitAddCircle) := AddCircle.coe_equivIoc
      rw [QuotientAddGroup.eq] at hcoe
      rcases AddSubgroup.mem_zmultiples_iff.mp hcoe with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      linarith
    choose k hk using hdiff_int
    by_cases hall : ∀ i : ι, y i < 1 / 2
    · -- Case 1: every `y i ∈ (-1/2, 1/2)`, so `equivIoc` is locally `x' i - k i`
      have hδ_pos : ∀ i : ι, 0 < min (1 / 2 - y i) (y i + 1 / 2) := fun i =>
        lt_min (by linarith [hall i]) (by linarith [(hy_mem i).1])
      let U : Set (ι → ℝ) := Set.pi Set.univ fun i =>
        Set.Ioo (x i - min (1 / 2 - y i) (y i + 1 / 2)) (x i + min (1 / 2 - y i) (y i + 1 / 2))
      have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo
      have hxU : x ∈ U := fun i _ => ⟨by linarith [hδ_pos i], by linarith [hδ_pos i]⟩
      have hEq_on : ∀ x' ∈ U, (ψ_fun ∘ q) x' = φ (fun i => 4 * R * (x' i - (k i : ℝ))) := by
        intro x' hx'
        dsimp only [Function.comp_apply, ψ_fun, q, liftCoord]
        congr 1; funext i; congr 1
        have hxi := hx' i (Set.mem_univ i)
        have hmem_ioc : x' i - (k i : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
          have h1 : x' i - (k i : ℝ) = y i + (x' i - x i) := by linarith [hk i]
          have hmin1 := min_le_left (1 / 2 - y i) (y i + 1 / 2)
          have hmin2 := min_le_right (1 / 2 - y i) (y i + 1 / 2)
          exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
        have hcoe : ((x' i : ℝ) : UnitAddCircle) = ((x' i - (k i : ℝ) : ℝ) : UnitAddCircle) := by
          rw [QuotientAddGroup.eq]
          refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-k i, ?_⟩
          simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; ring
        rw [hcoe, AddCircle.equivIoc_coe_eq hmem_ioc]
      have hcont_loc : Continuous (fun x' : ι → ℝ => φ (fun i => 4 * R * (x' i - (k i : ℝ)))) :=
        hφ_cont.comp (continuous_pi fun i => continuous_const.mul
          ((continuous_apply i).sub continuous_const))
      exact hcont_loc.continuousAt.congr (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) fun x' hx' =>
        (hEq_on x' hx').symm)
    · -- Case 2: some `y i₀ = 1/2`, so `ψ_fun ∘ q` vanishes identically on a neighborhood of `x`
      push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have hy0 : y i₀ = 1 / 2 := le_antisymm (by linarith [(hy_mem i₀).2]) hi₀
      let U : Set (ι → ℝ) := {x' | |x' i₀ - x i₀| < 1 / 8}
      have hU_open : IsOpen U := isOpen_lt
        (((continuous_apply i₀).sub continuous_const).abs) continuous_const
      have hxU : x ∈ U := by simp [U]
      have hzero_on : ∀ x' ∈ U, (ψ_fun ∘ q) x' = 0 := by
        intro x' hx'
        dsimp only [Function.comp_apply, ψ_fun, q, liftCoord]
        have hmem_abs : 1 / 4 < |(AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (x' i₀ : UnitAddCircle)).1| := by
          have hdiff : |x' i₀ - (k i₀ : ℝ) - 1 / 2| < 1 / 8 := by
            have : x' i₀ - (k i₀ : ℝ) - 1 / 2 = x' i₀ - x i₀ := by linarith [hk i₀, hy0]
            rw [this]; exact hx'
          have hbd := abs_lt.mp hdiff
          by_cases hle : x' i₀ - (k i₀ : ℝ) ≤ 1 / 2
          · have hmem : x' i₀ - (k i₀ : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
              ⟨by linarith, by linarith⟩
            have hcoe : ((x' i₀ : ℝ) : UnitAddCircle) = ((x' i₀ - (k i₀ : ℝ) : ℝ) : UnitAddCircle) := by
              rw [QuotientAddGroup.eq]
              refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-k i₀, ?_⟩
              simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; ring
            rw [hcoe, AddCircle.equivIoc_coe_eq hmem]
            rw [abs_of_pos (by linarith)]; linarith
          · push Not at hle
            have hmem : x' i₀ - ((k i₀ + 1 : ℤ) : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
              push_cast; exact ⟨by linarith, by linarith⟩
            have hcoe : ((x' i₀ : ℝ) : UnitAddCircle) =
                ((x' i₀ - ((k i₀ + 1 : ℤ) : ℝ) : ℝ) : UnitAddCircle) := by
              rw [QuotientAddGroup.eq]
              refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-(k i₀ + 1), ?_⟩
              simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_add, Int.cast_one]; ring
            rw [hcoe, AddCircle.equivIoc_coe_eq hmem]
            push_cast
            rw [abs_of_neg (by linarith)]; linarith
        have hnot_supp : (fun i => liftCoord (x' i : UnitAddCircle)) ∉ tsupport φ := by
          intro hmem
          have hball := hR₀ hmem
          rw [Metric.mem_closedBall, dist_zero_right] at hball
          have hle_R0 : ‖liftCoord (x' i₀ : UnitAddCircle)‖ ≤ R₀ :=
            (norm_le_pi_norm (fun i => liftCoord (x' i : UnitAddCircle)) i₀).trans hball
          dsimp only [liftCoord] at hle_R0
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * R)] at hle_R0
          nlinarith
        exact image_eq_zero_of_notMem_tsupport hnot_supp
      exact continuousAt_const.congr (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) fun x' hx' =>
        (hzero_on x' hx').symm)
  let ψ : C(UnitAddTorus ι, ℂ) := ⟨ψ_fun, hq_quot.continuous_iff.mpr hψ_comp_cont⟩
  -- Step 4: Approximate `ψ` uniformly on `UnitAddTorus ι` by a finite linear combination of `mFourier`
  have hdense := UnitAddTorus.span_mFourier_closure_eq_top (d := ι)
  have hmem_clos : ψ ∈ closure ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))) :
      Submodule ℂ C(UnitAddTorus ι, ℂ)) : Set C(UnitAddTorus ι, ℂ)) := by
    change ψ ∈ ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι)))).topologicalClosure :
      Set C(UnitAddTorus ι, ℂ))
    rw [hdense]; exact Set.mem_univ _
  let δ : ℝ := min (ε / 4) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  obtain ⟨P, hP_span, hP_dist⟩ := Metric.mem_closure_iff.mp hmem_clos δ hδ_pos
  change P ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))) at hP_span
  -- Extract finite linear combination from `P ∈ Submodule.span ℂ (Set.range mFourier)`
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  rcases hP_span with ⟨c, hc⟩
  let L : List (ℂ × (ι → ℝ)) :=
    c.support.toList.map fun n => (c n, fun i => Real.pi * (n i : ℝ) / (2 * R))
  refine ⟨L, ?_⟩
  let P_pull : (ι → ℝ) → ℂ := fun u => P (fun i => ((u i / (4 * R) : ℝ) : UnitAddCircle))
  have hL_eq : ∀ u : ι → ℝ,
      (L.map fun p => p.1 * Complex.exp (Complex.I * ((∑ i : ι, p.2 i * u i : ℝ) : ℂ))).sum =
        P_pull u := by
    intro u
    dsimp only [L, P_pull]
    rw [List.map_map, ← hc]
    simp only [Finsupp.sum, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [list_map_toList_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [Function.comp_apply]
    congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply,
      Complex.ofReal_one, div_one]
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
    field_simp
    ring
  simp_rw [hL_eq]
  -- Step 5: Split `∫ ‖φ - P_pull‖ dρ` into `cube N_pick` and `(cube N_pick)ᶜ`
  have hcube_meas : MeasurableSet (cube N_pick) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hP_pull_cont : Continuous P_pull := by
    dsimp only [P_pull]
    refine P.continuous.comp (continuous_pi fun i => ?_)
    have hdiv : Continuous (fun u : ι → ℝ => u i / (4 * R)) :=
      (continuous_apply i).div continuous_const fun _ => by positivity
    exact QuotientAddGroup.continuous_mk.comp hdiv
  have hP_bdd : ∀ u : ι → ℝ, ‖P_pull u‖ ≤ M + 1 := by
    intro u
    let θ : UnitAddTorus ι := fun i => ((u i / (4 * R) : ℝ) : UnitAddCircle)
    have hdist_u : ‖P θ - ψ θ‖ < δ := by
      have h1 : ‖P - ψ‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hP_dist
      exact lt_of_le_of_lt ((P - ψ).norm_coe_le_norm θ) h1
    have hψ_u : ‖ψ θ‖ ≤ M := hφ_le _
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hsplit : P θ = (P θ - ψ θ) + ψ θ := by ring
    change ‖P θ‖ ≤ M + 1
    rw [hsplit]
    calc
      ‖(P θ - ψ θ) + ψ θ‖ ≤ ‖P θ - ψ θ‖ + ‖ψ θ‖ := norm_add_le _ _
      _ ≤ δ + M := add_le_add hdist_u.le hψ_u
      _ ≤ M + 1 := by linarith
  have hint_diff : Integrable (fun u => ‖φ u - P_pull u‖) ρ :=
    Integrable.of_bound (hφ_cont.sub hP_pull_cont).norm.aestronglyMeasurable (2 * M + 1)
      (ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖φ u - P_pull u‖ ≤ ‖φ u‖ + ‖P_pull u‖ := norm_sub_le _ _
          _ ≤ M + (M + 1) := add_le_add (hφ_le u) (hP_bdd u)
          _ = 2 * M + 1 := by ring)
  rw [← integral_add_compl hcube_meas hint_diff]
  -- On `cube N_pick`, `ψ (u / 4R) = φ u`, so `‖φ u - P_pull u‖ ≤ δ ≤ ε / 4`
  have hon_cube : ∫ u in cube N_pick, ‖φ u - P_pull u‖ ∂ρ ≤ ε / 4 := by
    calc
      ∫ u in cube N_pick, ‖φ u - P_pull u‖ ∂ρ
          ≤ ∫ _u in cube N_pick, (ε / 4 : ℝ) ∂ρ := by
            refine setIntegral_mono_on hint_diff.integrableOn (integrable_const _).integrableOn
              hcube_meas fun u hu => ?_
            have hψ_eq : ψ (fun i => ((u i / (4 * R) : ℝ) : UnitAddCircle)) = φ u := by
              dsimp only [ψ, ContinuousMap.coe_mk, ψ_fun, liftCoord]
              congr 1; funext i
              have hi := hu i (Set.mem_univ i)
              have hmem : u i / (4 * R) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
                refine ⟨?_, ?_⟩
                · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * R)]
                  dsimp only [R]; linarith [hi.1]
                · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * R)]
                  dsimp only [R]; linarith [hi.2]
              rw [AddCircle.equivIoc_coe_eq hmem]
              field_simp
            have h1 : ‖P - ψ‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hP_dist
            have h2 := ((P - ψ).norm_coe_le_norm
              (fun i => ((u i / (4 * R) : ℝ) : UnitAddCircle))).trans h1.le
            dsimp only [P_pull]
            rw [norm_sub_rev, ← hψ_eq]
            exact h2.trans (min_le_left _ _)
      _ = ρ.real (cube N_pick) * (ε / 4) := by simp [Measure.real]
      _ ≤ 1 * (ε / 4) := by
            gcongr
            rw [← probReal_univ (μ := ρ)]
            exact measureReal_mono (Set.subset_univ _)
      _ = ε / 4 := one_mul _
  -- Off `cube N_pick`, `‖φ u - P_pull u‖ ≤ 2 * (M + 1)`
  have hoff_cube : ∫ u in (cube N_pick)ᶜ, ‖φ u - P_pull u‖ ∂ρ < ε / 2 := by
    calc
      ∫ u in (cube N_pick)ᶜ, ‖φ u - P_pull u‖ ∂ρ
          ≤ ∫ _u in (cube N_pick)ᶜ, (2 * (M + 1)) ∂ρ := by
            refine setIntegral_mono_on hint_diff.integrableOn (integrable_const _).integrableOn
              hcube_meas.compl fun u _ => ?_
            calc ‖φ u - P_pull u‖ ≤ ‖φ u‖ + ‖P_pull u‖ := norm_sub_le _ _
              _ ≤ M + (M + 1) := add_le_add (hφ_le u) (hP_bdd u)
              _ ≤ 2 * (M + 1) := by linarith
      _ = ρ.real (cube N_pick)ᶜ * (2 * (M + 1)) := by simp [Measure.real]
      _ < (ε / (4 * (M + 1))) * (2 * (M + 1)) :=
            mul_lt_mul_of_pos_right htail (by positivity)
      _ = ε / 2 := by field_simp; ring
  linarith

/-- Every measurable set `E ⊆ Z × X` has its indicator `1_E` in the `L^1(ν × μX)`-closure of
finite sums of `TrigProdTerm`. -/
private lemma exists_trigSum_l1_approx_indicator {r : ℕ} {Z X : Type*}
    [mZ : MeasurableSpace Z] [mX : MeasurableSpace X]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μX : Measure X} [IsProbabilityMeasure μX]
    {σ : Measure (Torus r)} (gauss : StationaryGaussianAction r X μX σ)
    {E : Set (Z × X)} (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (TrigProdTerm r Z),
      ∫ p, ‖E.indicator (fun _ => (1 : ℂ)) p - (L.map (evalTrigTerm gauss · p)).sum‖
        ∂(ν.prod μX) < ε := by
  classical
  -- Cylinder rectangles form a π-system generating `mZ.prod mX`
  let C : Set (Set (Z × X)) :=
    { S | ∃ (A : Set Z) (_ : MeasurableSet A) (F : Finset (Fin r → ℤ))
      (B : Set (F → ℝ)) (_ : MeasurableSet B),
      S = A ×ˢ ((fun x (p : F) => gauss.coord p.1 x) ⁻¹' B) }
  have hC_pi : IsPiSystem C := by
    rintro S₁ ⟨A₁, hA₁, F₁, B₁, hB₁, rfl⟩ S₂ ⟨A₂, hA₂, F₂, B₂, hB₂, rfl⟩ _
    refine ⟨A₁ ∩ A₂, hA₁.inter hA₂, F₁ ∪ F₂,
      ((fun u : (F₁ ∪ F₂ : Finset _) → ℝ => fun p : F₁ => u ⟨p.1, Finset.mem_union_left F₂ p.2⟩) ⁻¹' B₁) ∩
      ((fun u : (F₁ ∪ F₂ : Finset _) → ℝ => fun p : F₂ => u ⟨p.1, Finset.mem_union_right F₁ p.2⟩) ⁻¹' B₂),
      ((measurable_pi_iff.mpr fun p => measurable_pi_apply _) hB₁).inter
        ((measurable_pi_iff.mpr fun p => measurable_pi_apply _) hB₂), ?_⟩
    ext ⟨z, x⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage]
    tauto
  have hC_gen : mZ.prod mX = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ ?_
    · rw [MeasurableSpace.prod, sup_le_iff]
      constructor
      · intro S hS
        rcases hS with ⟨A, hA, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ?_
        refine ⟨A, hA, ∅, Set.univ, MeasurableSet.univ, ?_⟩
        ext ⟨z, x⟩; simp
      · rw [← gauss.generates, MeasurableSpace.comap_iSup]
        refine iSup_le fun v => ?_
        intro S hS
        rcases hS with ⟨T, hT, rfl⟩
        rcases hT with ⟨U, hU, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ?_
        refine ⟨Set.univ, MeasurableSet.univ, {v},
          (fun u : ({v} : Finset _) → ℝ => u ⟨v, Finset.mem_singleton_self v⟩) ⁻¹' U,
          hU.preimage (measurable_pi_apply _), ?_⟩
        ext ⟨z, x⟩; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro S ⟨A, hA, F, B, hB, rfl⟩
      exact hA.prod ((measurable_pi_iff.mpr fun p : F => gauss.coord_meas p.1) hB)
  -- Apply `MeasurableSpace.induction_on_inter` (π-λ theorem)
  let P : ∀ S : Set (Z × X), MeasurableSet S → Prop := fun S _ =>
    ∀ ε : ℝ, 0 < ε → ∃ L : List (TrigProdTerm r Z),
      ∫ p, ‖S.indicator (fun _ => (1 : ℂ)) p - (L.map (evalTrigTerm gauss · p)).sum‖
        ∂(ν.prod μX) < ε
  suffices hP : P E hE from hP ε hε
  refine MeasurableSpace.induction_on_inter hC_gen hC_pi ?_ ?_ ?_ ?_ E hE
  · -- Empty set
    intro ε hε
    exact ⟨[], by simpa using hε⟩
  · -- Cylinder rectangle `A ×ˢ coord_F ⁻¹' B`
    rintro _ ⟨A, hA, F, B, hB, rfl⟩ ε hε
    let coordF : X → (F → ℝ) := fun x p => gauss.coord p.1 x
    have hcoordF_meas : Measurable coordF := measurable_pi_iff.mpr fun p => gauss.coord_meas p.1
    let ρ : Measure (F → ℝ) := μX.map coordF
    have : IsProbabilityMeasure ρ :=
      ⟨by rw [Measure.map_apply hcoordF_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hB_int : Integrable (B.indicator (fun _ => (1 : ℂ))) ρ :=
      (integrable_const (1 : ℂ)).indicator hB
    obtain ⟨φ, hφ_supp, hφ_l1, hφ_cont, _⟩ :=
      hB_int.exists_hasCompactSupport_integral_sub_le (ε := ε / 2) (by linarith)
    obtain ⟨L₀, hL₀⟩ := exists_trigPoly_l1_approx_of_hasCompactSupport ρ hφ_cont hφ_supp
      (ε := ε / 2) (by linarith)
    let L : List (TrigProdTerm r Z) := L₀.map fun p =>
      { coeff := p.1
        a := A.indicator (fun _ => (1 : ℂ))
        ha_meas := measurable_const.indicator hA
        ha_bdd := fun z => by by_cases hz : z ∈ A <;> simp [hz]
        F := F
        t := fun qv => if hq : qv ∈ F then p.2 ⟨qv, hq⟩ else 0 }
    refine ⟨L, ?_⟩
    let poly : (F → ℝ) → ℂ := fun u =>
      (L₀.map fun p => p.1 * Complex.exp (Complex.I * ((∑ i : F, p.2 i * u i : ℝ) : ℂ))).sum
    have hL_eq : ∀ p : Z × X,
        (L.map (evalTrigTerm gauss · p)).sum = A.indicator (fun _ => (1 : ℂ)) p.1 * poly (coordF p.2) := by
      intro p
      dsimp only [L, poly]
      rw [List.map_map]
      have hmap : List.map
          ((fun u => evalTrigTerm gauss u p) ∘ fun q =>
            { coeff := q.1, a := A.indicator (fun _ => (1 : ℂ)),
              ha_meas := measurable_const.indicator hA,
              ha_bdd := fun z => by by_cases hz : z ∈ A <;> simp [hz],
              F := F, t := fun qv => if hq : qv ∈ F then q.2 ⟨qv, hq⟩ else 0 }) L₀ =
          List.map (fun q => A.indicator (fun _ => (1 : ℂ)) p.1 *
            (q.1 * Complex.exp (Complex.I * ((∑ i : F, q.2 i * coordF p.2 i : ℝ) : ℂ)))) L₀ := by
        refine List.map_congr_left fun q _ => ?_
        dsimp only [Function.comp_apply, evalTrigTerm, gaussLinComb, coordF]
        have hsum : ∑ qv ∈ F, (if hq : qv ∈ F then q.2 ⟨qv, hq⟩ else 0) * gauss.coord qv p.2 =
            ∑ i : F, q.2 i * gauss.coord i.1 p.2 := by
          rw [← Finset.sum_attach F]
          refine Finset.sum_congr rfl fun i _ => by simp [i.2]
        rw [hsum]; ring
      rw [hmap, List.sum_map_mul_left]
    simp_rw [hL_eq]
    have hdiff_le : ∀ p : Z × X,
        ‖(A ×ˢ (coordF ⁻¹' B)).indicator (fun _ => (1 : ℂ)) p -
          A.indicator (fun _ => (1 : ℂ)) p.1 * poly (coordF p.2)‖ ≤
        ‖B.indicator (fun _ => (1 : ℂ)) (coordF p.2) - poly (coordF p.2)‖ := by
      intro p
      by_cases hz : p.1 ∈ A
      · by_cases hx : coordF p.2 ∈ B
        · simp [Set.indicator_of_mem, Set.mem_prod, hz, hx]
        · simp [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_prod, hz, hx]
      · simp [Set.indicator_of_notMem, Set.mem_prod, hz]
    have hpoly_cont : Continuous poly := by
      dsimp only [poly]
      have : ∀ l : List (ℂ × (F → ℝ)),
          Continuous (fun u : F → ℝ =>
            (l.map fun p => p.1 * Complex.exp (Complex.I * ((∑ i : F, p.2 i * u i : ℝ) : ℂ))).sum) := by
        intro l
        induction l with
        | nil => simpa using continuous_const
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          refine Continuous.add ?_ ih
          fun_prop
      exact this L₀
    have hpoly_bdd : ∃ C : ℝ, ∀ u, ‖poly u‖ ≤ C := by
      refine ⟨(L₀.map fun p => ‖p.1‖).sum, fun u => ?_⟩
      dsimp only [poly]
      have : ∀ l : List (ℂ × (F → ℝ)),
          ‖(l.map fun p => p.1 * Complex.exp (Complex.I * ((∑ i : F, p.2 i * u i : ℝ) : ℂ))).sum‖ ≤
            (l.map fun p => ‖p.1‖).sum := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          refine (norm_add_le _ _).trans (add_le_add ?_ ih)
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact this L₀
    rcases hpoly_bdd with ⟨C_poly, hC_poly⟩
    have hint_rhs_rho : Integrable (fun u => ‖B.indicator (fun _ => (1 : ℂ)) u - poly u‖) ρ :=
      Integrable.of_bound
        ((measurable_const.indicator hB).sub hpoly_cont.measurable).norm.aestronglyMeasurable
        (1 + max C_poly 0) (ae_of_all _ fun u => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖B.indicator (fun _ => (1 : ℂ)) u - poly u‖
              ≤ ‖B.indicator (fun _ => (1 : ℂ)) u‖ + ‖poly u‖ := norm_sub_le _ _
            _ ≤ 1 + max C_poly 0 := add_le_add (by by_cases hu : u ∈ B <;> simp [hu])
                ((hC_poly u).trans (le_max_left _ _)))
    have hint_rhs_X : Integrable (fun x => ‖B.indicator (fun _ => (1 : ℂ)) (coordF x) - poly (coordF x)‖) μX :=
      hint_rhs_rho.comp_measurable hcoordF_meas
    have hint_rhs_prod : Integrable (fun p : Z × X =>
        ‖B.indicator (fun _ => (1 : ℂ)) (coordF p.2) - poly (coordF p.2)‖) (ν.prod μX) :=
      hint_rhs_X.comp_snd ν
    have hstep_prod :
        ∫ p : Z × X, ‖(A ×ˢ (coordF ⁻¹' B)).indicator (fun _ => (1 : ℂ)) p -
            A.indicator (fun _ => (1 : ℂ)) p.1 * poly (coordF p.2)‖ ∂(ν.prod μX) ≤
        ∫ u, ‖B.indicator (fun _ => (1 : ℂ)) u - poly u‖ ∂ρ := by
      calc
        ∫ p : Z × X, ‖(A ×ˢ (coordF ⁻¹' B)).indicator (fun _ => (1 : ℂ)) p -
            A.indicator (fun _ => (1 : ℂ)) p.1 * poly (coordF p.2)‖ ∂(ν.prod μX)
            ≤ ∫ p : Z × X, ‖B.indicator (fun _ => (1 : ℂ)) (coordF p.2) - poly (coordF p.2)‖
                ∂(ν.prod μX) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint_rhs_prod
                (ae_of_all _ hdiff_le)
        _ = ∫ x, ‖B.indicator (fun _ => (1 : ℂ)) (coordF x) - poly (coordF x)‖ ∂μX := by
              rw [integral_prod _ hint_rhs_prod]
              simp only [integral_const, probReal_univ, one_smul]
        _ = ∫ u, ‖B.indicator (fun _ => (1 : ℂ)) u - poly u‖ ∂ρ :=
              (integral_map hcoordF_meas.aemeasurable
                (((measurable_const.indicator hB).sub hpoly_cont.measurable).norm.aestronglyMeasurable)).symm
    have htri : ∫ u, ‖B.indicator (fun _ => (1 : ℂ)) u - poly u‖ ∂ρ ≤
        (∫ u, ‖B.indicator (fun _ => (1 : ℂ)) u - φ u‖ ∂ρ) + (∫ u, ‖φ u - poly u‖ ∂ρ) := by
      have hint1 : Integrable (fun u => ‖B.indicator (fun _ => (1 : ℂ)) u - φ u‖) ρ :=
        (hB_int.sub (hφ_cont.integrable_of_hasCompactSupport hφ_supp)).norm
      have hint2 : Integrable (fun u => ‖φ u - poly u‖) ρ :=
        ((hφ_cont.integrable_of_hasCompactSupport hφ_supp).sub
          (Integrable.of_bound hpoly_cont.measurable.aestronglyMeasurable (max C_poly 0)
            (ae_of_all _ fun u => (hC_poly u).trans (le_max_left _ _)))).norm
      rw [← integral_add hint1 hint2]
      refine integral_mono hint_rhs_rho (hint1.add hint2) fun u => ?_
      have : B.indicator (fun _ => (1 : ℂ)) u - poly u =
          (B.indicator (fun _ => (1 : ℂ)) u - φ u) + (φ u - poly u) := by ring
      rw [this]
      exact norm_add_le _ _
    linarith
  · -- Complements: `1_{Sᶜ} = 1 - 1_S`
    intro S hS ih ε hε
    obtain ⟨L, hL⟩ := ih ε hε
    let oneTerm : TrigProdTerm r Z :=
      { coeff := 1, a := fun _ => 1, ha_meas := measurable_const,
        ha_bdd := fun _ => by simp, F := ∅, t := fun _ => 0 }
    let negL : List (TrigProdTerm r Z) := L.map fun u =>
      { coeff := -u.coeff, a := u.a, ha_meas := u.ha_meas, ha_bdd := u.ha_bdd, F := u.F, t := u.t }
    refine ⟨oneTerm :: negL, ?_⟩
    have heq : ∀ p : Z × X,
        Sᶜ.indicator (fun _ => (1 : ℂ)) p - ((oneTerm :: negL).map (evalTrigTerm gauss · p)).sum =
        -(S.indicator (fun _ => (1 : ℂ)) p - (L.map (evalTrigTerm gauss · p)).sum) := by
      intro p
      have h1 : evalTrigTerm gauss oneTerm p = 1 := by
        simp [evalTrigTerm, oneTerm, gaussLinComb]
      have hneg : (negL.map (evalTrigTerm gauss · p)).sum = -(L.map (evalTrigTerm gauss · p)).sum := by
        dsimp only [negL]
        rw [List.map_map]
        have : ∀ l : List (TrigProdTerm r Z),
            (l.map fun u => evalTrigTerm gauss
              { coeff := -u.coeff, a := u.a, ha_meas := u.ha_meas, ha_bdd := u.ha_bdd,
                F := u.F, t := u.t } p).sum = -(l.map (evalTrigTerm gauss · p)).sum := by
          intro l
          induction l with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            have : evalTrigTerm gauss
                { coeff := -hd.coeff, a := hd.a, ha_meas := hd.ha_meas, ha_bdd := hd.ha_bdd,
                  F := hd.F, t := hd.t } p = -evalTrigTerm gauss hd p := by
              simp [evalTrigTerm]
            rw [this]; ring
        exact this L
      simp only [List.map_cons, List.sum_cons, h1, hneg]
      by_cases hp : p ∈ S
      · simp [hp]; ring
      · simp [hp]
    simp_rw [heq, norm_neg]
    exact hL
  · -- Pairwise disjoint countable union `⋃ n, f n`
    intro f hdisj hf ih ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (ν.prod μX).real (⋃ n ≥ N, f n) < ε / 2 := by
      have hmono : Antitone (fun N : ℕ => ⋃ n ≥ N, f n) := by
        intro a b hab x hx
        simp only [Set.mem_iUnion] at hx ⊢
        rcases hx with ⟨n, hn, hxn⟩
        exact ⟨n, le_trans hab hn, hxn⟩
      have hinter : (⋂ N : ℕ, ⋃ n ≥ N, f n) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_forall]
        by_contra hall
        push Not at hall
        obtain ⟨n₁, _, hx1⟩ := hall 0
        obtain ⟨n₂, hn2, hx2⟩ := hall (n₁ + 1)
        exact Set.disjoint_left.mp (hdisj (by omega : n₁ ≠ n₂)) hx1 hx2
      have hmeas_tend : Tendsto (fun N : ℕ => (ν.prod μX) (⋃ n ≥ N, f n)) atTop
          (nhds ((ν.prod μX) (⋂ N : ℕ, ⋃ n ≥ N, f n))) :=
        tendsto_measure_iInter_atTop (μ := ν.prod μX)
          (fun N => (MeasurableSet.biUnion (Set.to_countable _) fun n _ => hf n).nullMeasurableSet)
          hmono ⟨0, measure_ne_top (ν.prod μX) _⟩
      rw [hinter, measure_empty] at hmeas_tend
      have hreal_tend : Tendsto (fun N : ℕ => (ν.prod μX).real (⋃ n ≥ N, f n)) atTop (nhds 0) := by
        have := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_tend
        simpa [Function.comp_def, measureReal_def] using this
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hreal_tend) (ε / 2) (by linarith)
      refine ⟨N, ?_⟩
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
      exact this
    have hex_i : ∀ i : Fin N, ∃ L : List (TrigProdTerm r Z),
        ∫ p, ‖(f i.1).indicator (fun _ => (1 : ℂ)) p - (L.map (evalTrigTerm gauss · p)).sum‖
          ∂(ν.prod μX) < ε / (2 * ((N : ℝ) + 1)) :=
      fun i => ih i.1 (ε / (2 * ((N : ℝ) + 1))) (by positivity)
    choose Ls hLs using hex_i
    let Ltot : List (TrigProdTerm r Z) := (List.finRange N).flatMap Ls
    refine ⟨Ltot, ?_⟩
    have hLtot_eq : ∀ p : Z × X,
        (Ltot.map (evalTrigTerm gauss · p)).sum =
          ∑ i : Fin N, ((Ls i).map (evalTrigTerm gauss · p)).sum := by
      intro p
      dsimp only [Ltot]
      rw [List.map_flatMap, list_sum_flatMap]
      exact (Fin.sum_univ_def (fun i : Fin N =>
        ((Ls i).map (evalTrigTerm gauss · p)).sum)).symm
    -- Pointwise bound: `‖1_{⋃ f} - ∑_{i < N} q_i‖ ≤ 1_{⋃_{n ≥ N} f n} + ∑_{i < N} ‖1_{f i} - q_i‖`
    have hpt_le : ∀ p : Z × X,
        ‖(⋃ n, f n).indicator (fun _ => (1 : ℂ)) p - (Ltot.map (evalTrigTerm gauss · p)).sum‖ ≤
        (⋃ n ≥ N, f n).indicator (fun _ => (1 : ℝ)) p +
          ∑ i : Fin N, ‖(f i.1).indicator (fun _ => (1 : ℂ)) p -
            ((Ls i).map (evalTrigTerm gauss · p)).sum‖ := by
      intro p
      rw [hLtot_eq p]
      have hdecomp : (⋃ n, f n).indicator (fun _ => (1 : ℂ)) p =
          (⋃ n ≥ N, f n).indicator (fun _ => (1 : ℂ)) p +
            ∑ i : Fin N, (f i.1).indicator (fun _ => (1 : ℂ)) p := by
        by_cases hp : p ∈ ⋃ n, f n
        · rcases Set.mem_iUnion.mp hp with ⟨n₀, hn₀⟩
          rw [Set.indicator_of_mem hp]
          by_cases hlt : n₀ < N
          · have hnot_tail : p ∉ ⋃ n ≥ N, f n := by
              intro hmem
              rcases Set.mem_iUnion₂.mp hmem with ⟨n₁, hn₁, hx1⟩
              exact Set.disjoint_left.mp (hdisj (by omega : n₀ ≠ n₁)) hn₀ hx1
            rw [Set.indicator_of_notMem hnot_tail, zero_add]
            rw [Finset.sum_eq_single (⟨n₀, hlt⟩ : Fin N)]
            · simp [hn₀]
            · intro i _ hi
              have hne : i.1 ≠ n₀ := fun h => hi (Fin.ext h)
              exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) hn₀) _
            · intro habs; exact (habs (Finset.mem_univ _)).elim
          · have hin_tail : p ∈ ⋃ n ≥ N, f n := Set.mem_iUnion₂.mpr ⟨n₀, by omega, hn₀⟩
            rw [Set.indicator_of_mem hin_tail]
            have hsum0 : ∑ i : Fin N, (f i.1).indicator (fun _ => (1 : ℂ)) p = 0 :=
              Finset.sum_eq_zero fun i _ =>
                Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj (by omega : n₀ ≠ i.1)) hn₀) _
            rw [hsum0, add_zero]
        · rw [Set.indicator_of_notMem hp]
          have hnot_tail : p ∉ ⋃ n ≥ N, f n := fun h =>
            hp (let ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp h; Set.mem_iUnion.mpr ⟨n, hn⟩)
          rw [Set.indicator_of_notMem hnot_tail, zero_add]
          symm
          exact Finset.sum_eq_zero fun i _ =>
            Set.indicator_of_notMem (fun hi => hp (Set.mem_iUnion.mpr ⟨i.1, hi⟩)) _
      rw [hdecomp, add_sub_assoc, ← Finset.sum_sub_distrib]
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
      by_cases hp : p ∈ ⋃ n ≥ N, f n <;> simp [hp]
    have hint_tail : Integrable ((⋃ n ≥ N, f n).indicator (fun _ => (1 : ℝ))) (ν.prod μX) :=
      (integrable_const (1 : ℝ)).indicator (MeasurableSet.biUnion (Set.to_countable _) fun n _ => hf n)
    have hint_term : ∀ i : Fin N, Integrable (fun p =>
        ‖(f i.1).indicator (fun _ => (1 : ℂ)) p -
          ((Ls i).map (evalTrigTerm gauss · p)).sum‖) (ν.prod μX) := by
      intro i
      have hmeas_sum : Measurable (fun p : Z × X => ((Ls i).map (evalTrigTerm gauss · p)).sum) := by
        have : ∀ l : List (TrigProdTerm r Z),
            Measurable (fun p : Z × X => (l.map (evalTrigTerm gauss · p)).sum) := by
          intro l
          induction l with
          | nil => simp [measurable_const]
          | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (measurable_evalTrigTerm gauss hd).add ih
        exact this (Ls i)
      have hbdd_sum : ∀ p : Z × X,
          ‖((Ls i).map (evalTrigTerm gauss · p)).sum‖ ≤ ((Ls i).map fun u => ‖u.coeff‖).sum := by
        intro p
        have : ∀ l : List (TrigProdTerm r Z),
            ‖(l.map (evalTrigTerm gauss · p)).sum‖ ≤ (l.map fun u => ‖u.coeff‖).sum := by
          intro l
          induction l with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (norm_add_le _ _).trans (add_le_add (norm_evalTrigTerm_le gauss hd p) ih)
        exact this (Ls i)
      exact Integrable.of_bound
        (((measurable_const.indicator (hf i.1)).sub hmeas_sum).norm.aestronglyMeasurable)
        (1 + ((Ls i).map fun u => ‖u.coeff‖).sum) (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖(f i.1).indicator (fun _ => (1 : ℂ)) p - ((Ls i).map (evalTrigTerm gauss · p)).sum‖
              ≤ ‖(f i.1).indicator (fun _ => (1 : ℂ)) p‖ + ‖((Ls i).map (evalTrigTerm gauss · p)).sum‖ :=
                norm_sub_le _ _
            _ ≤ 1 + ((Ls i).map fun u => ‖u.coeff‖).sum :=
                add_le_add (by by_cases hp : p ∈ f i.1 <;> simp [hp]) (hbdd_sum p))
    have hint_rhs : Integrable (fun p =>
        (⋃ n ≥ N, f n).indicator (fun _ => (1 : ℝ)) p +
          ∑ i : Fin N, ‖(f i.1).indicator (fun _ => (1 : ℂ)) p -
            ((Ls i).map (evalTrigTerm gauss · p)).sum‖) (ν.prod μX) :=
      hint_tail.add (integrable_finsetSum _ fun i _ => hint_term i)
    calc
      ∫ p, ‖(⋃ n, f n).indicator (fun _ => (1 : ℂ)) p -
          (Ltot.map (evalTrigTerm gauss · p)).sum‖ ∂(ν.prod μX)
          ≤ ∫ p, ((⋃ n ≥ N, f n).indicator (fun _ => (1 : ℝ)) p +
              ∑ i : Fin N, ‖(f i.1).indicator (fun _ => (1 : ℂ)) p -
                ((Ls i).map (evalTrigTerm gauss · p)).sum‖) ∂(ν.prod μX) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint_rhs (ae_of_all _ hpt_le)
      _ = (ν.prod μX).real (⋃ n ≥ N, f n) +
            ∑ i : Fin N, ∫ p, ‖(f i.1).indicator (fun _ => (1 : ℂ)) p -
              ((Ls i).map (evalTrigTerm gauss · p)).sum‖ ∂(ν.prod μX) := by
            rw [integral_add hint_tail (integrable_finsetSum _ fun i _ => hint_term i),
              integral_finsetSum _ fun i _ => hint_term i,
              integral_indicator_const _ (MeasurableSet.biUnion (Set.to_countable _) fun n _ => hf n),
              smul_eq_mul, mul_one]
      _ ≤ (ν.prod μX).real (⋃ n ≥ N, f n) +
            ∑ _i : Fin N, (ε / (2 * ((N : ℝ) + 1))) := by
            gcongr with i _
            exact (hLs i).le
      _ = (ν.prod μX).real (⋃ n ≥ N, f n) + (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
      _ < ε / 2 + ε / 2 := by
            refine add_lt_add_of_lt_of_le hN ?_
            have hle : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity : (0 : ℝ) < (N : ℝ) + 1)]; linarith
            calc
              (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) = ((N : ℝ) / ((N : ℝ) + 1)) * (ε / 2) := by
                field_simp
              _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hle (by linarith)
              _ = ε / 2 := one_mul _
      _ = ε := by ring

/-- Every bounded measurable `f_l : Z × X → ℂ` with `E[f_l | Z] = 0` is in the `L^1(ν × μX)`-closure
of finite sums of `CenteredProdTerm`. -/
private lemma exists_centeredSum_l1_approx {r : ℕ} {Z X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μX : Measure X} [IsProbabilityMeasure μX]
    {σ : Measure (Torus r)} (gauss : StationaryGaussianAction r X μX σ)
    {f_l : Z × X → ℂ} (hf_meas : Measurable f_l) (hf_bdd : ∀ p, ‖f_l p‖ ≤ 1)
    (hce : (ν.prod μX)[f_l | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ν.prod μX] 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (CenteredProdTerm r Z),
      ∫ p, ‖f_l p - (L.map (evalCenteredTerm gauss · p)).sum‖ ∂(ν.prod μX) < ε := by
  classical
  -- Step A: `∫ x, f_l (z, x) ∂μX = 0` for `ν`-a.e. `z`
  have hf_int : Integrable f_l (ν.prod μX) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ hf_bdd)
  have hfiber_zero : (fun z : Z => ∫ x, f_l (z, x) ∂μX) =ᵐ[ν] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun A _ _ => hf_int.integral_prod_left.integrableOn) (fun A hA _ => ?_)
    have hprod_eq : ∫ z in A, (∫ x, f_l (z, x) ∂μX) ∂ν =
        ∫ p in Prod.fst ⁻¹' A, f_l p ∂(ν.prod μX) := by
      have hset : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set X) := by ext ⟨z, x⟩; simp
      have hint_res : Integrable f_l ((ν.restrict A).prod (μX.restrict Set.univ)) := by
        rw [Measure.prod_restrict]; exact hf_int.integrableOn
      rw [hset, ← Measure.prod_restrict, integral_prod _ hint_res]
      simp [Measure.restrict_univ]
    rw [hprod_eq]
    have hA_comap : MeasurableSet[MeasurableSpace.comap (Prod.fst : Z × X → Z) inferInstance]
        ((Prod.fst : Z × X → Z) ⁻¹' A) :=
      ⟨A, hA, rfl⟩
    have hle : MeasurableSpace.comap (Prod.fst : Z × X → Z) inferInstance ≤
        (inferInstance : MeasurableSpace (Z × X)) :=
      measurable_fst.comap_le
    rw [← setIntegral_condExp hle hf_int hA_comap]
    rw [setIntegral_congr_ae (hle _ hA_comap) (hce.mono fun _ hp _ => hp)]
    simp
  -- Step B: Grid approximation of `1`-bounded `f_l` in `L^1(ν × μX)` by a finite sum of `TrigProdTerm`
  have hex_trig : ∃ L : List (TrigProdTerm r Z),
      ∫ p, ‖f_l p - (L.map (evalTrigTerm gauss · p)).sum‖ ∂(ν.prod μX) < ε / 2 := by
    -- Partition `[-1, 1] × [-1, 1]` into `M × M` grid cells of side `2 / M`, diameter `2√2 / M < ε / 4`
    obtain ⟨M_raw, hM_raw⟩ := exists_nat_gt (16 / ε)
    let M : ℕ := max M_raw 1
    have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hstep_small : (4 : ℝ) / (M : ℝ) < ε / 4 := by
      have hgt : 16 / ε < (M : ℝ) := lt_of_lt_of_le hM_raw (by exact_mod_cast le_max_left M_raw 1)
      rw [div_lt_iff₀ hM_real]
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    -- Map `w ∈ ℂ` (with `‖w‖ ≤ 1`) to cell index `(i, j) ∈ Fin M × Fin M`
    let idx1D : ℝ → Fin M := fun t =>
      ⟨min (Nat.floor (((t + 1) / 2) * (M : ℝ))) (M - 1), by omega⟩
    let cellVal : Fin M × Fin M → ℂ := fun ij =>
      ⟨-1 + (2 * (ij.1.1 : ℝ) + 1) / (M : ℝ), -1 + (2 * (ij.2.1 : ℝ) + 1) / (M : ℝ)⟩
    let cellSet : Fin M × Fin M → Set (Z × X) := fun ij =>
      { p | idx1D (f_l p).re = ij.1 ∧ idx1D (f_l p).im = ij.2 }
    have hidx1D_meas : Measurable idx1D := by
      refine measurable_to_countable' fun j => ?_
      have hfl : Measurable (fun t : ℝ => min (Nat.floor (((t + 1) / 2) * (M : ℝ))) (M - 1)) :=
        ((Monotone.measurable (fun _ _ hab => Nat.floor_mono hab)).comp
          (((measurable_id.add measurable_const).div_const 2).mul measurable_const)).min
          measurable_const
      have hpre : idx1D ⁻¹' {j} = (fun t : ℝ => min (Nat.floor (((t + 1) / 2) * (M : ℝ))) (M - 1)) ⁻¹' {j.1} := by
        ext t; simp [idx1D, Fin.ext_iff]
      rw [hpre]
      exact hfl (measurableSet_singleton j.1)
    have hcell_meas : ∀ ij : Fin M × Fin M, MeasurableSet (cellSet ij) := fun ij =>
      ((hidx1D_meas.comp (Complex.continuous_re.measurable.comp hf_meas)) (measurableSet_singleton ij.1)).inter
        ((hidx1D_meas.comp (Complex.continuous_im.measurable.comp hf_meas)) (measurableSet_singleton ij.2))
    have hcell_dist : ∀ p : Z × X,
        ‖f_l p - ∑ ij : Fin M × Fin M, cellVal ij * (cellSet ij).indicator (fun _ => (1 : ℂ)) p‖ ≤
          (4 : ℝ) / (M : ℝ) := by
      intro p
      let ij₀ : Fin M × Fin M := (idx1D (f_l p).re, idx1D (f_l p).im)
      have hsum_eq : ∑ ij : Fin M × Fin M, cellVal ij * (cellSet ij).indicator (fun _ => (1 : ℂ)) p =
          cellVal ij₀ := by
        rw [Finset.sum_eq_single ij₀]
        · simp [cellSet, ij₀]
        · intro ij _ hij
          have hnot : p ∉ cellSet ij := by
            rintro ⟨h1, h2⟩
            exact hij (Prod.ext h1.symm h2.symm)
          simp [Set.indicator_of_notMem hnot]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      rw [hsum_eq]
      have h1D : ∀ t : ℝ, |t| ≤ 1 → |t - (-1 + (2 * ((idx1D t).1 : ℝ) + 1) / (M : ℝ))| ≤ 2 / (M : ℝ) := by
        intro t ht
        have ht_bd := abs_le.mp ht
        set s : ℝ := ((t + 1) / 2) * (M : ℝ)
        have hs0 : 0 ≤ s := mul_nonneg (by linarith [ht_bd.1]) hM_real.le
        have hsM : s ≤ (M : ℝ) := by
          dsimp only [s]
          have : (t + 1) / 2 ≤ 1 := by linarith
          nlinarith
        have hk_bound : ((idx1D t).1 : ℝ) ≤ s ∧ s ≤ ((idx1D t).1 : ℝ) + 1 := by
          dsimp only [idx1D]
          by_cases hlt : Nat.floor s ≤ M - 1
          · rw [min_eq_left hlt]
            exact ⟨Nat.floor_le hs0, (Nat.lt_floor_add_one s).le⟩
          · push Not at hlt
            rw [min_eq_right hlt.le]
            have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM_pos, Nat.cast_one]
            rw [hM1]
            have hfl_ge : (M : ℝ) ≤ (Nat.floor s : ℝ) := by exact_mod_cast (by omega : M ≤ Nat.floor s)
            have hs_ge : (M : ℝ) ≤ s := hfl_ge.trans (Nat.floor_le hs0)
            exact ⟨by linarith, by linarith⟩
        have hdiff_eq : t - (-1 + (2 * ((idx1D t).1 : ℝ) + 1) / (M : ℝ)) =
            (2 * (s - ((idx1D t).1 : ℝ)) - 1) / (M : ℝ) := by
          dsimp only [s]; field_simp; ring
        rw [hdiff_eq, abs_div, abs_of_pos hM_real]
        refine div_le_div_of_nonneg_right ?_ hM_real.le
        rw [abs_le]
        exact ⟨by linarith [hk_bound.1], by linarith [hk_bound.2]⟩
      have hre : |(f_l p).re| ≤ 1 := (Complex.abs_re_le_norm (f_l p)).trans (hf_bdd p)
      have him : |(f_l p).im| ≤ 1 := (Complex.abs_im_le_norm (f_l p)).trans (hf_bdd p)
      have h1 := h1D (f_l p).re hre
      have h2 := h1D (f_l p).im him
      calc
        ‖f_l p - cellVal ij₀‖
            ≤ |(f_l p - cellVal ij₀).re| + |(f_l p - cellVal ij₀).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 / (M : ℝ) + 2 / (M : ℝ) := add_le_add h1 h2
        _ = 4 / (M : ℝ) := by ring
    -- Approximate each cell indicator in `L^1`
    have hval_le : ∀ ij : Fin M × Fin M, ‖cellVal ij‖ ≤ 2 := by
      intro ij
      have h1 : |-1 + (2 * (ij.1.1 : ℝ) + 1) / (M : ℝ)| ≤ 1 := by
        have hle : (ij.1.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast ij.1.2
        rw [abs_le]
        constructor
        · have : 0 ≤ (2 * (ij.1.1 : ℝ) + 1) / (M : ℝ) := by positivity
          linarith
        · have : (2 * (ij.1.1 : ℝ) + 1) / (M : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hM_real]; linarith
          linarith
      have h2 : |-1 + (2 * (ij.2.1 : ℝ) + 1) / (M : ℝ)| ≤ 1 := by
        have hle : (ij.2.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast ij.2.2
        rw [abs_le]
        constructor
        · have : 0 ≤ (2 * (ij.2.1 : ℝ) + 1) / (M : ℝ) := by positivity
          linarith
        · have : (2 * (ij.2.1 : ℝ) + 1) / (M : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hM_real]; linarith
          linarith
      calc ‖cellVal ij‖ ≤ |(cellVal ij).re| + |(cellVal ij).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    let Ncells : ℕ := Fintype.card (Fin M × Fin M)
    have hNcells_pos : (0 : ℝ) < (Ncells : ℝ) := by
      dsimp only [Ncells]; simp only [Fintype.card_prod, Fintype.card_fin]; positivity
    have hex_cell : ∀ ij : Fin M × Fin M, ∃ L : List (TrigProdTerm r Z),
        ∫ p, ‖(cellSet ij).indicator (fun _ => (1 : ℂ)) p - (L.map (evalTrigTerm gauss · p)).sum‖
          ∂(ν.prod μX) < ε / (8 * (Ncells : ℝ)) :=
      fun ij => exists_trigSum_l1_approx_indicator gauss (hcell_meas ij) (by positivity)
    choose Lc hLc using hex_cell
    let scaleList : ℂ → List (TrigProdTerm r Z) → List (TrigProdTerm r Z) := fun c l =>
      l.map fun u =>
        { coeff := c * u.coeff, a := u.a, ha_meas := u.ha_meas, ha_bdd := u.ha_bdd, F := u.F, t := u.t }
    have hscale_eval : ∀ (c : ℂ) (l : List (TrigProdTerm r Z)) (p : Z × X),
        ((scaleList c l).map (evalTrigTerm gauss · p)).sum = c * (l.map (evalTrigTerm gauss · p)).sum := by
      intro c l p
      induction l with
      | nil => simp [scaleList]
      | cons hd tl ih =>
        simp only [scaleList, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih, mul_add]
        congr 1
        simp [evalTrigTerm]; ring
    let Ltot : List (TrigProdTerm r Z) :=
      (Finset.univ : Finset (Fin M × Fin M)).toList.flatMap fun ij => scaleList (cellVal ij) (Lc ij)
    refine ⟨Ltot, ?_⟩
    have hLtot_eval : ∀ p : Z × X,
        (Ltot.map (evalTrigTerm gauss · p)).sum =
          ∑ ij : Fin M × Fin M, cellVal ij * ((Lc ij).map (evalTrigTerm gauss · p)).sum := by
      intro p
      dsimp only [Ltot]
      rw [List.map_flatMap, list_sum_flatMap]
      have h1 : ((Finset.univ : Finset (Fin M × Fin M)).toList.map
          (fun ij => ((scaleList (cellVal ij) (Lc ij)).map (evalTrigTerm gauss · p)).sum)).sum =
          ∑ ij ∈ (Finset.univ : Finset (Fin M × Fin M)),
            cellVal ij * ((Lc ij).map (evalTrigTerm gauss · p)).sum := by
        rw [list_map_toList_sum]
        exact Finset.sum_congr rfl fun ij _ => hscale_eval (cellVal ij) (Lc ij) p
      exact h1
    have hpt_tot : ∀ p : Z × X,
        ‖f_l p - (Ltot.map (evalTrigTerm gauss · p)).sum‖ ≤
        (4 : ℝ) / (M : ℝ) +
          ∑ ij : Fin M × Fin M, 2 *
            ‖(cellSet ij).indicator (fun _ => (1 : ℂ)) p - ((Lc ij).map (evalTrigTerm gauss · p)).sum‖ := by
      intro p
      rw [hLtot_eval p]
      have hsplit : f_l p - ∑ ij : Fin M × Fin M, cellVal ij * ((Lc ij).map (evalTrigTerm gauss · p)).sum =
          (f_l p - ∑ ij : Fin M × Fin M, cellVal ij * (cellSet ij).indicator (fun _ => (1 : ℂ)) p) +
          ∑ ij : Fin M × Fin M, cellVal ij *
            ((cellSet ij).indicator (fun _ => (1 : ℂ)) p - ((Lc ij).map (evalTrigTerm gauss · p)).sum) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add (hcell_dist p) ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hval_le ij) (norm_nonneg _)
    have hint_cell : ∀ ij : Fin M × Fin M, Integrable (fun p =>
        ‖(cellSet ij).indicator (fun _ => (1 : ℂ)) p -
          ((Lc ij).map (evalTrigTerm gauss · p)).sum‖) (ν.prod μX) := by
      intro ij
      have hmeas_sum : Measurable (fun p : Z × X => ((Lc ij).map (evalTrigTerm gauss · p)).sum) := by
        have : ∀ l : List (TrigProdTerm r Z),
            Measurable (fun p : Z × X => (l.map (evalTrigTerm gauss · p)).sum) := by
          intro l; induction l with
          | nil => simp [measurable_const]
          | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; exact (measurable_evalTrigTerm gauss hd).add ih
        exact this (Lc ij)
      have hbdd_sum : ∀ p : Z × X,
          ‖((Lc ij).map (evalTrigTerm gauss · p)).sum‖ ≤ ((Lc ij).map fun u => ‖u.coeff‖).sum := by
        intro p
        have : ∀ l : List (TrigProdTerm r Z),
            ‖(l.map (evalTrigTerm gauss · p)).sum‖ ≤ (l.map fun u => ‖u.coeff‖).sum := by
          intro l; induction l with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (norm_add_le _ _).trans (add_le_add (norm_evalTrigTerm_le gauss hd p) ih)
        exact this (Lc ij)
      exact Integrable.of_bound
        (((measurable_const.indicator (hcell_meas ij)).sub hmeas_sum).norm.aestronglyMeasurable)
        (1 + ((Lc ij).map fun u => ‖u.coeff‖).sum) (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖(cellSet ij).indicator (fun _ => (1 : ℂ)) p - ((Lc ij).map (evalTrigTerm gauss · p)).sum‖
              ≤ ‖(cellSet ij).indicator (fun _ => (1 : ℂ)) p‖ + ‖((Lc ij).map (evalTrigTerm gauss · p)).sum‖ :=
                norm_sub_le _ _
            _ ≤ 1 + ((Lc ij).map fun u => ‖u.coeff‖).sum :=
                add_le_add (by by_cases hp : p ∈ cellSet ij <;> simp [hp]) (hbdd_sum p))
    have hint_rhs : Integrable (fun p => (4 : ℝ) / (M : ℝ) +
        ∑ ij : Fin M × Fin M, 2 *
          ‖(cellSet ij).indicator (fun _ => (1 : ℂ)) p -
            ((Lc ij).map (evalTrigTerm gauss · p)).sum‖) (ν.prod μX) :=
      (integrable_const _).add (integrable_finsetSum _ fun ij _ => (hint_cell ij).const_mul 2)
    calc
      ∫ p, ‖f_l p - (Ltot.map (evalTrigTerm gauss · p)).sum‖ ∂(ν.prod μX)
          ≤ ∫ p, ((4 : ℝ) / (M : ℝ) +
              ∑ ij : Fin M × Fin M, 2 *
                ‖(cellSet ij).indicator (fun _ => (1 : ℂ)) p -
                  ((Lc ij).map (evalTrigTerm gauss · p)).sum‖) ∂(ν.prod μX) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint_rhs (ae_of_all _ hpt_tot)
      _ = (4 : ℝ) / (M : ℝ) +
            ∑ ij : Fin M × Fin M, 2 * ∫ p, ‖(cellSet ij).indicator (fun _ => (1 : ℂ)) p -
              ((Lc ij).map (evalTrigTerm gauss · p)).sum‖ ∂(ν.prod μX) := by
            rw [integral_add (integrable_const _) (integrable_finsetSum _ fun ij _ => (hint_cell ij).const_mul 2),
              integral_const, probReal_univ, one_smul,
              integral_finsetSum _ fun ij _ => (hint_cell ij).const_mul 2]
            congr 1; refine Finset.sum_congr rfl fun ij _ => integral_const_mul _ _
      _ ≤ (4 : ℝ) / (M : ℝ) + ∑ _ij : Fin M × Fin M, 2 * (ε / (8 * (Ncells : ℝ))) := by
            gcongr with ij _
            exact (hLc ij).le
      _ = (4 : ℝ) / (M : ℝ) + ε / 4 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change (4 : ℝ) / (M : ℝ) + (Ncells : ℝ) * (2 * (ε / (8 * (Ncells : ℝ)))) = _
            field_simp; ring
      _ < ε / 2 := by linarith
  -- Step C: Apply centering `P(q)(z, x) = q(z, x) - ∫ q(z, x') dμX` to turn `TrigProdTerm` into `CenteredProdTerm`
  rcases hex_trig with ⟨L, hL⟩
  let centerList : List (CenteredProdTerm r Z) := L.map fun u =>
    { coeff := 2 * u.coeff, a := u.a, ha_meas := u.ha_meas, ha_bdd := u.ha_bdd, F := u.F, t := u.t }
  refine ⟨centerList, ?_⟩
  let q : Z × X → ℂ := fun p => (L.map (evalTrigTerm gauss · p)).sum
  have hq_meas : Measurable q := by
    have : ∀ l : List (TrigProdTerm r Z),
        Measurable (fun p : Z × X => (l.map (evalTrigTerm gauss · p)).sum) := by
      intro l; induction l with
      | nil => simp [measurable_const]
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; exact (measurable_evalTrigTerm gauss hd).add ih
    exact this L
  have hq_bdd : ∀ p, ‖q p‖ ≤ (L.map fun u => ‖u.coeff‖).sum := by
    intro p
    have : ∀ l : List (TrigProdTerm r Z),
        ‖(l.map (evalTrigTerm gauss · p)).sum‖ ≤ (l.map fun u => ‖u.coeff‖).sum := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (norm_add_le _ _).trans (add_le_add (norm_evalTrigTerm_le gauss hd p) ih)
    exact this L
  have hq_int : Integrable q (ν.prod μX) :=
    Integrable.of_bound hq_meas.aestronglyMeasurable ((L.map fun u => ‖u.coeff‖).sum)
      (ae_of_all _ hq_bdd)
  have hcenter_eq : ∀ p : Z × X,
      (centerList.map (evalCenteredTerm gauss · p)).sum =
        q p - ∫ x', q (p.1, x') ∂μX := by
    intro p
    dsimp only [centerList, q]
    have : ∀ l : List (TrigProdTerm r Z),
        ((l.map fun u =>
          { coeff := 2 * u.coeff, a := u.a, ha_meas := u.ha_meas, ha_bdd := u.ha_bdd,
            F := u.F, t := u.t : CenteredProdTerm r Z }).map (evalCenteredTerm gauss · p)).sum =
        (l.map (evalTrigTerm gauss · p)).sum -
          ∫ x', (l.map (evalTrigTerm gauss · (p.1, x'))).sum ∂μX := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hint_hd : Integrable (fun x' => evalTrigTerm gauss hd (p.1, x')) μX :=
          Integrable.of_bound
            ((measurable_evalTrigTerm gauss hd).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            ‖hd.coeff‖ (ae_of_all _ fun x' => norm_evalTrigTerm_le gauss hd (p.1, x'))
        have hint_tl : Integrable (fun x' => (tl.map (evalTrigTerm gauss · (p.1, x'))).sum) μX := by
          have hm : Measurable (fun x' : X => (tl.map (evalTrigTerm gauss · (p.1, x'))).sum) := by
            clear ih hint_hd; induction tl with
            | nil => simp [measurable_const]
            | cons h2 t2 ih2 =>
              simp only [List.map_cons, List.sum_cons]
              exact ((measurable_evalTrigTerm gauss h2).comp (measurable_const.prodMk measurable_id)).add ih2
          have hb : ∀ x' : X, ‖(tl.map (evalTrigTerm gauss · (p.1, x'))).sum‖ ≤
              (tl.map fun u => ‖u.coeff‖).sum := by
            clear ih hint_hd hm; intro x'; induction tl with
            | nil => simp
            | cons h2 t2 ih2 =>
              simp only [List.map_cons, List.sum_cons]
              exact (norm_add_le _ _).trans (add_le_add (norm_evalTrigTerm_le gauss h2 (p.1, x')) ih2)
          exact Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)
        rw [integral_add hint_hd hint_tl, ih]
        have hhd : evalCenteredTerm gauss
            { coeff := 2 * hd.coeff, a := hd.a, ha_meas := hd.ha_meas, ha_bdd := hd.ha_bdd,
              F := hd.F, t := hd.t } p =
            evalTrigTerm gauss hd p - ∫ x', evalTrigTerm gauss hd (p.1, x') ∂μX := by
          unfold evalCenteredTerm evalTrigTerm gaussCenteredExp
          dsimp only
          rw [integral_const_mul]
          ring
        rw [hhd]; ring
    exact this L
  simp_rw [hcenter_eq]
  have hae_diff : ∀ᵐ p ∂(ν.prod μX),
      ‖f_l p - (q p - ∫ x', q (p.1, x') ∂μX)‖ ≤
      ‖f_l p - q p‖ + ∫ x', ‖f_l (p.1, x') - q (p.1, x')‖ ∂μX := by
    have hprod_ae : ∀ᵐ p ∂(ν.prod μX), ∫ x', f_l (p.1, x') ∂μX = 0 :=
      Measure.quasiMeasurePreserving_fst.ae hfiber_zero
    filter_upwards [hprod_ae] with p hp0
    have hrew : f_l p - (q p - ∫ x', q (p.1, x') ∂μX) =
        (f_l p - q p) - ∫ x', (f_l (p.1, x') - q (p.1, x')) ∂μX := by
      have hf_slice : Integrable (fun x' => f_l (p.1, x')) μX :=
        Integrable.of_bound (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (ae_of_all _ fun x' => hf_bdd (p.1, x'))
      have hq_slice : Integrable (fun x' => q (p.1, x')) μX :=
        Integrable.of_bound (hq_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          ((L.map fun u => ‖u.coeff‖).sum) (ae_of_all _ fun x' => hq_bdd (p.1, x'))
      rw [integral_sub hf_slice hq_slice, hp0, zero_sub]
      ring
    rw [hrew]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_integral_le_integral_norm _))
  have hint_norm_diff : Integrable (fun p => ‖f_l p - q p‖) (ν.prod μX) := (hf_int.sub hq_int).norm
  have hint_slice_norm : Integrable (fun p : Z × X => ∫ x', ‖f_l (p.1, x') - q (p.1, x')‖ ∂μX) (ν.prod μX) :=
    hint_norm_diff.integral_prod_left.comp_fst μX
  calc
    ∫ p, ‖f_l p - (q p - ∫ x', q (p.1, x') ∂μX)‖ ∂(ν.prod μX)
        ≤ ∫ p, (‖f_l p - q p‖ + ∫ x', ‖f_l (p.1, x') - q (p.1, x')‖ ∂μX) ∂(ν.prod μX) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (hint_norm_diff.add hint_slice_norm) hae_diff
    _ = (∫ p, ‖f_l p - q p‖ ∂(ν.prod μX)) +
          ∫ p : Z × X, (∫ x', ‖f_l (p.1, x') - q (p.1, x')‖ ∂μX) ∂(ν.prod μX) :=
          integral_add hint_norm_diff hint_slice_norm
    _ = 2 * ∫ p, ‖f_l p - q p‖ ∂(ν.prod μX) := by
          have h2 : ∫ p : Z × X, (∫ x', ‖f_l (p.1, x') - q (p.1, x')‖ ∂μX) ∂(ν.prod μX) =
              ∫ p, ‖f_l p - q p‖ ∂(ν.prod μX) := by
            rw [integral_prod _ hint_slice_norm]
            simp only [integral_const, probReal_univ, one_smul]
            exact (integral_prod _ hint_norm_diff).symm
          rw [h2]; ring
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hL zero_lt_two
    _ = ε := by ring

/-! ### Section 7: Step 4 transfer and Main Theorems (`theorem5a_gaussian_reduction_untwisted` & `twisted`) -/

/-- Helper: linearity of `prodSeq` in slot `l` for a finite list of terms. -/
private lemma prodSeq_update_list_sum {k : ℕ} {Y : Type*} [MeasurableSpace Y]
    (T : Fin (k + 1) → Y ≃ᵐ Y) (f : Fin (k + 1) → Y → ℂ) (l : Fin (k + 1))
    {α : Type*} (L : List α) (g : α → Y → ℂ) (y : Y) (n : ℤ) :
    prodSeq T (Function.update f l (fun y' => (L.map (g · y')).sum)) y n =
      (L.map fun u => prodSeq T (Function.update f l (g u)) y n).sum := by
  induction L with
  | nil =>
    unfold prodSeq
    split_ifs
    · simp only [List.map_nil, List.sum_nil]
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      simp
    · simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    unfold prodSeq
    split_ifs
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      simp only [Function.update_self]
      have hrest : ∀ h : Y → ℂ,
          ∏ m ∈ Finset.univ.erase l, Function.update f l h m (zpowMap (T m) n y) =
            ∏ m ∈ Finset.univ.erase l, f m (zpowMap (T m) n y) := fun h =>
        Finset.prod_congr rfl fun m hm => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      rw [hrest, hrest, hrest, add_mul]
    · simp

/-- Helper: linearity of `twistedProdSeq` in slot `l` for a finite list of terms. -/
private lemma twistedProdSeq_update_list_sum {k d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (T : Fin (k + 1) → Y ≃ᵐ Y) (i j l : Fin (k + 1))
    (A : Y → Matrix.unitaryGroup (Fin d) ℂ) (ia ib : Fin d)
    (f : Fin (k + 1) → Y → ℂ)
    {α : Type*} (L : List α) (g : α → Y → ℂ) (y : Y) (n : ℤ) :
    twistedProdSeq T i j A ia ib (Function.update f l (fun y' => (L.map (g · y')).sum)) y n =
      (L.map fun u => twistedProdSeq T i j A ia ib (Function.update f l (g u)) y n).sum := by
  induction L with
  | nil =>
    unfold twistedProdSeq
    split_ifs
    · simp only [List.map_nil, List.sum_nil]
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp), mul_zero]
    · simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    unfold twistedProdSeq
    split_ifs
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      simp only [Function.update_self]
      have hrest : ∀ h : Y → ℂ,
          ∏ m ∈ Finset.univ.erase l, Function.update f l h m (zpowMap (T m) n y) =
            ∏ m ∈ Finset.univ.erase l, f m (zpowMap (T m) n y) := fun h =>
        Finset.prod_congr rfl fun m hm => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      rw [hrest, hrest, hrest]; ring
    · simp

/-- Helper: scaling a `prodSeq` in slot `l` by `c : ℂ`. -/
private lemma prodSeq_update_smul {k : ℕ} {Y : Type*} [MeasurableSpace Y]
    (T : Fin (k + 1) → Y ≃ᵐ Y) (f : Fin (k + 1) → Y → ℂ) (l : Fin (k + 1))
    (c : ℂ) (g : Y → ℂ) (y : Y) (n : ℤ) :
    prodSeq T (Function.update f l (fun y' => c * g y')) y n =
      c * prodSeq T (Function.update f l g) y n := by
  unfold prodSeq
  split_ifs
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self]
    have hrest : ∀ h : Y → ℂ,
        ∏ m ∈ Finset.univ.erase l, Function.update f l h m (zpowMap (T m) n y) =
          ∏ m ∈ Finset.univ.erase l, f m (zpowMap (T m) n y) := fun h =>
      Finset.prod_congr rfl fun m hm => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [hrest, hrest]; ring
  · simp

/-- Helper: scaling a `twistedProdSeq` in slot `l` by `c : ℂ`. -/
private lemma twistedProdSeq_update_smul {k d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (T : Fin (k + 1) → Y ≃ᵐ Y) (i j l : Fin (k + 1))
    (A : Y → Matrix.unitaryGroup (Fin d) ℂ) (ia ib : Fin d)
    (f : Fin (k + 1) → Y → ℂ) (c : ℂ) (g : Y → ℂ) (y : Y) (n : ℤ) :
    twistedProdSeq T i j A ia ib (Function.update f l (fun y' => c * g y')) y n =
      c * twistedProdSeq T i j A ia ib (Function.update f l g) y n := by
  unfold twistedProdSeq
  split_ifs
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self]
    have hrest : ∀ h : Y → ℂ,
        ∏ m ∈ Finset.univ.erase l, Function.update f l h m (zpowMap (T m) n y) =
          ∏ m ∈ Finset.univ.erase l, f m (zpowMap (T m) n y) := fun h =>
      Finset.prod_congr rfl fun m hm => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [hrest, hrest]; ring
  · simp

/-- Helper: abstract Step 4 transfer (works identically for untwisted and twisted sequences!). -/
private lemma step4_transfer_from_approx {Y : Type*} [MeasurableSpace Y]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    (T_l : Y ≃ᵐ Y) (hTl : MeasurePreserving T_l μY μY)
    (g : Y → ℤ → ℂ) (hg_bdd : ∀ y n, ‖g y n‖ ≤ 1)
    (gApprox : ℕ → Y → ℤ → ℂ)
    (hdiff : ℕ → Y → ℝ)
    (hdiff_nn : ∀ j y, 0 ≤ hdiff j y)
    (hdiff_int : ∀ j, Integrable (hdiff j) μY)
    (hdiff_sum : Summable (fun j => ∫ y, hdiff j y ∂μY))
    (hdiff_bd : ∀ j y (n : ℕ), 1 ≤ n → ‖g y (n : ℤ) - gApprox j y (n : ℤ)‖ ≤ hdiff j (zpowMap T_l (n : ℤ) y))
    (happrox_gowers : ∀ j : ℕ, ∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q → Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (gApprox j y))) atTop (nhds 0)) ∧
      (∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (gApprox j y) N) atTop (nhds 0))) :
    ∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q → Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (g y))) atTop (nhds 0)) ∧
      (∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (g y) N) atTop (nhds 0)) := by
  have hbirk := ae_eventually_birkhoff_le hTl hdiff_nn hdiff_int hdiff_sum
  have hall_j := ae_all_iff.mpr happrox_gowers
  filter_upwards [hbirk, hall_j] with y hy_birk hy_j
  constructor
  · -- Part (i): all Gowers norms `q ≥ 1`
    intro q hq
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K_q : ℝ := ((2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ))) ^ (2 ^ q - 1)
    have hKq_pos : 0 < K_q := by positivity
    let δ : ℝ := (ε ^ (2 ^ q)) / (2 * (2 : ℝ) ^ q)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨J, hJ⟩ := hy_birk δ hδ_pos
    have hlim_J := Metric.tendsto_atTop.mp ((hy_j J).1 q hq) ((ε ^ (2 ^ q)) / (2 * K_q)) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hlim_J
    refine ⟨max N₁ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_geN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hasym := lemma7b_asym_l1 hN1 hq (IsSupportedOnIcc.truncSeq N (g y))
      (IsSupportedOnIcc.truncSeq N (gApprox J y)) zero_le_one
      (fun n => by unfold truncSeq; split_ifs; exact hg_bdd y n; simp)
    have hga_bd : gowersNorm q N (truncSeq N (g y)) ≤ (2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ)) := by
      simpa using lemma7b_bound hN1 hq (IsSupportedOnIcc.truncSeq N (g y)) zero_le_one
        (fun n => by unfold truncSeq; split_ifs; exact hg_bdd y n; simp)
    have hga_pow : (gowersNorm q N (truncSeq N (g y))) ^ (2 ^ q - 1) ≤ K_q :=
      pow_le_pow_left₀ (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _)) hga_bd _
    have hgb_lt : gowersNorm q N (truncSeq N (gApprox J y)) < (ε ^ (2 ^ q)) / (2 * K_q) := by
      have := hN₁ N hN_geN1
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _))] at this
      exact this
    have hl1_le :
        ((1 : ℝ) / (N : ℝ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖truncSeq N (g y) n - truncSeq N (gApprox J y) n‖ ≤ δ := by
      have hsum_eq :
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖truncSeq N (g y) n - truncSeq N (gApprox J y) n‖ ≤
          ∑ n ∈ Finset.Icc (1 : ℕ) N, hdiff J (zpowMap T_l (n : ℤ) y) := by
        have hbij :
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖truncSeq N (g y) n - truncSeq N (gApprox J y) n‖ =
            ∑ n ∈ Finset.Icc (1 : ℕ) N, ‖g y (n : ℤ) - gApprox J y (n : ℤ)‖ := by
          refine Finset.sum_nbij' (fun n : ℤ => n.toNat) (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro n hn; simp only [Finset.mem_Icc] at hn; omega
          · intro n _; simp
          · intro n hn
            simp only [Finset.mem_Icc] at hn
            simp [truncSeq, hn.1, hn.2, Int.toNat_of_nonneg (by omega : 0 ≤ n)]
        rw [hbij]
        exact Finset.sum_le_sum fun n hn => hdiff_bd J y n (Finset.mem_Icc.mp hn).1
      exact (mul_le_mul_of_nonneg_left hsum_eq (by positivity)).trans (hJ J le_rfl N hN1)
    have hpow_lt : (gowersNorm q N (truncSeq N (g y))) ^ (2 ^ q) < ε ^ (2 ^ q) := by
      have hterm1 : gowersNorm q N (truncSeq N (gApprox J y)) *
          (gowersNorm q N (truncSeq N (g y))) ^ (2 ^ q - 1) < (ε ^ (2 ^ q)) / 2 := by
        calc
          gowersNorm q N (truncSeq N (gApprox J y)) *
              (gowersNorm q N (truncSeq N (g y))) ^ (2 ^ q - 1)
              ≤ gowersNorm q N (truncSeq N (gApprox J y)) * K_q :=
                mul_le_mul_of_nonneg_left hga_pow (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _))
          _ < ((ε ^ (2 ^ q)) / (2 * K_q)) * K_q :=
                mul_lt_mul_of_pos_right hgb_lt hKq_pos
          _ = (ε ^ (2 ^ q)) / 2 := by field_simp
      have hterm2 : (2 : ℝ) ^ q * (1 : ℝ) ^ (2 ^ q - 1) *
          (((1 : ℝ) / (N : ℝ)) *
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖truncSeq N (g y) n - truncSeq N (gApprox J y) n‖) ≤ (ε ^ (2 ^ q)) / 2 := by
        rw [one_pow, mul_one]
        calc
          (2 : ℝ) ^ q * (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖truncSeq N (g y) n - truncSeq N (gApprox J y) n‖)
              ≤ (2 : ℝ) ^ q * δ := mul_le_mul_of_nonneg_left hl1_le (by positivity)
          _ = (ε ^ (2 ^ q)) / 2 := by dsimp only [δ]; field_simp
      linarith
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _))]
    exact lt_of_pow_lt_pow_left₀ (2 ^ q) hε.le hpow_lt
  · -- Part (ii): simultaneous nilsequences `w`
    intro w hw
    obtain ⟨W, hW_pos, hW⟩ := isNilsequence_bounded hw
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := hy_birk (ε / (2 * W)) (by positivity)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ((hy_j J).2 w hw)) (ε / 2) (by linarith)
    refine ⟨max N₁ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN0 : N ≠ 0 := by omega
    have hdiff_avg :
        ‖multAvg (fun n => w (n : ℤ)) (g y) N -
          multAvg (fun n => w (n : ℤ)) (gApprox J y) N‖ ≤ ε / 2 := by
      simp only [multAvg, hN0, ↓reduceIte, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [norm_mul]
      have hc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
      rw [hc]
      calc
        ((1 : ℝ) / (N : ℝ)) *
            ‖∑ n ∈ Finset.Icc 1 N, w (n : ℤ) * (g y (n : ℤ) - gApprox J y (n : ℤ))‖
            ≤ ((1 : ℝ) / (N : ℝ)) *
                ∑ n ∈ Finset.Icc 1 N, ‖w (n : ℤ) * (g y (n : ℤ) - gApprox J y (n : ℤ))‖ := by
              gcongr; exact norm_sum_le _ _
        _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, W * hdiff J (zpowMap T_l (n : ℤ) y) := by
              gcongr with n hn
              rw [norm_mul]
              exact mul_le_mul (hW _) (hdiff_bd J y n (Finset.mem_Icc.mp hn).1)
                (norm_nonneg _) hW_pos.le
        _ = W * (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, hdiff J (zpowMap T_l (n : ℤ) y)) := by
              rw [← Finset.mul_sum]; ring
        _ ≤ W * (ε / (2 * W)) := mul_le_mul_of_nonneg_left (hJ J le_rfl N hN1) hW_pos.le
        _ = ε / 2 := by field_simp
    have hmain : ‖multAvg (fun n => w (n : ℤ)) (gApprox J y) N‖ < ε / 2 := by
      have := hN₁ N (le_trans (le_max_left _ _) hN)
      simpa [dist_zero_right] using this
    rw [dist_zero_right]
    calc
      ‖multAvg (fun n => w (n : ℤ)) (g y) N‖
          = ‖multAvg (fun n => w (n : ℤ)) (gApprox J y) N +
              (multAvg (fun n => w (n : ℤ)) (g y) N -
                multAvg (fun n => w (n : ℤ)) (gApprox J y) N)‖ := by ring_nf
      _ ≤ ‖multAvg (fun n => w (n : ℤ)) (gApprox J y) N‖ +
            ‖multAvg (fun n => w (n : ℤ)) (g y) N -
              multAvg (fun n => w (n : ℤ)) (gApprox J y) N‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hmain hdiff_avg
      _ = ε := by ring

/-- Helper: Step 4 transfer for a fixed bounded weight `w` (when `1 < α`). -/
private lemma step4_transfer_fixed_weight {Y : Type*} [MeasurableSpace Y]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    (T_l : Y ≃ᵐ Y) (hTl : MeasurePreserving T_l μY μY)
    (g : Y → ℤ → ℂ) (gApprox : ℕ → Y → ℤ → ℂ)
    (hdiff : ℕ → Y → ℝ)
    (hdiff_nn : ∀ j y, 0 ≤ hdiff j y)
    (hdiff_int : ∀ j, Integrable (hdiff j) μY)
    (hdiff_sum : Summable (fun j => ∫ y, hdiff j y ∂μY))
    (hdiff_bd : ∀ j y (n : ℕ), 1 ≤ n → ‖g y (n : ℤ) - gApprox j y (n : ℤ)‖ ≤ hdiff j (zpowMap T_l (n : ℤ) y))
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    (happrox_avg : ∀ j : ℕ, ∀ᵐ y ∂μY,
      Tendsto (fun N : ℕ => multAvg w (gApprox j y) N) atTop (nhds 0)) :
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (g y) N) atTop (nhds 0) := by
  have hbirk := ae_eventually_birkhoff_le hTl hdiff_nn hdiff_int hdiff_sum
  have hall_j := ae_all_iff.mpr happrox_avg
  filter_upwards [hbirk, hall_j] with y hy_birk hy_j
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := hy_birk (ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hy_j J)) (ε / 2) (by linarith)
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N ≠ 0 := by omega
  have hdiff_avg : ‖multAvg w (g y) N - multAvg w (gApprox J y) N‖ ≤ ε / 2 := by
    simp only [multAvg, hN0, ↓reduceIte, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [norm_mul]
    have hc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
    rw [hc]
    calc
      ((1 : ℝ) / (N : ℝ)) *
          ‖∑ n ∈ Finset.Icc 1 N, w n * (g y (n : ℤ) - gApprox J y (n : ℤ))‖
          ≤ ((1 : ℝ) / (N : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, ‖w n * (g y (n : ℤ) - gApprox J y (n : ℤ))‖ := by
            gcongr; exact norm_sum_le _ _
      _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, hdiff J (zpowMap T_l (n : ℤ) y) := by
            gcongr with n hn
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hw n) |>.trans
              (hdiff_bd J y n (Finset.mem_Icc.mp hn).1)
      _ ≤ ε / 2 := hJ J le_rfl N hN1
  have hmain : ‖multAvg w (gApprox J y) N‖ < ε / 2 := by
    have := hN₁ N (le_trans (le_max_left _ _) hN)
    simpa [dist_zero_right] using this
  rw [dist_zero_right]
  calc
    ‖multAvg w (g y) N‖
        = ‖multAvg w (gApprox J y) N + (multAvg w (g y) N - multAvg w (gApprox J y) N)‖ := by ring_nf
    _ ≤ ‖multAvg w (gApprox J y) N‖ + ‖multAvg w (g y) N - multAvg w (gApprox J y) N‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hmain hdiff_avg
    _ = ε := by ring

/-- **Theorem 5(a) — Untwisted reduction on arbitrary products and extensions (`thm:gaussian`(a))**:
for any stationary real Gaussian `ℤ^r`-action (`r ≥ 1`) with logarithmic spectral decay of any
exponent `α > 0`, any product `Y₀ = Z × X_dec`, any probability-preserving extension `π : Y → Y₀`
with commuting automorphisms lifting `Q^{v_m} × T^{v_m}`, and slot `l` with `v_l ∉ {0} ∪ {v_m : m ≠ l}`,
and any bounded measurable `f_l : Y₀ → ℂ` with `E[f_l | Z] = 0` and bounded measurable `f_m` (`m ≠ l`):
1. There is a single `μY`-conull set on which:
   - (i) `gowersNorm q N (truncSeq N (prodSeq sys.T f y)) → 0` for every `q ≥ 1`;
   - (ii) `multAvg (fun n => w n) (prodSeq sys.T f y) N → 0` simultaneously for every nilsequence `w`.
2. Moreover, if `1 < α`, then for every fixed bounded weight `w : ℕ → ℂ`,
   `multAvg w (prodSeq sys.T f y) N → 0` for `μY`-almost every `y`. -/
theorem theorem5a_gaussian_reduction_untwisted
    {k r : ℕ} (hr : 1 ≤ r)
    {Z X_dec Y : Type*} [MeasurableSpace Z] [MeasurableSpace X_dec] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ_dec : Measure X_dec} [IsProbabilityMeasure μ_dec]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    {σ_dec : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X_dec μ_dec σ_dec)
    (hdecay : HasLogSpectralDecay σ_dec C₀ α)
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    {π : Y → Z × X_dec} (hπ : MeasurePreserving π μY (ν.prod μ_dec))
    (sys : CommutingMPS Y μY (k + 1)) (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = (actZ.act (Multiplicative.ofAdd (v m)) (π y).1,
      gauss.action.act (Multiplicative.ofAdd (v m)) (π y).2))
    (hvl0 : v l ≠ 0) (hvldist : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (f_l : Z × X_dec → ℂ) (hf_l_meas : Measurable f_l) (hf_l_bdd : ∃ M : ℝ, ∀ p, ‖f_l p‖ ≤ M)
    (hf_l_ce : (ν.prod μ_dec)[f_l | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ν.prod μ_dec] 0)
    (f : Fin (k + 1) → Y → ℂ)
    (hf_meas : ∀ m, m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m, m ≠ l → ∃ M : ℝ, ∀ y, ‖f m y‖ ≤ M)
    (hf_l_eq : ∀ y, f l y = f_l (π y))
    (hHK : HostKraLocalCriterion) :
    (∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (prodSeq sys.T f y))) atTop (nhds 0)) ∧
      (∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq sys.T f y) N) atTop (nhds 0))) ∧
    (1 < α → ∀ (w : ℕ → ℂ), (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
      ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f y) N) atTop (nhds 0)) := by
  classical
  -- Rescale `f_l` and `f m` (`m ≠ l`) to be `1`-bounded (using `M_l` directly in slot `l`)
  rcases hf_l_bdd with ⟨M_l0, hMl0⟩
  let M_l : ℝ := max M_l0 1
  have hMl_pos : 0 < M_l := by positivity
  have hMl_le : ∀ p, ‖f_l p‖ ≤ M_l := fun p => (hMl0 p).trans (le_max_left _ _)
  let M_f : Fin (k + 1) → ℝ := fun m =>
    if hm : m = l then M_l else max (Classical.choose (hf_bdd m hm)) 1
  have hMf_pos : ∀ m, 0 < M_f m := fun m => by
    dsimp only [M_f]; split_ifs <;> positivity
  have hMf_l : M_f l = M_l := by simp [M_f]
  have hMf_le : ∀ m y, ‖f m y‖ ≤ M_f m := fun m y => by
    dsimp only [M_f]
    split_ifs with hm
    · subst hm; rw [hf_l_eq y]; exact hMl_le (π y)
    · exact (Classical.choose_spec (hf_bdd m hm) y).trans (le_max_left _ _)
  let f_l' : Z × X_dec → ℂ := fun p => ((M_l : ℝ)⁻¹ : ℂ) * f_l p
  let f' : Fin (k + 1) → Y → ℂ := fun m y => ((M_f m : ℝ)⁻¹ : ℂ) * f m y
  let scaleC : ℂ := ∏ m : Fin (k + 1), (M_f m : ℂ)
  have hprod_scale : ∀ y n, prodSeq sys.T f y n = scaleC * prodSeq sys.T f' y n := by
    intro y n
    unfold prodSeq f' scaleC
    split_ifs
    · rw [Finset.prod_mul_distrib, ← mul_assoc, ← Finset.prod_mul_distrib]
      have h1 : ∏ m : Fin (k + 1), (M_f m : ℂ) * ((M_f m : ℝ)⁻¹ : ℂ) = 1 :=
        Finset.prod_eq_one fun m _ => by
          have hmne : (M_f m : ℂ) ≠ 0 := by exact_mod_cast (hMf_pos m).ne'
          exact mul_inv_cancel₀ hmne
      rw [h1, one_mul]
    · simp
  have hf_l'_meas : Measurable f_l' := measurable_const.mul hf_l_meas
  have hf_l'_bdd : ∀ p, ‖f_l' p‖ ≤ 1 := fun p => by
    dsimp only [f_l']
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMl_pos.le]
    calc (M_l)⁻¹ * ‖f_l p‖ ≤ (M_l)⁻¹ * M_l := mul_le_mul_of_nonneg_left (hMl_le p) (inv_nonneg.mpr hMl_pos.le)
      _ = 1 := inv_mul_cancel₀ hMl_pos.ne'
  have hf_l'_ce : (ν.prod μ_dec)[f_l' | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ν.prod μ_dec] 0 := by
    have hsmul : f_l' = ((M_l : ℝ)⁻¹ : ℂ) • f_l := rfl
    rw [hsmul]
    filter_upwards [condExp_smul ((M_l : ℝ)⁻¹ : ℂ) f_l (MeasurableSpace.comap Prod.fst inferInstance),
      hf_l_ce] with p hp1 hp2
    simp [hp1, hp2]
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => by
    dsimp only [f']
    by_cases hm : m = l
    · subst hm
      have : (fun y => ((M_f m : ℝ)⁻¹ : ℂ) * f m y) = fun y => ((M_f m : ℝ)⁻¹ : ℂ) * f_l (π y) :=
        funext fun y => by rw [hf_l_eq y]
      rw [this]
      exact measurable_const.mul (hf_l_meas.comp hπ.measurable)
    · exact measurable_const.mul (hf_meas m hm)
  have hf'_bdd : ∀ m y, ‖f' m y‖ ≤ 1 := fun m y => by
    dsimp only [f']
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hMf_pos m).le]
    calc (M_f m)⁻¹ * ‖f m y‖ ≤ (M_f m)⁻¹ * M_f m :=
          mul_le_mul_of_nonneg_left (hMf_le m y) (inv_nonneg.mpr (hMf_pos m).le)
      _ = 1 := inv_mul_cancel₀ (hMf_pos m).ne'
  have hf'_l_eq : ∀ y, f' l y = f_l' (π y) := fun y => by
    simp [f', f_l', hMf_l, hf_l_eq y]
  -- Choose `L_j` of `CenteredProdTerm` with `∫ ‖f_l' - p_j‖ d(ν × μ_dec) < (1/2)^j`
  have hex_approx : ∀ j : ℕ, ∃ L : List (CenteredProdTerm r Z),
      ∫ p, ‖f_l' p - (L.map (evalCenteredTerm gauss · p)).sum‖ ∂(ν.prod μ_dec) < (1 / 2 : ℝ) ^ j :=
    fun j => exists_centeredSum_l1_approx gauss hf_l'_meas hf_l'_bdd hf_l'_ce (by positivity)
  choose L_seq hL_seq using hex_approx
  let p_seq : ℕ → Z × X_dec → ℂ := fun j p => ((L_seq j).map (evalCenteredTerm gauss · p)).sum
  have hp_meas : ∀ j, Measurable (p_seq j) := fun j => by
    dsimp only [p_seq]
    have : ∀ l : List (CenteredProdTerm r Z),
        Measurable (fun p : Z × X_dec => (l.map (evalCenteredTerm gauss · p)).sum) := by
      intro l; induction l with
      | nil => simp [measurable_const]
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; exact (measurable_evalCenteredTerm gauss hd).add ih
    exact this (L_seq j)
  have hp_bdd : ∀ j p, ‖p_seq j p‖ ≤ ((L_seq j).map fun u => ‖u.coeff‖).sum := fun j p => by
    dsimp only [p_seq]
    have : ∀ l : List (CenteredProdTerm r Z),
        ‖(l.map (evalCenteredTerm gauss · p)).sum‖ ≤ (l.map fun u => ‖u.coeff‖).sum := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (norm_add_le _ _).trans (add_le_add (norm_evalCenteredTerm_le gauss hd p) ih)
    exact this (L_seq j)
  let gApprox : ℕ → Y → ℤ → ℂ := fun j y =>
    prodSeq sys.T (Function.update f' l (fun y' => p_seq j (π y'))) y
  let hdiff : ℕ → Y → ℝ := fun j y => ‖f_l' (π y) - p_seq j (π y)‖
  have hdiff_nn : ∀ j y, 0 ≤ hdiff j y := fun _ _ => norm_nonneg _
  have hdiff_int : ∀ j, Integrable (hdiff j) μY := fun j =>
    Integrable.of_bound
      (((hf_l'_meas.comp hπ.measurable).sub ((hp_meas j).comp hπ.measurable)).norm.aestronglyMeasurable)
      (1 + ((L_seq j).map fun u => ‖u.coeff‖).sum) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hf_l'_bdd _) (hp_bdd j _)))
  have hdiff_sum : Summable (fun j => ∫ y, hdiff j y ∂μY) := by
    have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (hdiff_nn j)) (fun j => ?_) hgeom
    have hmap := integral_map (μ := μY) (φ := π) (f := fun p => ‖f_l' p - p_seq j p‖)
      hπ.measurable.aemeasurable ((hf_l'_meas.sub (hp_meas j)).norm.aestronglyMeasurable)
    rw [hπ.map_eq] at hmap
    dsimp only [hdiff]
    rw [← hmap]
    exact (hL_seq j).le
  have hdiff_bd : ∀ j y (n : ℕ), 1 ≤ n →
      ‖prodSeq sys.T f' y (n : ℤ) - gApprox j y (n : ℤ)‖ ≤ hdiff j (zpowMap (sys.T l) (n : ℤ) y) := by
    intro j y n hn
    have hnz : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    simp only [gApprox, prodSeq, hnz, ↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self, hf'_l_eq]
    have hrest :
        ∏ m ∈ Finset.univ.erase l, Function.update f' l (fun y' => p_seq j (π y')) m (zpowMap (sys.T m) (n : ℤ) y) =
        ∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y) :=
      Finset.prod_congr rfl fun m hm => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [hrest, ← sub_mul, norm_mul]
    have hprod_le : ‖∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y)‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => hf'_bdd m _
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le
  -- Single-term properties for each `u : CenteredProdTerm r Z`
  have hterm_part1 : ∀ u : CenteredProdTerm r Z,
      ∀ᵐ y ∂μY,
        (∀ q : ℕ, 1 ≤ q →
          Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N
            (prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y)))
            atTop (nhds 0)) ∧
        (∀ w : ℤ → ℂ, IsNilsequence w →
          Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
            (prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
            atTop (nhds 0)) := by
    intro u
    let fu := Function.update f' l (fun y' => u.a (π y').1 * gaussCenteredExp gauss u.F u.t (π y').2)
    have hfu_meas : ∀ m, Measurable (fu m) := fun m => by
      by_cases hm : m = l
      · subst hm; simp only [fu, Function.update_self]
        exact (u.ha_meas.comp (measurable_fst.comp hπ.measurable)).mul
          ((measurable_gaussCenteredExp gauss u.F u.t).comp (measurable_snd.comp hπ.measurable))
      · simp only [fu, Function.update_of_ne hm]; exact hf'_meas m
    have hfu_bdd : ∀ m y, ‖fu m y‖ ≤ 1 := fun m y => by
      by_cases hm : m = l
      · subst hm; simp only [fu, Function.update_self, norm_mul]
        have h1 := u.ha_bdd (π y).1
        have h2 := norm_gaussCenteredExp_le_one gauss u.F u.t (π y).2
        nlinarith [norm_nonneg (u.a (π y).1), norm_nonneg (gaussCenteredExp gauss u.F u.t (π y).2)]
      · simp only [fu, Function.update_of_ne hm]; exact hf'_bdd m y
    have h1 := step1_product_gowers_untwisted hr gauss hdecay actZ hπ sys v l hlift hvl0 hvldist
      u.F u.t u.a u.ha_meas u.ha_bdd fu hfu_meas hfu_bdd (fun y => by simp [fu])
    have h3 := step3_product_nilsequence_untwisted hr gauss hdecay actZ hπ sys v l hlift hvl0 hvldist
      u.F u.t u.a u.ha_meas u.ha_bdd fu hfu_meas hfu_bdd (fun y => by simp [fu]) hHK
    have hsc : ∀ y n,
        prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y n =
        u.coeff * prodSeq sys.T fu y n := fun y n => by
      have heq : (fun y' => evalCenteredTerm gauss u (π y')) =
          fun y' => u.coeff * (u.a (π y').1 * gaussCenteredExp gauss u.F u.t (π y').2) :=
        funext fun y' => by unfold evalCenteredTerm; ring
      rw [heq]
      exact prodSeq_update_smul sys.T f' l u.coeff _ y n
    filter_upwards [h1, h3] with y hy1 hy3
    constructor
    · intro q hq
      have hlim := (hy1 q hq).const_mul ‖u.coeff‖
      rw [mul_zero] at hlim
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have htrunc : truncSeq N (prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) =
          fun n => u.coeff * truncSeq N (prodSeq sys.T fu y) n := by
        ext n; unfold truncSeq; split_ifs <;> simp [hsc]
      dsimp only
      rw [htrunc, gowersNorm_smul_complex hN hq (IsSupportedOnIcc.truncSeq _ _) u.coeff]
    · intro w hw
      have hlim := (hy3 w hw).const_mul u.coeff
      rw [mul_zero] at hlim
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : N ≠ 0 := by omega
      simp only [multAvg, hN0, ↓reduceIte, hsc]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun n _ => by ring
  -- Combine list terms for each `p_seq j`
  have happrox_part1 : ∀ j : ℕ, ∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q → Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (gApprox j y))) atTop (nhds 0)) ∧
      (∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (gApprox j y) N) atTop (nhds 0)) := by
    intro j
    have hae_mem : ∀ᵐ y ∂μY, ∀ u ∈ L_seq j,
        (∀ q : ℕ, 1 ≤ q →
          Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N
            (prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y)))
            atTop (nhds 0)) ∧
        (∀ w : ℤ → ℂ, IsNilsequence w →
          Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
            (prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
            atTop (nhds 0)) := by
      have : ∀ᵐ y ∂μY, ∀ u ∈ (L_seq j).toFinset,
          (∀ q : ℕ, 1 ≤ q →
            Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N
              (prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y)))
              atTop (nhds 0)) ∧
          (∀ w : ℤ → ℂ, IsNilsequence w →
            Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
              (prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
              atTop (nhds 0)) :=
        (ae_ball_iff (L_seq j).toFinset.countable_toSet).mpr fun u _ => hterm_part1 u
      filter_upwards [this] with y hy u hu
      exact hy u (List.mem_toFinset.mpr hu)
    filter_upwards [hae_mem] with y hy
    constructor
    · intro q hq
      let len := (L_seq j).length
      have hsum_lim : Tendsto (fun N : ℕ =>
          ∑ idx : Fin len, gowersNorm q N (truncSeq N
            (prodSeq sys.T (Function.update f' l
              (fun y' => evalCenteredTerm gauss ((L_seq j).get idx) (π y'))) y))) atTop (nhds 0) :=
        tendsto_finset_sum_zero _ fun idx _ => (hy _ (List.get_mem _ _)).1 q hq
      refine squeeze_zero_norm' ?_ hsum_lim
      refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
      rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _))]
      have htrunc_sum : truncSeq N (gApprox j y) = fun n =>
          ∑ idx : Fin len, truncSeq N (prodSeq sys.T (Function.update f' l
            (fun y' => evalCenteredTerm gauss ((L_seq j).get idx) (π y'))) y) n := by
        ext n
        dsimp only [gApprox, p_seq]
        unfold truncSeq
        split_ifs
        · rw [prodSeq_update_list_sum, list_map_sum_eq_fin_sum]
        · simp
      rw [htrunc_sum]
      exact gowersNorm_finset_sum_le_gen hN hq Finset.univ _ fun _ _ => IsSupportedOnIcc.truncSeq _ _
    · intro w hw
      let len := (L_seq j).length
      have hsum_lim : Tendsto (fun N : ℕ =>
          ∑ idx : Fin len, multAvg (fun n => w (n : ℤ))
            (prodSeq sys.T (Function.update f' l
              (fun y' => evalCenteredTerm gauss ((L_seq j).get idx) (π y'))) y) N) atTop (nhds 0) :=
        tendsto_finset_sum_zero _ fun idx _ => (hy _ (List.get_mem _ _)).2 w hw
      refine hsum_lim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : N ≠ 0 := by omega
      simp only [multAvg, hN0, ↓reduceIte, gApprox, p_seq]
      have hpt : ∀ n : ℕ, prodSeq sys.T (Function.update f' l
          (fun y' => ((L_seq j).map (evalCenteredTerm gauss · (π y'))).sum)) y (n : ℤ) =
        ∑ idx : Fin len, prodSeq sys.T (Function.update f' l
          (fun y' => evalCenteredTerm gauss ((L_seq j).get idx) (π y'))) y (n : ℤ) := fun n => by
        rw [prodSeq_update_list_sum, list_map_sum_eq_fin_sum]
      simp_rw [hpt, Finset.mul_sum]
      exact Finset.sum_comm
  -- Transfer part (1) to `f'` and rescale back to `f`
  constructor
  · have htr := step4_transfer_from_approx (sys.T l) (sys.mp l) (prodSeq sys.T f')
      (norm_prodSeq_le sys.T hf'_bdd) gApprox hdiff hdiff_nn hdiff_int hdiff_sum hdiff_bd happrox_part1
    filter_upwards [htr] with y ⟨hy1, hy2⟩
    constructor
    · intro q hq
      have hlim := (hy1 q hq).const_mul ‖scaleC‖
      rw [mul_zero] at hlim
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have htrunc : truncSeq N (prodSeq sys.T f y) =
          fun n => scaleC * truncSeq N (prodSeq sys.T f' y) n := by
        ext n; unfold truncSeq; split_ifs <;> simp [hprod_scale]
      dsimp only
      rw [htrunc, gowersNorm_smul_complex hN hq (IsSupportedOnIcc.truncSeq _ _) scaleC]
    · intro w hw
      have hlim := (hy2 w hw).const_mul scaleC
      rw [mul_zero] at hlim
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : N ≠ 0 := by omega
      simp only [multAvg, hN0, ↓reduceIte, hprod_scale]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun n _ => by ring
  · -- Part (2): `1 < α`, fixed bounded weight `w`
    intro hα1 w ⟨W0, hW0⟩
    let W : ℝ := max W0 1
    have hW_pos : 0 < W := by positivity
    let w' : ℕ → ℂ := fun n => ((W : ℝ)⁻¹ : ℂ) * w n
    have hw'_bdd : ∀ n, ‖w' n‖ ≤ 1 := fun n => by
      dsimp only [w']
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hW_pos.le]
      calc W⁻¹ * ‖w n‖ ≤ W⁻¹ * W := mul_le_mul_of_nonneg_left ((hW0 n).trans (le_max_left _ _))
            (inv_nonneg.mpr hW_pos.le)
        _ = 1 := inv_mul_cancel₀ hW_pos.ne'
    have hterm_part2 : ∀ u : CenteredProdTerm r Z,
        ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w'
          (prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
          atTop (nhds 0) := by
      intro u
      let fu := Function.update f' l (fun y' => u.a (π y').1 * gaussCenteredExp gauss u.F u.t (π y').2)
      have hfu_meas : ∀ m, Measurable (fu m) := fun m => by
        by_cases hm : m = l
        · subst hm; simp only [fu, Function.update_self]
          exact (u.ha_meas.comp (measurable_fst.comp hπ.measurable)).mul
            ((measurable_gaussCenteredExp gauss u.F u.t).comp (measurable_snd.comp hπ.measurable))
        · simp only [fu, Function.update_of_ne hm]; exact hf'_meas m
      have hfu_bdd : ∀ m y, ‖fu m y‖ ≤ 1 := fun m y => by
        by_cases hm : m = l
        · subst hm; simp only [fu, Function.update_self, norm_mul]
          have h1 := u.ha_bdd (π y).1
          have h2 := norm_gaussCenteredExp_le_one gauss u.F u.t (π y).2
          nlinarith [norm_nonneg (u.a (π y).1), norm_nonneg (gaussCenteredExp gauss u.F u.t (π y).2)]
        · simp only [fu, Function.update_of_ne hm]; exact hf'_bdd m y
      have h2 := step2_product_avg_untwisted hr gauss hdecay hα1 actZ hπ sys v l hlift hvl0 hvldist
        u.F u.t u.a u.ha_meas u.ha_bdd fu hfu_meas hfu_bdd (fun y => by simp [fu]) w' hw'_bdd
      have hsc : ∀ y n,
          prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y n =
          u.coeff * prodSeq sys.T fu y n := fun y n => by
        have heq : (fun y' => evalCenteredTerm gauss u (π y')) =
            fun y' => u.coeff * (u.a (π y').1 * gaussCenteredExp gauss u.F u.t (π y').2) :=
          funext fun y' => by unfold evalCenteredTerm; ring
        rw [heq]
        exact prodSeq_update_smul sys.T f' l u.coeff _ y n
      filter_upwards [h2] with y hy
      have hlim := hy.const_mul u.coeff
      rw [mul_zero] at hlim
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : N ≠ 0 := by omega
      simp only [multAvg, hN0, ↓reduceIte, hsc]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun n _ => by ring
    have happrox_part2 : ∀ j : ℕ, ∀ᵐ y ∂μY,
        Tendsto (fun N : ℕ => multAvg w' (gApprox j y) N) atTop (nhds 0) := by
      intro j
      have hae_mem : ∀ᵐ y ∂μY, ∀ u ∈ L_seq j,
          Tendsto (fun N : ℕ => multAvg w'
            (prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
            atTop (nhds 0) := by
        have : ∀ᵐ y ∂μY, ∀ u ∈ (L_seq j).toFinset,
            Tendsto (fun N : ℕ => multAvg w'
              (prodSeq sys.T (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
              atTop (nhds 0) :=
          (ae_ball_iff (L_seq j).toFinset.countable_toSet).mpr fun u _ => hterm_part2 u
        filter_upwards [this] with y hy u hu; exact hy u (List.mem_toFinset.mpr hu)
      filter_upwards [hae_mem] with y hy
      let len := (L_seq j).length
      have hsum_lim : Tendsto (fun N : ℕ =>
          ∑ idx : Fin len, multAvg w'
            (prodSeq sys.T (Function.update f' l
              (fun y' => evalCenteredTerm gauss ((L_seq j).get idx) (π y'))) y) N) atTop (nhds 0) :=
        tendsto_finset_sum_zero _ fun idx _ => hy _ (List.get_mem _ _)
      refine hsum_lim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : N ≠ 0 := by omega
      simp only [multAvg, hN0, ↓reduceIte, gApprox, p_seq]
      have hpt : ∀ n : ℕ, prodSeq sys.T (Function.update f' l
          (fun y' => ((L_seq j).map (evalCenteredTerm gauss · (π y'))).sum)) y (n : ℤ) =
        ∑ idx : Fin len, prodSeq sys.T (Function.update f' l
          (fun y' => evalCenteredTerm gauss ((L_seq j).get idx) (π y'))) y (n : ℤ) := fun n => by
        rw [prodSeq_update_list_sum, list_map_sum_eq_fin_sum]
      simp_rw [hpt, Finset.mul_sum]
      exact Finset.sum_comm
    have htr2 := step4_transfer_fixed_weight (sys.T l) (sys.mp l) (prodSeq sys.T f') gApprox
      hdiff hdiff_nn hdiff_int hdiff_sum hdiff_bd w' hw'_bdd happrox_part2
    filter_upwards [htr2] with y hy
    have hlim := hy.const_mul ((W : ℂ) * scaleC)
    rw [mul_zero] at hlim
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    have hN0 : N ≠ 0 := by omega
    simp only [multAvg, hN0, ↓reduceIte, hprod_scale, w']
    have hWne : (W : ℂ) ≠ 0 := by exact_mod_cast hW_pos.ne'
    have hterm : ∀ n : ℕ,
        ((W : ℂ) * scaleC) * ((((W : ℝ)⁻¹ : ℂ) * w n) * prodSeq sys.T f' y (n : ℤ)) =
        w n * (scaleC * prodSeq sys.T f' y (n : ℤ)) := fun n => by
      calc (W : ℂ) * scaleC * ((W : ℂ)⁻¹ * w n * prodSeq sys.T f' y (n : ℤ))
          = ((W : ℂ) * (W : ℂ)⁻¹) * (w n * (scaleC * prodSeq sys.T f' y (n : ℤ))) := by ring
        _ = 1 * (w n * (scaleC * prodSeq sys.T f' y (n : ℤ))) := by rw [mul_inv_cancel₀ hWne]
        _ = w n * (scaleC * prodSeq sys.T f' y (n : ℤ)) := one_mul _
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun n _ => hterm n

/-- **Theorem 5(a) — One-ratio unitary-cocycle twisted reduction (`thm:gaussian`(a))**:
counterpart of `theorem5a_gaussian_reduction_untwisted` for `twistedProdSeq` with
distinct indices `i, j, l` (`i ≠ j`, `i ≠ l`, `j ≠ l`) and a measurable unitary cocycle
`A : Y → U(d)` along `T_i T_j^{-1}` with matrix entry `(ia, ib)`. -/
theorem theorem5a_gaussian_reduction_twisted
    {k r d : ℕ} (hr : 1 ≤ r)
    {Z X_dec Y : Type*} [MeasurableSpace Z] [MeasurableSpace X_dec] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ_dec : Measure X_dec} [IsProbabilityMeasure μ_dec]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    {σ_dec : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X_dec μ_dec σ_dec)
    (hdecay : HasLogSpectralDecay σ_dec C₀ α)
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    {π : Y → Z × X_dec} (hπ : MeasurePreserving π μY (ν.prod μ_dec))
    (sys : CommutingMPS Y μY (k + 1)) (v : Fin (k + 1) → Fin r → ℤ)
    (l i j : Fin (k + 1)) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hlift : ∀ m y, π (sys.T m y) = (actZ.act (Multiplicative.ofAdd (v m)) (π y).1,
      gauss.action.act (Multiplicative.ofAdd (v m)) (π y).2))
    (hvl0 : v l ≠ 0) (hvldist : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (A : Y → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A) (ia ib : Fin d)
    (f_l : Z × X_dec → ℂ) (hf_l_meas : Measurable f_l) (hf_l_bdd : ∃ M : ℝ, ∀ p, ‖f_l p‖ ≤ M)
    (hf_l_ce : (ν.prod μ_dec)[f_l | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ν.prod μ_dec] 0)
    (f : Fin (k + 1) → Y → ℂ)
    (hf_meas : ∀ m, m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m, m ≠ l → ∃ M : ℝ, ∀ y, ‖f m y‖ ≤ M)
    (hf_l_eq : ∀ y, f l y = f_l (π y))
    (hHK : HostKraLocalCriterion) :
    (∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N
          (twistedProdSeq sys.T i j A ia ib f y))) atTop (nhds 0)) ∧
      (∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
          (twistedProdSeq sys.T i j A ia ib f y) N) atTop (nhds 0))) ∧
    (1 < α → ∀ (w : ℕ → ℂ), (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
      ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w
        (twistedProdSeq sys.T i j A ia ib f y) N) atTop (nhds 0)) := by
  classical
  rcases hf_l_bdd with ⟨M_l0, hMl0⟩
  let M_l : ℝ := max M_l0 1
  have hMl_pos : 0 < M_l := by positivity
  have hMl_le : ∀ p, ‖f_l p‖ ≤ M_l := fun p => (hMl0 p).trans (le_max_left _ _)
  let M_f : Fin (k + 1) → ℝ := fun m =>
    if hm : m = l then M_l else max (Classical.choose (hf_bdd m hm)) 1
  have hMf_pos : ∀ m, 0 < M_f m := fun m => by
    dsimp only [M_f]; split_ifs <;> positivity
  have hMf_l : M_f l = M_l := by simp [M_f]
  have hMf_le : ∀ m y, ‖f m y‖ ≤ M_f m := fun m y => by
    dsimp only [M_f]
    split_ifs with hm
    · subst hm; rw [hf_l_eq y]; exact hMl_le (π y)
    · exact (Classical.choose_spec (hf_bdd m hm) y).trans (le_max_left _ _)
  let f_l' : Z × X_dec → ℂ := fun p => ((M_l : ℝ)⁻¹ : ℂ) * f_l p
  let f' : Fin (k + 1) → Y → ℂ := fun m y => ((M_f m : ℝ)⁻¹ : ℂ) * f m y
  let scaleC : ℂ := ∏ m : Fin (k + 1), (M_f m : ℂ)
  have hprod_scale : ∀ y n,
      twistedProdSeq sys.T i j A ia ib f y n = scaleC * twistedProdSeq sys.T i j A ia ib f' y n := by
    intro y n
    unfold twistedProdSeq f' scaleC
    split_ifs
    · rw [Finset.prod_mul_distrib, mul_left_comm (∏ m : Fin (k + 1), (M_f m : ℂ)),
        ← mul_assoc (∏ m : Fin (k + 1), (M_f m : ℂ)), ← Finset.prod_mul_distrib]
      have h1 : ∏ m : Fin (k + 1), (M_f m : ℂ) * ((M_f m : ℝ)⁻¹ : ℂ) = 1 :=
        Finset.prod_eq_one fun m _ => by
          have hmne : (M_f m : ℂ) ≠ 0 := by exact_mod_cast (hMf_pos m).ne'
          exact mul_inv_cancel₀ hmne
      rw [h1, one_mul]
    · simp
  have hf_l'_meas : Measurable f_l' := measurable_const.mul hf_l_meas
  have hf_l'_bdd : ∀ p, ‖f_l' p‖ ≤ 1 := fun p => by
    dsimp only [f_l']
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMl_pos.le]
    calc (M_l)⁻¹ * ‖f_l p‖ ≤ (M_l)⁻¹ * M_l := mul_le_mul_of_nonneg_left (hMl_le p) (inv_nonneg.mpr hMl_pos.le)
      _ = 1 := inv_mul_cancel₀ hMl_pos.ne'
  have hf_l'_ce : (ν.prod μ_dec)[f_l' | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ν.prod μ_dec] 0 := by
    have hsmul : f_l' = ((M_l : ℝ)⁻¹ : ℂ) • f_l := rfl
    rw [hsmul]
    filter_upwards [condExp_smul ((M_l : ℝ)⁻¹ : ℂ) f_l (MeasurableSpace.comap Prod.fst inferInstance),
      hf_l_ce] with p hp1 hp2
    simp [hp1, hp2]
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => by
    dsimp only [f']
    by_cases hm : m = l
    · subst hm
      have : (fun y => ((M_f m : ℝ)⁻¹ : ℂ) * f m y) = fun y => ((M_f m : ℝ)⁻¹ : ℂ) * f_l (π y) :=
        funext fun y => by rw [hf_l_eq y]
      rw [this]
      exact measurable_const.mul (hf_l_meas.comp hπ.measurable)
    · exact measurable_const.mul (hf_meas m hm)
  have hf'_bdd : ∀ m y, ‖f' m y‖ ≤ 1 := fun m y => by
    dsimp only [f']
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hMf_pos m).le]
    calc (M_f m)⁻¹ * ‖f m y‖ ≤ (M_f m)⁻¹ * M_f m :=
          mul_le_mul_of_nonneg_left (hMf_le m y) (inv_nonneg.mpr (hMf_pos m).le)
      _ = 1 := inv_mul_cancel₀ (hMf_pos m).ne'
  have hf'_l_eq : ∀ y, f' l y = f_l' (π y) := fun y => by
    simp [f', f_l', hMf_l, hf_l_eq y]
  have htw_bdd : ∀ y n, ‖twistedProdSeq sys.T i j A ia ib f' y n‖ ≤ 1 := by
    intro y n
    unfold twistedProdSeq
    split_ifs
    · rw [norm_mul, norm_prod]
      have h1 := norm_unitary_entry_le_one
        (cocycleIterate ((sys.T j).symm.trans (sys.T i)) A n.toNat (zpowMap (sys.T j) n y)) ia ib
      have h2 : ∏ m : Fin (k + 1), ‖f' m (zpowMap (sys.T m) n y)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => hf'_bdd m _
      nlinarith [norm_nonneg ((cocycleIterate ((sys.T j).symm.trans (sys.T i)) A n.toNat
          (zpowMap (sys.T j) n y)).1 ia ib), Finset.prod_nonneg (s := Finset.univ)
            (f := fun m : Fin (k + 1) => ‖f' m (zpowMap (sys.T m) n y)‖) (fun _ _ => norm_nonneg _)]
    · simp
  have hex_approx : ∀ idx : ℕ, ∃ L : List (CenteredProdTerm r Z),
      ∫ p, ‖f_l' p - (L.map (evalCenteredTerm gauss · p)).sum‖ ∂(ν.prod μ_dec) < (1 / 2 : ℝ) ^ idx :=
    fun idx => exists_centeredSum_l1_approx gauss hf_l'_meas hf_l'_bdd hf_l'_ce (by positivity)
  choose L_seq hL_seq using hex_approx
  let p_seq : ℕ → Z × X_dec → ℂ := fun idx p => ((L_seq idx).map (evalCenteredTerm gauss · p)).sum
  have hp_meas : ∀ idx, Measurable (p_seq idx) := fun idx => by
    dsimp only [p_seq]
    have : ∀ l : List (CenteredProdTerm r Z),
        Measurable (fun p : Z × X_dec => (l.map (evalCenteredTerm gauss · p)).sum) := by
      intro l; induction l with
      | nil => simp [measurable_const]
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; exact (measurable_evalCenteredTerm gauss hd).add ih
    exact this (L_seq idx)
  have hp_bdd : ∀ idx p, ‖p_seq idx p‖ ≤ ((L_seq idx).map fun u => ‖u.coeff‖).sum := fun idx p => by
    dsimp only [p_seq]
    have : ∀ l : List (CenteredProdTerm r Z),
        ‖(l.map (evalCenteredTerm gauss · p)).sum‖ ≤ (l.map fun u => ‖u.coeff‖).sum := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (norm_add_le _ _).trans (add_le_add (norm_evalCenteredTerm_le gauss hd p) ih)
    exact this (L_seq idx)
  let gApprox : ℕ → Y → ℤ → ℂ := fun idx y =>
    twistedProdSeq sys.T i j A ia ib (Function.update f' l (fun y' => p_seq idx (π y'))) y
  let hdiff : ℕ → Y → ℝ := fun idx y => ‖f_l' (π y) - p_seq idx (π y)‖
  have hdiff_nn : ∀ idx y, 0 ≤ hdiff idx y := fun _ _ => norm_nonneg _
  have hdiff_int : ∀ idx, Integrable (hdiff idx) μY := fun idx =>
    Integrable.of_bound
      (((hf_l'_meas.comp hπ.measurable).sub ((hp_meas idx).comp hπ.measurable)).norm.aestronglyMeasurable)
      (1 + ((L_seq idx).map fun u => ‖u.coeff‖).sum) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hf_l'_bdd _) (hp_bdd idx _)))
  have hdiff_sum : Summable (fun idx => ∫ y, hdiff idx y ∂μY) := by
    have hgeom : Summable (fun idx : ℕ => (1 / 2 : ℝ) ^ idx) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun idx => integral_nonneg (hdiff_nn idx)) (fun idx => ?_) hgeom
    have hmap := integral_map (μ := μY) (φ := π) (f := fun p => ‖f_l' p - p_seq idx p‖)
      hπ.measurable.aemeasurable ((hf_l'_meas.sub (hp_meas idx)).norm.aestronglyMeasurable)
    rw [hπ.map_eq] at hmap
    dsimp only [hdiff]
    rw [← hmap]
    exact (hL_seq idx).le
  have hdiff_bd : ∀ idx y (n : ℕ), 1 ≤ n →
      ‖twistedProdSeq sys.T i j A ia ib f' y (n : ℤ) - gApprox idx y (n : ℤ)‖ ≤
        hdiff idx (zpowMap (sys.T l) (n : ℤ) y) := by
    intro idx y n hn
    have hnz : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    simp only [gApprox, twistedProdSeq, hnz, ↓reduceIte]
    rw [← mul_sub, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self, hf'_l_eq]
    have hrest :
        ∏ m ∈ Finset.univ.erase l,
          Function.update f' l (fun y' => p_seq idx (π y')) m (zpowMap (sys.T m) (n : ℤ) y) =
        ∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y) :=
      Finset.prod_congr rfl fun m hm => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [hrest, ← sub_mul, norm_mul, norm_mul]
    have hcoc_le : ‖(cocycleIterate ((sys.T j).symm.trans (sys.T i)) A (n : ℤ).toNat
        (zpowMap (sys.T j) (n : ℤ) y)).1 ia ib‖ ≤ 1 := norm_unitary_entry_le_one _ ia ib
    have hprod_le : ‖∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y)‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => hf'_bdd m _
    calc
      ‖(cocycleIterate ((sys.T j).symm.trans (sys.T i)) A (n : ℤ).toNat
            (zpowMap (sys.T j) (n : ℤ) y)).1 ia ib‖ *
          (hdiff idx (zpowMap (sys.T l) (n : ℤ) y) *
            ‖∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y)‖)
          ≤ 1 * (hdiff idx (zpowMap (sys.T l) (n : ℤ) y) * 1) :=
            mul_le_mul hcoc_le (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = hdiff idx (zpowMap (sys.T l) (n : ℤ) y) := by ring
  have hterm_part1 : ∀ u : CenteredProdTerm r Z,
      ∀ᵐ y ∂μY,
        (∀ q : ℕ, 1 ≤ q →
          Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N
            (twistedProdSeq sys.T i j A ia ib
              (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y)))
            atTop (nhds 0)) ∧
        (∀ w : ℤ → ℂ, IsNilsequence w →
          Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
            (twistedProdSeq sys.T i j A ia ib
              (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
            atTop (nhds 0)) := by
    intro u
    let fu := Function.update f' l (fun y' => u.a (π y').1 * gaussCenteredExp gauss u.F u.t (π y').2)
    have hfu_meas : ∀ m, Measurable (fu m) := fun m => by
      by_cases hm : m = l
      · subst hm; simp only [fu, Function.update_self]
        exact (u.ha_meas.comp (measurable_fst.comp hπ.measurable)).mul
          ((measurable_gaussCenteredExp gauss u.F u.t).comp (measurable_snd.comp hπ.measurable))
      · simp only [fu, Function.update_of_ne hm]; exact hf'_meas m
    have hfu_bdd : ∀ m y, ‖fu m y‖ ≤ 1 := fun m y => by
      by_cases hm : m = l
      · subst hm; simp only [fu, Function.update_self, norm_mul]
        have h1 := u.ha_bdd (π y).1
        have h2 := norm_gaussCenteredExp_le_one gauss u.F u.t (π y).2
        nlinarith [norm_nonneg (u.a (π y).1), norm_nonneg (gaussCenteredExp gauss u.F u.t (π y).2)]
      · simp only [fu, Function.update_of_ne hm]; exact hf'_bdd m y
    have h1 := step1_product_gowers_twisted hr gauss hdecay actZ hπ sys v l i j hij hil hjl
      hlift hvl0 hvldist A hA ia ib u.F u.t u.a u.ha_meas u.ha_bdd fu hfu_meas hfu_bdd
      (fun y => by simp [fu])
    have h3 := step3_product_nilsequence_twisted hr gauss hdecay actZ hπ sys v l i j hij hil hjl
      hlift hvl0 hvldist A hA ia ib u.F u.t u.a u.ha_meas u.ha_bdd fu hfu_meas hfu_bdd
      (fun y => by simp [fu]) hHK
    have hsc : ∀ y n,
        twistedProdSeq sys.T i j A ia ib
          (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y n =
        u.coeff * twistedProdSeq sys.T i j A ia ib fu y n := fun y n => by
      have heq : (fun y' => evalCenteredTerm gauss u (π y')) =
          fun y' => u.coeff * (u.a (π y').1 * gaussCenteredExp gauss u.F u.t (π y').2) :=
        funext fun y' => by unfold evalCenteredTerm; ring
      rw [heq]
      exact twistedProdSeq_update_smul sys.T i j l A ia ib f' u.coeff _ y n
    filter_upwards [h1, h3] with y hy1 hy3
    constructor
    · intro q hq
      have hlim := (hy1 q hq).const_mul ‖u.coeff‖
      rw [mul_zero] at hlim
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have htrunc : truncSeq N (twistedProdSeq sys.T i j A ia ib
          (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) =
          fun n => u.coeff * truncSeq N (twistedProdSeq sys.T i j A ia ib fu y) n := by
        ext n; unfold truncSeq; split_ifs <;> simp [hsc]
      dsimp only
      rw [htrunc, gowersNorm_smul_complex hN hq (IsSupportedOnIcc.truncSeq _ _) u.coeff]
    · intro w hw
      have hlim := (hy3 w hw).const_mul u.coeff
      rw [mul_zero] at hlim
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : N ≠ 0 := by omega
      simp only [multAvg, hN0, ↓reduceIte, hsc]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun n _ => by ring
  have happrox_part1 : ∀ idx : ℕ, ∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q → Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (gApprox idx y))) atTop (nhds 0)) ∧
      (∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (gApprox idx y) N) atTop (nhds 0)) := by
    intro idx
    have hae_mem : ∀ᵐ y ∂μY, ∀ u ∈ L_seq idx,
        (∀ q : ℕ, 1 ≤ q →
          Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N
            (twistedProdSeq sys.T i j A ia ib
              (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y)))
            atTop (nhds 0)) ∧
        (∀ w : ℤ → ℂ, IsNilsequence w →
          Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
            (twistedProdSeq sys.T i j A ia ib
              (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
            atTop (nhds 0)) := by
      have : ∀ᵐ y ∂μY, ∀ u ∈ (L_seq idx).toFinset,
          (∀ q : ℕ, 1 ≤ q →
            Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N
              (twistedProdSeq sys.T i j A ia ib
                (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y)))
              atTop (nhds 0)) ∧
          (∀ w : ℤ → ℂ, IsNilsequence w →
            Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
              (twistedProdSeq sys.T i j A ia ib
                (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
              atTop (nhds 0)) :=
        (ae_ball_iff (L_seq idx).toFinset.countable_toSet).mpr fun u _ => hterm_part1 u
      filter_upwards [this] with y hy u hu; exact hy u (List.mem_toFinset.mpr hu)
    filter_upwards [hae_mem] with y hy
    constructor
    · intro q hq
      let len := (L_seq idx).length
      have hsum_lim : Tendsto (fun N : ℕ =>
          ∑ pos : Fin len, gowersNorm q N (truncSeq N
            (twistedProdSeq sys.T i j A ia ib (Function.update f' l
              (fun y' => evalCenteredTerm gauss ((L_seq idx).get pos) (π y'))) y))) atTop (nhds 0) :=
        tendsto_finset_sum_zero _ fun pos _ => (hy _ (List.get_mem _ _)).1 q hq
      refine squeeze_zero_norm' ?_ hsum_lim
      refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
      rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _))]
      have htrunc_sum : truncSeq N (gApprox idx y) = fun n =>
          ∑ pos : Fin len, truncSeq N (twistedProdSeq sys.T i j A ia ib (Function.update f' l
            (fun y' => evalCenteredTerm gauss ((L_seq idx).get pos) (π y'))) y) n := by
        ext n
        dsimp only [gApprox, p_seq]
        unfold truncSeq
        split_ifs
        · rw [twistedProdSeq_update_list_sum, list_map_sum_eq_fin_sum]
        · simp
      rw [htrunc_sum]
      exact gowersNorm_finset_sum_le_gen hN hq Finset.univ _ fun _ _ => IsSupportedOnIcc.truncSeq _ _
    · intro w hw
      let len := (L_seq idx).length
      have hsum_lim : Tendsto (fun N : ℕ =>
          ∑ pos : Fin len, multAvg (fun n => w (n : ℤ))
            (twistedProdSeq sys.T i j A ia ib (Function.update f' l
              (fun y' => evalCenteredTerm gauss ((L_seq idx).get pos) (π y'))) y) N) atTop (nhds 0) :=
        tendsto_finset_sum_zero _ fun pos _ => (hy _ (List.get_mem _ _)).2 w hw
      refine hsum_lim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : N ≠ 0 := by omega
      simp only [multAvg, hN0, ↓reduceIte, gApprox, p_seq]
      have hpt : ∀ n : ℕ, twistedProdSeq sys.T i j A ia ib (Function.update f' l
          (fun y' => ((L_seq idx).map (evalCenteredTerm gauss · (π y'))).sum)) y (n : ℤ) =
        ∑ pos : Fin len, twistedProdSeq sys.T i j A ia ib (Function.update f' l
          (fun y' => evalCenteredTerm gauss ((L_seq idx).get pos) (π y'))) y (n : ℤ) := fun n => by
        rw [twistedProdSeq_update_list_sum, list_map_sum_eq_fin_sum]
      simp_rw [hpt, Finset.mul_sum]
      exact Finset.sum_comm
  constructor
  · have htr := step4_transfer_from_approx (sys.T l) (sys.mp l)
      (twistedProdSeq sys.T i j A ia ib f') htw_bdd gApprox hdiff hdiff_nn hdiff_int hdiff_sum
      hdiff_bd happrox_part1
    filter_upwards [htr] with y ⟨hy1, hy2⟩
    constructor
    · intro q hq
      have hlim := (hy1 q hq).const_mul ‖scaleC‖
      rw [mul_zero] at hlim
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have htrunc : truncSeq N (twistedProdSeq sys.T i j A ia ib f y) =
          fun n => scaleC * truncSeq N (twistedProdSeq sys.T i j A ia ib f' y) n := by
        ext n; unfold truncSeq; split_ifs <;> simp [hprod_scale]
      dsimp only
      rw [htrunc, gowersNorm_smul_complex hN hq (IsSupportedOnIcc.truncSeq _ _) scaleC]
    · intro w hw
      have hlim := (hy2 w hw).const_mul scaleC
      rw [mul_zero] at hlim
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : N ≠ 0 := by omega
      simp only [multAvg, hN0, ↓reduceIte, hprod_scale]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun n _ => by ring
  · intro hα1 w ⟨W0, hW0⟩
    let W : ℝ := max W0 1
    have hW_pos : 0 < W := by positivity
    let w' : ℕ → ℂ := fun n => ((W : ℝ)⁻¹ : ℂ) * w n
    have hw'_bdd : ∀ n, ‖w' n‖ ≤ 1 := fun n => by
      dsimp only [w']
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hW_pos.le]
      calc W⁻¹ * ‖w n‖ ≤ W⁻¹ * W := mul_le_mul_of_nonneg_left ((hW0 n).trans (le_max_left _ _))
            (inv_nonneg.mpr hW_pos.le)
        _ = 1 := inv_mul_cancel₀ hW_pos.ne'
    have hterm_part2 : ∀ u : CenteredProdTerm r Z,
        ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w'
          (twistedProdSeq sys.T i j A ia ib
            (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
          atTop (nhds 0) := by
      intro u
      let fu := Function.update f' l (fun y' => u.a (π y').1 * gaussCenteredExp gauss u.F u.t (π y').2)
      have hfu_meas : ∀ m, Measurable (fu m) := fun m => by
        by_cases hm : m = l
        · subst hm; simp only [fu, Function.update_self]
          exact (u.ha_meas.comp (measurable_fst.comp hπ.measurable)).mul
            ((measurable_gaussCenteredExp gauss u.F u.t).comp (measurable_snd.comp hπ.measurable))
        · simp only [fu, Function.update_of_ne hm]; exact hf'_meas m
      have hfu_bdd : ∀ m y, ‖fu m y‖ ≤ 1 := fun m y => by
        by_cases hm : m = l
        · subst hm; simp only [fu, Function.update_self, norm_mul]
          have h1 := u.ha_bdd (π y).1
          have h2 := norm_gaussCenteredExp_le_one gauss u.F u.t (π y).2
          nlinarith [norm_nonneg (u.a (π y).1), norm_nonneg (gaussCenteredExp gauss u.F u.t (π y).2)]
        · simp only [fu, Function.update_of_ne hm]; exact hf'_bdd m y
      have h2 := step2_product_avg_twisted hr gauss hdecay hα1 actZ hπ sys v l i j hij hil hjl
        hlift hvl0 hvldist A hA ia ib u.F u.t u.a u.ha_meas u.ha_bdd fu hfu_meas hfu_bdd
        (fun y => by simp [fu]) w' hw'_bdd
      have hsc : ∀ y n,
          twistedProdSeq sys.T i j A ia ib
            (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y n =
          u.coeff * twistedProdSeq sys.T i j A ia ib fu y n := fun y n => by
        have heq : (fun y' => evalCenteredTerm gauss u (π y')) =
            fun y' => u.coeff * (u.a (π y').1 * gaussCenteredExp gauss u.F u.t (π y').2) :=
          funext fun y' => by unfold evalCenteredTerm; ring
        rw [heq]
        exact twistedProdSeq_update_smul sys.T i j l A ia ib f' u.coeff _ y n
      filter_upwards [h2] with y hy
      have hlim := hy.const_mul u.coeff
      rw [mul_zero] at hlim
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : N ≠ 0 := by omega
      simp only [multAvg, hN0, ↓reduceIte, hsc]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun n _ => by ring
    have happrox_part2 : ∀ idx : ℕ, ∀ᵐ y ∂μY,
        Tendsto (fun N : ℕ => multAvg w' (gApprox idx y) N) atTop (nhds 0) := by
      intro idx
      have hae_mem : ∀ᵐ y ∂μY, ∀ u ∈ L_seq idx,
          Tendsto (fun N : ℕ => multAvg w'
            (twistedProdSeq sys.T i j A ia ib
              (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
            atTop (nhds 0) := by
        have : ∀ᵐ y ∂μY, ∀ u ∈ (L_seq idx).toFinset,
            Tendsto (fun N : ℕ => multAvg w'
              (twistedProdSeq sys.T i j A ia ib
                (Function.update f' l (fun y' => evalCenteredTerm gauss u (π y'))) y) N)
              atTop (nhds 0) :=
          (ae_ball_iff (L_seq idx).toFinset.countable_toSet).mpr fun u _ => hterm_part2 u
        filter_upwards [this] with y hy u hu; exact hy u (List.mem_toFinset.mpr hu)
      filter_upwards [hae_mem] with y hy
      let len := (L_seq idx).length
      have hsum_lim : Tendsto (fun N : ℕ =>
          ∑ pos : Fin len, multAvg w'
            (twistedProdSeq sys.T i j A ia ib (Function.update f' l
              (fun y' => evalCenteredTerm gauss ((L_seq idx).get pos) (π y'))) y) N) atTop (nhds 0) :=
        tendsto_finset_sum_zero _ fun pos _ => hy _ (List.get_mem _ _)
      refine hsum_lim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN0 : N ≠ 0 := by omega
      simp only [multAvg, hN0, ↓reduceIte, gApprox, p_seq]
      have hpt : ∀ n : ℕ, twistedProdSeq sys.T i j A ia ib (Function.update f' l
          (fun y' => ((L_seq idx).map (evalCenteredTerm gauss · (π y'))).sum)) y (n : ℤ) =
        ∑ pos : Fin len, twistedProdSeq sys.T i j A ia ib (Function.update f' l
          (fun y' => evalCenteredTerm gauss ((L_seq idx).get pos) (π y'))) y (n : ℤ) := fun n => by
        rw [twistedProdSeq_update_list_sum, list_map_sum_eq_fin_sum]
      simp_rw [hpt, Finset.mul_sum]
      exact Finset.sum_comm
    have htr2 := step4_transfer_fixed_weight (sys.T l) (sys.mp l)
      (twistedProdSeq sys.T i j A ia ib f') gApprox
      hdiff hdiff_nn hdiff_int hdiff_sum hdiff_bd w' hw'_bdd happrox_part2
    filter_upwards [htr2] with y hy
    have hlim := hy.const_mul ((W : ℂ) * scaleC)
    rw [mul_zero] at hlim
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    have hN0 : N ≠ 0 := by omega
    simp only [multAvg, hN0, ↓reduceIte, hprod_scale, w']
    have hWne : (W : ℂ) ≠ 0 := by exact_mod_cast hW_pos.ne'
    have hterm : ∀ n : ℕ,
        ((W : ℂ) * scaleC) * ((((W : ℝ)⁻¹ : ℂ) * w n) *
          twistedProdSeq sys.T i j A ia ib f' y (n : ℤ)) =
        w n * (scaleC * twistedProdSeq sys.T i j A ia ib f' y (n : ℤ)) := fun n => by
      calc (W : ℂ) * scaleC * ((W : ℂ)⁻¹ * w n * twistedProdSeq sys.T i j A ia ib f' y (n : ℤ))
          = ((W : ℂ) * (W : ℂ)⁻¹) *
              (w n * (scaleC * twistedProdSeq sys.T i j A ia ib f' y (n : ℤ))) := by ring
        _ = 1 * (w n * (scaleC * twistedProdSeq sys.T i j A ia ib f' y (n : ℤ))) := by
              rw [mul_inv_cancel₀ hWne]
        _ = w n * (scaleC * twistedProdSeq sys.T i j A ia ib f' y (n : ℤ)) := one_mul _
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun n _ => hterm n

end BoxGowers
