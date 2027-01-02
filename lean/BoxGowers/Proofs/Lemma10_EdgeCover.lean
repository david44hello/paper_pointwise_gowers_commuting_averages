/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# BoxGowers.Proofs.Lemma10_EdgeCover — Exact Gaussian edge-cover identity and bound

Proves Lemma 10 (`lem:edgecover`, displays (24)–(25)) of the paper:
- `integral_exp_I_sum_gaussian`: Gaussian characteristic function factorization into vertex
  factors `c_v = exp(-1/2 Var(Y_v))` and pairwise edge factors `exp(-Cov(Y_u, Y_w))`.
- `lemma10_edgecover_identity`: Exact edge-cover expansion (eq. 24).
- `lemma10_edgecover_bound`: Quantitative edge-cover bound (eq. 25).
- `lemma10_edgecover_bound_signed` and `lemma10_edgecover_bound_parityConj`: Signed /
  parity-conjugation variants used directly in Theorem 5(a).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace BoxGowers

/-- Symmetric edge weight induced by a covariance function `cov : V → V → ℝ`.
When `cov` is symmetric, `covEdge cov s(u, w) = cov u w`. -/
noncomputable def covEdge {V : Type*} (cov : V → V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u w => (cov u w + cov w u) / 2, fun u w => by ring⟩

@[simp]
lemma covEdge_mk_of_symm {V : Type*} {cov : V → V → ℝ}
    (hsym : ∀ u w, cov u w = cov w u) (u w : V) :
    covEdge cov s(u, w) = cov u w := by
  simp [covEdge, hsym u w]

/-! ### Combinatorial helpers for `completeEdges`, `coveredVertices`, and `edgeCovers` -/

lemma mem_completeEdges_iff {V : Type*} [DecidableEq V] {A : Finset V} {e : Sym2 V} :
    e ∈ completeEdges A ↔ ∃ u ∈ A, ∃ w ∈ A, u ≠ w ∧ s(u, w) = e := by
  simp only [completeEdges, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨u, w, ⟨hu, hw, hne⟩, rfl⟩
    exact ⟨u, hu, w, hw, hne, rfl⟩
  · rintro ⟨u, hu, w, hw, hne, rfl⟩
    exact ⟨u, w, ⟨hu, hw, hne⟩, rfl⟩

lemma filter_offDiag_sym2_eq {V : Type*} [DecidableEq V] {A : Finset V}
    {u w : V} (hu : u ∈ A) (hw : w ∈ A) (hne : u ≠ w) :
    A.offDiag.filter (fun p : V × V => s(p.1, p.2) = s(u, w)) = {(u, w), (w, u)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, Sym2.eq_iff]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨hu, hw, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨hw, hu, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

lemma sum_offDiag_eq_two_mul_sum_completeEdges {V : Type*} [DecidableEq V]
    (A : Finset V) (cov : V → V → ℝ) :
    ∑ p ∈ A.offDiag, cov p.1 p.2 = 2 * ∑ e ∈ completeEdges A, covEdge cov e := by
  rw [Finset.mul_sum]
  symm
  calc
    ∑ e ∈ completeEdges A, 2 * covEdge cov e
        = ∑ e ∈ completeEdges A,
            ∑ p ∈ A.offDiag.filter (fun p => s(p.1, p.2) = e), cov p.1 p.2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rcases mem_completeEdges_iff.mp he with ⟨u, hu, w, hw, hne, rfl⟩
          rw [filter_offDiag_sym2_eq hu hw hne]
          have hpair : (u, w) ≠ (w, u) := by
            intro h
            exact hne (congrArg Prod.fst h)
          rw [Finset.sum_pair hpair]
          simp [covEdge]
          ring
    _ = ∑ p ∈ A.offDiag, cov p.1 p.2 := by
          refine Finset.sum_fiberwise_of_maps_to ?_ _
          intro p hp
          exact Finset.mem_image_of_mem _ hp

lemma two_mul_card_completeEdges {V : Type*} [DecidableEq V] (A : Finset V) :
    2 * (completeEdges A).card = A.offDiag.card := by
  have h := sum_offDiag_eq_two_mul_sum_completeEdges A (fun _ _ => (1 : ℝ))
  have h1 : ∀ e ∈ completeEdges A, covEdge (fun _ _ => (1 : ℝ)) e = 1 := by
    intro e _
    induction e using Sym2.ind with
    | _ u w => simp [covEdge]
  rw [Finset.sum_congr rfl h1] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

lemma card_completeEdges {V : Type*} [DecidableEq V] (A : Finset V) :
    (completeEdges A).card = Nat.choose A.card 2 := by
  have h2 := two_mul_card_completeEdges A
  rw [Finset.offDiag_card] at h2
  rw [Nat.choose_two_right]
  have hmul : A.card * A.card - A.card = A.card * (A.card - 1) := by
    cases A.card with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  rw [hmul] at h2
  omega

lemma subset_completeEdges_iff_coveredVertices_subset {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hE : E ⊆ completeEdges (Finset.univ : Finset V))
    (A : Finset V) :
    E ⊆ completeEdges A ↔ coveredVertices (Finset.univ : Finset V) E ⊆ A := by
  constructor
  · intro hEA v hv
    simp only [coveredVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨e, heE, hve⟩
    rcases mem_completeEdges_iff.mp (hEA heE) with ⟨u, hu, w, hw, _, rfl⟩
    rw [Sym2.mem_iff] at hve
    rcases hve with rfl | rfl <;> assumption
  · intro hcov e heE
    rcases mem_completeEdges_iff.mp (hE heE) with ⟨u, _, w, _, hne, rfl⟩
    have hu : u ∈ A := hcov (by
      simp only [coveredVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s(u, w), heE, Sym2.mem_mk_left u w⟩)
    have hw : w ∈ A := hcov (by
      simp only [coveredVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s(u, w), heE, Sym2.mem_mk_right u w⟩)
    exact mem_completeEdges_iff.mpr ⟨u, hu, w, hw, hne, rfl⟩

lemma sum_powerset_neg_one_pow {V : Type*} [DecidableEq V] (S : Finset V) :
    ∑ B ∈ S.powerset, (-1 : ℂ) ^ B.card = if S = ∅ then 1 else 0 := by
  have hprod : ∏ _ ∈ S, ((-1 : ℂ) + 1) = ∑ B ∈ S.powerset, (-1 : ℂ) ^ B.card := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp
  rw [← hprod]
  by_cases hS : S = ∅
  · subst hS; simp
  · simp only [hS, ↓reduceIte, neg_add_cancel]
    rw [Finset.prod_const]
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS)
    exact zero_pow (Nat.ne_of_gt hpos)

lemma card_coveredVertices_le_two_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) :
    (coveredVertices (Finset.univ : Finset V) E).card ≤ 2 * E.card := by
  have hsub : coveredVertices (Finset.univ : Finset V) E ⊆
      E.biUnion (fun e => (Finset.univ : Finset V).filter (fun v => v ∈ e)) := by
    intro v hv
    simp only [coveredVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨e, heE, hve⟩
    exact Finset.mem_biUnion.mpr ⟨e, heE, by simp [hve]⟩
  calc
    (coveredVertices (Finset.univ : Finset V) E).card
        ≤ (E.biUnion (fun e => (Finset.univ : Finset V).filter (fun v => v ∈ e))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ e ∈ E, ((Finset.univ : Finset V).filter (fun v => v ∈ e)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          induction e using Sym2.ind with
          | _ u w =>
            have hsub2 : (Finset.univ : Finset V).filter (fun v => v ∈ s(u, w)) ⊆ {u, w} := by
              intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hv
              simp [hv]
            exact (Finset.card_le_card hsub2).trans Finset.card_le_two
    _ = 2 * E.card := by
          simp [mul_comm]

/-! ### Elementary real exponential bound -/

lemma abs_exp_sub_one_le {a : ℝ} (ha : |a| ≤ 1) :
    |Real.exp a - 1| ≤ (Real.exp 1 - 1) * |a| := by
  have h1 : |Real.exp a - 1| ≤ Real.exp |a| - 1 := by
    by_cases h0 : 0 ≤ a
    · rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp h0))]
    · push Not at h0
      rw [abs_of_neg h0, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h0.le))]
      have hpos : 0 < Real.exp a := Real.exp_pos a
      have hsq : 0 ≤ (Real.exp a - 1) ^ 2 := sq_nonneg _
      have hmul : 2 * Real.exp a ≤ Real.exp a * Real.exp a + 1 := by nlinarith
      have hdiv : 2 ≤ Real.exp a + (Real.exp a)⁻¹ := by
        have := (div_le_div_iff_of_pos_right hpos).mpr hmul
        field_simp [hpos.ne'] at this ⊢
        linarith
      rw [Real.exp_neg]
      linarith
  have h2 : Real.exp |a| - 1 ≤ (Real.exp 1 - 1) * |a| := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr ha) (abs_nonneg a) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
    linarith
  exact h1.trans h2

/-! ### Gaussian characteristic function factorization -/

/-- For a centered real Gaussian vector `(Y_v)_{v ∈ V}` and any subset `A ⊆ V`,
`E[exp(i ∑_{v ∈ A} Y_v)] = (∏_{v ∈ A} c_v) * ∏_{{u,w} ∈ C(A,2)} exp(-Cov(Y_u, Y_w))`. -/
theorem integral_exp_I_sum_gaussian {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype V] [DecidableEq V]
    {Y : V → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω v => Y v ω) μ)
    (h0 : ∀ v : V, ∫ ω, Y v ω ∂μ = 0)
    (A : Finset V) :
    ∫ ω, Complex.exp (Complex.I * ((∑ v ∈ A, Y v ω : ℝ) : ℂ)) ∂μ
      = (∏ v ∈ A, (Real.exp (-(1 / 2 : ℝ) * (∫ ω, (Y v ω) ^ 2 ∂μ)) : ℂ)) *
        ∏ e ∈ completeEdges A,
          Complex.exp (-(covEdge (fun u w => ∫ ω, Y u ω * Y w ω ∂μ) e : ℂ)) := by
  let L : StrongDual ℝ (V → ℝ) := ∑ v ∈ A, ContinuousLinearMap.proj (R := ℝ) v
  have hL_apply : ∀ x : V → ℝ, L x = ∑ v ∈ A, x v := by
    intro x
    simp [L]
  have hchar := hG.charFunDual_map_eq_fun L
  have hLHS : charFunDual (μ.map (fun ω v => Y v ω)) L =
      ∫ ω, Complex.exp (Complex.I * ((∑ v ∈ A, Y v ω : ℝ) : ℂ)) ∂μ := by
    rw [charFunDual_apply, integral_map hG.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [hL_apply, mul_comm]
  have hInt_v : ∀ v : V, Integrable (Y v) μ := fun v => (hG.eval v).integrable
  have hMem2_v : ∀ v : V, MemLp (Y v) 2 μ := fun v => (hG.eval v).memLp_two
  have hmean : ∫ ω, L (fun v => Y v ω) ∂μ = 0 := by
    simp_rw [hL_apply]
    rw [integral_finsetSum A (fun v _ => hInt_v v)]
    simp [h0]
  have hAEM : AEMeasurable (fun ω => L (fun v => Y v ω)) μ :=
    L.measurable.comp_aemeasurable hG.aemeasurable
  have hvar : Var[fun ω => L (fun v => Y v ω); μ] =
      (∑ v ∈ A, ∫ ω, (Y v ω) ^ 2 ∂μ) +
        2 * ∑ e ∈ completeEdges A, covEdge (fun u w => ∫ ω, Y u ω * Y w ω ∂μ) e := by
    rw [variance_eq_integral hAEM, hmean]
    simp_rw [sub_zero, hL_apply, sq, Finset.sum_mul_sum]
    have hmulInt : ∀ u w : V, Integrable (fun ω => Y u ω * Y w ω) μ :=
      fun u w => (hMem2_v u).integrable_mul (hMem2_v w)
    rw [integral_finsetSum A (fun u _ => integrable_finsetSum A (fun w _ => hmulInt u w))]
    simp_rw [integral_finsetSum A (fun w _ => hmulInt _ w)]
    have hsplit : ∑ u ∈ A, ∑ w ∈ A, (∫ ω, Y u ω * Y w ω ∂μ) =
        (∑ v ∈ A, ∫ ω, (Y v ω) ^ 2 ∂μ) +
          ∑ p ∈ A.offDiag, ∫ ω, Y p.1 ω * Y p.2 ω ∂μ := by
      have hprod : ∑ p ∈ A ×ˢ A, (∫ ω, Y p.1 ω * Y p.2 ω ∂μ) =
          (∑ p ∈ A.diag, ∫ ω, Y p.1 ω * Y p.2 ω ∂μ) +
            ∑ p ∈ A.offDiag, ∫ ω, Y p.1 ω * Y p.2 ω ∂μ := by
        rw [← Finset.sum_union (Finset.disjoint_diag_offDiag A), Finset.diag_union_offDiag]
      rw [← Finset.sum_product', hprod]
      congr 1
      rw [Finset.sum_diag]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [sq]
    rw [hsplit, sum_offDiag_eq_two_mul_sum_completeEdges A (fun u w => ∫ ω, Y u ω * Y w ω ∂μ)]
    simp_rw [sq]
  rw [← hLHS, hchar, hmean, hvar]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub]
  have h1 : ∀ v ∈ A, (Real.exp (-(1 / 2 : ℝ) * (∫ ω, (Y v ω) ^ 2 ∂μ)) : ℂ) =
      Complex.exp (((-(1 / 2 : ℝ) * (∫ ω, (Y v ω) ^ 2 ∂μ) : ℝ) : ℂ)) := by
    intro v _
    rw [Complex.ofReal_exp]
  rw [Finset.prod_congr rfl h1, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- Product-of-exponentials form of `integral_exp_I_sum_gaussian`. -/
theorem integral_prod_exp_I_gaussian {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype V] [DecidableEq V]
    {Y : V → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω v => Y v ω) μ)
    (h0 : ∀ v : V, ∫ ω, Y v ω ∂μ = 0)
    (A : Finset V) :
    ∫ ω, (∏ v ∈ A, Complex.exp (Complex.I * (Y v ω : ℂ))) ∂μ
      = (∏ v ∈ A, (Real.exp (-(1 / 2 : ℝ) * (∫ ω, (Y v ω) ^ 2 ∂μ)) : ℂ)) *
        ∏ e ∈ completeEdges A,
          Complex.exp (-(covEdge (fun u w => ∫ ω, Y u ω * Y w ω ∂μ) e : ℂ)) := by
  have heq : (fun ω => ∏ v ∈ A, Complex.exp (Complex.I * (Y v ω : ℂ))) =
      (fun ω => Complex.exp (Complex.I * ((∑ v ∈ A, Y v ω : ℝ) : ℂ))) := by
    ext ω
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  rw [heq]
  exact integral_exp_I_sum_gaussian hG h0 A

/-! ### Lemma 10: Exact Gaussian edge-cover identity (eq. 24) and bound (eq. 25) -/

/-- **Lemma 10, identity (24)** (exact Gaussian edge-cover identity):
for a centered real Gaussian vector `(Y_v)_{v ∈ V}` with `c_v = exp(-1/2 Var(Y_v))`,
`E[∏_v (e^{i Y_v} - c_v)] = (∏_v c_v) * ∑_{E ∈ edgeCovers V} ∏_{e ∈ E} (e^{-Cov(e)} - 1)`. -/
theorem lemma10_edgecover_identity {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype V] [DecidableEq V]
    {Y : V → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω v => Y v ω) μ)
    (h0 : ∀ v : V, ∫ ω, Y v ω ∂μ = 0) :
    let var : V → ℝ := fun v => ∫ ω, (Y v ω) ^ 2 ∂μ
    let cov : V → V → ℝ := fun u w => ∫ ω, Y u ω * Y w ω ∂μ
    let c : V → ℝ := fun v => Real.exp (-(1 / 2 : ℝ) * var v)
    ∫ ω, (∏ v : V, (Complex.exp (Complex.I * (Y v ω : ℂ)) - (c v : ℂ))) ∂μ
      = (∏ v : V, (c v : ℂ)) *
        ∑ E ∈ edgeCovers (Finset.univ : Finset V),
          ∏ e ∈ E, (Complex.exp (-(covEdge cov e : ℂ)) - 1) := by
  intro var cov c
  have hpoint : ∀ ω : Ω,
      ∏ v : V, (Complex.exp (Complex.I * (Y v ω : ℂ)) - (c v : ℂ)) =
        ∑ A ∈ (Finset.univ : Finset V).powerset,
          ((-1 : ℂ) ^ (Finset.univ \ A).card * ∏ v ∈ Finset.univ \ A, (c v : ℂ)) *
            ∏ v ∈ A, Complex.exp (Complex.I * (Y v ω : ℂ)) := by
    intro ω
    have hsub : ∀ v : V, Complex.exp (Complex.I * (Y v ω : ℂ)) - (c v : ℂ) =
        Complex.exp (Complex.I * (Y v ω : ℂ)) + (-(c v : ℂ)) := fun _ => sub_eq_add_neg _ _
    simp_rw [hsub]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_neg, mul_comm]
  simp_rw [hpoint]
  have hIntA : ∀ A ∈ (Finset.univ : Finset V).powerset,
      Integrable (fun ω =>
        ((-1 : ℂ) ^ (Finset.univ \ A).card * ∏ v ∈ Finset.univ \ A, (c v : ℂ)) *
          ∏ v ∈ A, Complex.exp (Complex.I * (Y v ω : ℂ))) μ := by
    intro A _
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω => ?_)
    · have hmeas : Measurable (fun x : V → ℝ => ∏ v ∈ A, Complex.exp (Complex.I * (x v : ℂ))) := by
        fun_prop
      exact (hmeas.comp_aemeasurable hG.aemeasurable).aestronglyMeasurable
    · rw [norm_prod]
      refine le_of_eq (Finset.prod_eq_one fun v _ => ?_)
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [integral_finsetSum _ hIntA]
  simp_rw [integral_const_mul, integral_prod_exp_I_gaussian hG h0]
  have hfactor : ∀ A ∈ (Finset.univ : Finset V).powerset,
      ((-1 : ℂ) ^ (Finset.univ \ A).card * ∏ v ∈ Finset.univ \ A, (c v : ℂ)) *
          ((∏ v ∈ A, (c v : ℂ)) * ∏ e ∈ completeEdges A, Complex.exp (-(covEdge cov e : ℂ))) =
        (∏ v : V, (c v : ℂ)) *
          ((-1 : ℂ) ^ (Finset.univ \ A).card *
            ∏ e ∈ completeEdges A, Complex.exp (-(covEdge cov e : ℂ))) := by
    intro A _
    have hprod_c : (∏ v ∈ Finset.univ \ A, (c v : ℂ)) * (∏ v ∈ A, (c v : ℂ)) =
        ∏ v : V, (c v : ℂ) := Finset.prod_sdiff (Finset.subset_univ A)
    calc
      ((-1 : ℂ) ^ (Finset.univ \ A).card * ∏ v ∈ Finset.univ \ A, (c v : ℂ)) *
          ((∏ v ∈ A, (c v : ℂ)) * ∏ e ∈ completeEdges A, Complex.exp (-(covEdge cov e : ℂ)))
          = ((∏ v ∈ Finset.univ \ A, (c v : ℂ)) * (∏ v ∈ A, (c v : ℂ))) *
              ((-1 : ℂ) ^ (Finset.univ \ A).card *
                ∏ e ∈ completeEdges A, Complex.exp (-(covEdge cov e : ℂ))) := by ring
      _ = (∏ v : V, (c v : ℂ)) *
            ((-1 : ℂ) ^ (Finset.univ \ A).card *
              ∏ e ∈ completeEdges A, Complex.exp (-(covEdge cov e : ℂ))) := by rw [hprod_c]
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  congr 1
  let y : Sym2 V → ℂ := fun e => Complex.exp (-(covEdge cov e : ℂ)) - 1
  have hexp_edges : ∀ A : Finset V,
      ∏ e ∈ completeEdges A, Complex.exp (-(covEdge cov e : ℂ)) =
        ∑ E ∈ (completeEdges A).powerset, ∏ e ∈ E, y e := by
    intro A
    have h1 : ∀ e : Sym2 V, Complex.exp (-(covEdge cov e : ℂ)) = y e + 1 := fun e => by
      simp [y]
    simp_rw [h1]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun E _ => ?_
    simp
  simp_rw [hexp_edges, Finset.mul_sum]
  have hsub_all : ∀ A : Finset V,
      (completeEdges A).powerset ⊆ (completeEdges (Finset.univ : Finset V)).powerset := by
    intro A
    refine Finset.powerset_mono.mpr ?_
    refine Finset.image_subset_image ?_
    exact Finset.offDiag_mono (Finset.subset_univ A)
  have hpad : ∀ A ∈ (Finset.univ : Finset V).powerset,
      ∑ E ∈ (completeEdges A).powerset, (-1 : ℂ) ^ (Finset.univ \ A).card * ∏ e ∈ E, y e =
        ∑ E ∈ (completeEdges (Finset.univ : Finset V)).powerset,
          if E ∈ (completeEdges A).powerset then
            (-1 : ℂ) ^ (Finset.univ \ A).card * ∏ e ∈ E, y e
          else 0 := by
    intro A _
    symm
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub_all A)]
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  have hinner : ∀ E ∈ (completeEdges (Finset.univ : Finset V)).powerset,
      (∑ A ∈ (Finset.univ : Finset V).powerset,
        if E ∈ (completeEdges A).powerset then
          (-1 : ℂ) ^ (Finset.univ \ A).card * ∏ e ∈ E, y e
        else 0) =
      if coveredVertices (Finset.univ : Finset V) E = Finset.univ then
        ∏ e ∈ E, y e
      else 0 := by
    intro E hE
    have hEsub : E ⊆ completeEdges (Finset.univ : Finset V) := Finset.mem_powerset.mp hE
    let U : Finset V := coveredVertices (Finset.univ : Finset V) E
    have hrew : ∀ A ∈ (Finset.univ : Finset V).powerset,
        (if E ∈ (completeEdges A).powerset then
          (-1 : ℂ) ^ (Finset.univ \ A).card * ∏ e ∈ E, y e
        else 0) =
        (if U ⊆ A then (-1 : ℂ) ^ (Finset.univ \ A).card else 0) * ∏ e ∈ E, y e := by
      intro A _
      simp only [Finset.mem_powerset, subset_completeEdges_iff_coveredVertices_subset hEsub A, U]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, ← Finset.sum_filter]
    have hbij : ∑ A ∈ (Finset.univ : Finset V).powerset.filter (fun A => U ⊆ A),
          (-1 : ℂ) ^ (Finset.univ \ A).card =
        ∑ B ∈ (Finset.univ \ U).powerset, (-1 : ℂ) ^ B.card := by
      refine Finset.sum_bij (fun A _ => Finset.univ \ A) ?_ ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        exact fun hxU => hx (hA.2 hxU)
      · intro A₁ hA₁ A₂ hA₂ heq
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
        tauto
      · intro B hB
        refine ⟨Finset.univ \ B, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
          refine ⟨Finset.subset_univ _, fun x hxU => ?_⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hxB
          have := hB hxB
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
          exact this hxU
        · ext x
          simp
      · intro A _
        rfl
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : Finset.univ \ U = ∅ ↔ U = Finset.univ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm (Finset.subset_univ U) h,
        fun h => h ▸ Finset.Subset.rfl⟩
    by_cases hU : coveredVertices (Finset.univ : Finset V) E = Finset.univ
    · have hU' : U = Finset.univ := hU
      simp [hU, hU']
    · have hU' : Finset.univ \ U ≠ ∅ := mt hiff.mp hU
      simp [hU, hU']
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  rfl

/-- **Lemma 10, bound (25)**:
if `|V| ≥ 2` is even and `|Cov(Y_u, Y_w)| ≤ δ ≤ 1/2` for all `u ≠ w`, then
`‖E[∏_v (e^{i Y_v} - c_v)]‖ ≤ 2^{C(|V|, 2)} (e - 1)^{|V|/2} δ^{|V|/2}`. -/
theorem lemma10_edgecover_bound {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype V] [DecidableEq V]
    {Y : V → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω v => Y v ω) μ)
    (h0 : ∀ v : V, ∫ ω, Y v ω ∂μ = 0)
    (_hcard : 2 ≤ Fintype.card V)
    (_heven : Even (Fintype.card V))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hcov : ∀ u w : V, u ≠ w → |∫ ω, Y u ω * Y w ω ∂μ| ≤ δ) :
    let var : V → ℝ := fun v => ∫ ω, (Y v ω) ^ 2 ∂μ
    let c : V → ℝ := fun v => Real.exp (-(1 / 2 : ℝ) * var v)
    ‖∫ ω, (∏ v : V, (Complex.exp (Complex.I * (Y v ω : ℂ)) - (c v : ℂ))) ∂μ‖
      ≤ (2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) *
        (Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2) := by
  intro var c
  let cov : V → V → ℝ := fun u w => ∫ ω, Y u ω * Y w ω ∂μ
  have hcov_symm : ∀ u w, cov u w = cov w u := fun u w => by
    simp only [cov, mul_comm]
  rw [lemma10_edgecover_identity hG h0, norm_mul]
  have hc_le_one : ‖∏ v : V, (c v : ℂ)‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun v _ => norm_nonneg _) (fun v _ => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hvar_nn : 0 ≤ var v := integral_nonneg fun ω => sq_nonneg (Y v ω)
    exact Real.exp_le_one_iff.mpr (by linarith)
  have he1_nn : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  have hη_nn : 0 ≤ (Real.exp 1 - 1) * δ := mul_nonneg he1_nn hδ0
  have hη_le_one : (Real.exp 1 - 1) * δ ≤ 1 := by
    have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have hedge_bound : ∀ e ∈ completeEdges (Finset.univ : Finset V),
      ‖Complex.exp (-(covEdge cov e : ℂ)) - 1‖ ≤ (Real.exp 1 - 1) * δ := by
    intro e he
    rcases mem_completeEdges_iff.mp he with ⟨u, _, w, _, hne, rfl⟩
    rw [covEdge_mk_of_symm hcov_symm]
    have hreal : Complex.exp (-(cov u w : ℂ)) - 1 = ((Real.exp (-cov u w) - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one]
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have habs : |-cov u w| ≤ δ := by
      rw [abs_neg]
      exact hcov u w hne
    have habs1 : |-cov u w| ≤ 1 := habs.trans (hδ1.trans (by norm_num))
    exact (abs_exp_sub_one_le habs1).trans (mul_le_mul_of_nonneg_left habs he1_nn)
  have hterm : ∀ E ∈ edgeCovers (Finset.univ : Finset V),
      ‖∏ e ∈ E, (Complex.exp (-(covEdge cov e : ℂ)) - 1)‖
        ≤ (Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2) := by
    intro E hE
    simp only [edgeCovers, Finset.mem_filter, Finset.mem_powerset] at hE
    rcases hE with ⟨hEsub, hEcov⟩
    rw [norm_prod]
    have hprod_le : ∏ e ∈ E, ‖Complex.exp (-(covEdge cov e : ℂ)) - 1‖ ≤
        ∏ _e ∈ E, ((Real.exp 1 - 1) * δ) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun e he => hedge_bound e (hEsub he))
    rw [Finset.prod_const] at hprod_le
    have hEcard : Fintype.card V / 2 ≤ E.card := by
      have h2 := card_coveredVertices_le_two_mul_card E
      rw [hEcov, Finset.card_univ] at h2
      omega
    calc
      ∏ e ∈ E, ‖Complex.exp (-(covEdge cov e : ℂ)) - 1‖
          ≤ ((Real.exp 1 - 1) * δ) ^ E.card := hprod_le
      _ ≤ ((Real.exp 1 - 1) * δ) ^ (Fintype.card V / 2) :=
            pow_le_pow_of_le_one hη_nn hη_le_one hEcard
      _ = (Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2) := mul_pow _ _ _
  have hsum_le : ‖∑ E ∈ edgeCovers (Finset.univ : Finset V),
        ∏ e ∈ E, (Complex.exp (-(covEdge cov e : ℂ)) - 1)‖
      ≤ ((edgeCovers (Finset.univ : Finset V)).card : ℝ) *
          ((Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2)) := by
    calc
      ‖∑ E ∈ edgeCovers (Finset.univ : Finset V),
          ∏ e ∈ E, (Complex.exp (-(covEdge cov e : ℂ)) - 1)‖
          ≤ ∑ E ∈ edgeCovers (Finset.univ : Finset V),
              ‖∏ e ∈ E, (Complex.exp (-(covEdge cov e : ℂ)) - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _E ∈ edgeCovers (Finset.univ : Finset V),
              ((Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2)) :=
            Finset.sum_le_sum hterm
      _ = ((edgeCovers (Finset.univ : Finset V)).card : ℝ) *
            ((Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2)) := by
            simp
  have hcard_covers : ((edgeCovers (Finset.univ : Finset V)).card : ℝ) ≤
      (2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) := by
    have hnat : (edgeCovers (Finset.univ : Finset V)).card ≤
        2 ^ (Nat.choose (Fintype.card V) 2) := by
      calc
        (edgeCovers (Finset.univ : Finset V)).card
            ≤ ((completeEdges (Finset.univ : Finset V)).powerset).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ (completeEdges (Finset.univ : Finset V)).card := Finset.card_powerset _
        _ = 2 ^ (Nat.choose (Fintype.card V) 2) := by
              rw [card_completeEdges, Finset.card_univ]
    exact_mod_cast hnat
  have hRHS_nn : 0 ≤ (Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2) :=
    mul_nonneg (pow_nonneg he1_nn _) (pow_nonneg hδ0 _)
  calc
    ‖∏ v : V, (c v : ℂ)‖ *
        ‖∑ E ∈ edgeCovers (Finset.univ : Finset V),
          ∏ e ∈ E, (Complex.exp (-(covEdge cov e : ℂ)) - 1)‖
        ≤ 1 * (((edgeCovers (Finset.univ : Finset V)).card : ℝ) *
            ((Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2))) :=
          mul_le_mul hc_le_one hsum_le (norm_nonneg _) zero_le_one
    _ = ((edgeCovers (Finset.univ : Finset V)).card : ℝ) *
          ((Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2)) := one_mul _
    _ ≤ (2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) *
          ((Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2)) :=
          mul_le_mul_of_nonneg_right hcard_covers hRHS_nn
    _ = (2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) *
          (Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2) := by ring

/-! ### Signed and `parityConj` helpers for Theorem 5(a) -/

/-- Signed Gaussian vector `s_v * Y_v` with `|s_v| = 1` inherits `HasGaussianLaw`. -/
lemma hasGaussianLaw_signed {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype V] {Y : V → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω v => Y v ω) μ) (s : V → ℝ) :
    HasGaussianLaw (fun ω v => s v * Y v ω) μ := by
  let L : (V → ℝ) →L[ℝ] (V → ℝ) :=
    ContinuousLinearMap.pi fun v => s v • ContinuousLinearMap.proj (R := ℝ) v
  have hmap : L ∘ (fun ω v => Y v ω) = (fun ω v => s v * Y v ω) := by
    ext ω v
    simp [L]
  rw [← hmap]
  exact hG.map L

/-- **Signed Lemma 10 bound**: for signs `s : V → ℝ` with `∀ v, |s v| = 1` (e.g. `s_v ∈ {-1, 1}`),
`‖E[∏_v (e^{i s_v Y_v} - c_v)]‖ ≤ 2^{C(|V|, 2)} (e - 1)^{|V|/2} δ^{|V|/2}`. -/
theorem lemma10_edgecover_bound_signed {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype V] [DecidableEq V]
    {Y : V → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω v => Y v ω) μ)
    (h0 : ∀ v : V, ∫ ω, Y v ω ∂μ = 0)
    (s : V → ℝ) (hs : ∀ v : V, |s v| = 1)
    (hcard : 2 ≤ Fintype.card V)
    (heven : Even (Fintype.card V))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hcov : ∀ u w : V, u ≠ w → |∫ ω, Y u ω * Y w ω ∂μ| ≤ δ) :
    let var : V → ℝ := fun v => ∫ ω, (Y v ω) ^ 2 ∂μ
    let c : V → ℝ := fun v => Real.exp (-(1 / 2 : ℝ) * var v)
    ‖∫ ω, (∏ v : V, (Complex.exp (Complex.I * ((s v * Y v ω : ℝ) : ℂ)) - (c v : ℂ))) ∂μ‖
      ≤ (2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) *
        (Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2) := by
  intro var c
  let Z : V → Ω → ℝ := fun v ω => s v * Y v ω
  have hGZ : HasGaussianLaw (fun ω v => Z v ω) μ := hasGaussianLaw_signed hG s
  have h0Z : ∀ v : V, ∫ ω, Z v ω ∂μ = 0 := fun v => by
    simp only [Z, integral_const_mul, h0 v, mul_zero]
  have hsq : ∀ v : V, (s v) ^ 2 = 1 := fun v => by
    rw [← sq_abs, hs v, one_pow]
  have hvarZ : ∀ v : V, ∫ ω, (Z v ω) ^ 2 ∂μ = var v := fun v => by
    simp only [Z, var, mul_pow, hsq v, one_mul]
  have hcovZ : ∀ u w : V, u ≠ w → |∫ ω, Z u ω * Z w ω ∂μ| ≤ δ := by
    intro u w hne
    have hmul : (fun ω => Z u ω * Z w ω) = (fun ω => (s u * s w) * (Y u ω * Y w ω)) := by
      ext ω; simp only [Z]; ring
    rw [hmul, integral_const_mul, abs_mul, abs_mul, hs u, hs w, one_mul, one_mul]
    exact hcov u w hne
  have hres := lemma10_edgecover_bound hGZ h0Z hcard heven hδ0 hδ1 hcovZ
  simpa only [hvarZ, Z, c] using hres

/-- **Parity-conjugation Lemma 10 bound**: directly bounds
`‖E[∏_v parityConj (p v) (e^{i Y_v} - c_v)]‖`, matching `iterMapMulDiff` in Theorem 5(a). -/
theorem lemma10_edgecover_bound_parityConj {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype V] [DecidableEq V]
    {Y : V → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω v => Y v ω) μ)
    (h0 : ∀ v : V, ∫ ω, Y v ω ∂μ = 0)
    (p : V → ℕ)
    (hcard : 2 ≤ Fintype.card V)
    (heven : Even (Fintype.card V))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hcov : ∀ u w : V, u ≠ w → |∫ ω, Y u ω * Y w ω ∂μ| ≤ δ) :
    let var : V → ℝ := fun v => ∫ ω, (Y v ω) ^ 2 ∂μ
    let c : V → ℝ := fun v => Real.exp (-(1 / 2 : ℝ) * var v)
    ‖∫ ω, (∏ v : V, parityConj (p v) (Complex.exp (Complex.I * (Y v ω : ℂ)) - (c v : ℂ))) ∂μ‖
      ≤ (2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) *
        (Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2) := by
  intro var c
  let s : V → ℝ := fun v => if Even (p v) then 1 else -1
  have hs : ∀ v : V, |s v| = 1 := fun v => by
    dsimp only [s]
    split_ifs <;> norm_num
  have heq : ∀ ω v,
      parityConj (p v) (Complex.exp (Complex.I * (Y v ω : ℂ)) - (c v : ℂ)) =
        Complex.exp (Complex.I * ((s v * Y v ω : ℝ) : ℂ)) - (c v : ℂ) := by
    intro ω v
    dsimp only [parityConj, s]
    split_ifs with hp
    · simp
    · rw [map_sub, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      congr 2
      push_cast
      ring
  simp_rw [heq]
  exact lemma10_edgecover_bound_signed hG h0 s hs hcard heven hδ0 hδ1 hcov

end BoxGowers
