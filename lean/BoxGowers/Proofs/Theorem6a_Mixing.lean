/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs
public import BoxGowers.Proofs.Theorem1_Box
public import BoxGowers.Proofs.Lemma7_Gowers
public import BoxGowers.Proofs.Remark8_Lacunary
public import BoxGowers.Proofs.Lemma11_Collision
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.PSeries

/-!
# BoxGowers.Proofs.Theorem6a_Mixing — Quantitative Multiple-Mixing Criterion

Complete Lean 4 formalization of Theorem 6(a) (`thm:mixing`(a)) of the paper:
- `HasQuantMixing` & `HasDenseMeanZeroSpan`: quantitative `2^{s+k+1}`-mixing and `L^2`-density
  hypotheses.
- `gowersNorm_mul_polyPhase`: polynomial-phase invariance of finite-interval Gowers norms
  `U^q([1, N])` for `deg P < q`.
- `theorem6a_mixing_s0_untwisted` & `theorem6a_mixing_s0_twisted`: a.e. vanishing of weighted
  multiple ergodic averages when quantitative `2^{k+1}`-mixing (`s = 0`) holds.
- `theorem6a_mixing_inf_untwisted` & `theorem6a_mixing_inf_twisted`: simultaneous a.e. vanishing
  of all `U^q([1, N])` norms (`q ≥ 1`) and all polynomial-phase weighted averages when
  quantitative `2^{s+k+1}`-mixing holds for infinitely many `s ≥ 1`.
-/

@[expose] public section

open scoped BigOperators
open Finset Filter MeasureTheory Polynomial Topology

namespace BoxGowers

/-! ### 1. Quantitative multiple-mixing and `L^2`-density definitions -/

/-- Quantitative `2^{s + k + 1}`-mixing bound (display (1.11)) on a set `𝒟` of functions
for a `ℤ^r`-action `actX`. (Here `k + 1` matches `k` in the paper, so `2^{k - 1}` in the
paper is `(2 : ℝ) ^ k`.) -/
def HasQuantMixing {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ) (k s : ℕ)
    (𝒟 : Set (X → ℂ)) : Prop :=
  ∀ f ∈ 𝒟, ∃ C_f β : ℝ, 0 ≤ C_f ∧ (2 : ℝ) ^ k < β ∧
    ∀ (F : Finset (Fin r → ℤ)), F.card = 2 ^ (s + (k + 1)) →
      ∀ (sgn : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ u ∈ F, parityConj (sgn u) (f (actX.act (Multiplicative.ofAdd u) x)) ∂μ‖ ≤
          C_f * (Real.log (2 + (minSep F : ℝ))) ^ (-β)

/-- `𝒟` consists of bounded measurable mean-zero functions whose finite linear span is
`L^2`-dense in bounded measurable mean-zero functions on `(X, μ)`. -/
def HasDenseMeanZeroSpan {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (𝒟 : Set (X → ℂ)) : Prop :=
  (∀ g ∈ 𝒟, Measurable g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧ ∫ x, g x ∂μ = 0) ∧
  ∀ (f : X → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → ∫ x, f x ∂μ = 0 →
    ∀ ε : ℝ, 0 < ε →
      ∃ (t : ℕ) (c : Fin t → ℂ) (g : Fin t → X → ℂ),
        (∀ i, g i ∈ 𝒟) ∧
        ∫ x, ‖f x - ∑ i : Fin t, c i * g i x‖ ^ 2 ∂μ ≤ ε ^ 2

/-! ### 2. Polynomial-phase invariance of `gowersNorm` -/

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma ePhase_add (s t : ℝ) : ePhase (s + t) = ePhase s * ePhase t := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ePhase_conj (t : ℝ) : starRingEnd ℂ (ePhase t) = ePhase (-t) := by
  unfold ePhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma parityConj_ePhase (m : ℕ) (t : ℝ) :
    parityConj m (ePhase t) = ePhase ((-1 : ℝ) ^ m * t) := by
  unfold parityConj
  split_ifs with hm
  · rw [hm.neg_one_pow, one_mul]
  · rw [Nat.not_even_iff_odd] at hm
    rw [hm.neg_one_pow, neg_one_mul, ePhase_conj]

private lemma ePhase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ePhase (∑ i ∈ s, f i) = ∏ i ∈ s, ePhase (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ePhase_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ePhase_add, ih]

private lemma degree_sum_lt {ι : Type*} {q : ℕ} (S : Finset ι) (f : ι → Polynomial ℝ)
    (hf : ∀ i ∈ S, (f i).degree < (q : WithBot ℕ)) :
    (∑ i ∈ S, f i).degree < (q : WithBot ℕ) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe q
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (hf a (Finset.mem_insert_self a S))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma degree_sub_comp_X_add_C_lt {q : ℕ} (P : Polynomial ℝ)
    (hdeg : P.degree < ((q + 1 : ℕ) : WithBot ℕ)) (c : ℝ) :
    (P - P.comp (Polynomial.X + Polynomial.C c)).degree < (q : WithBot ℕ) := by
  have hmono : ∀ (k : ℕ), k ≤ q →
      (Polynomial.X ^ k - (Polynomial.X + Polynomial.C c) ^ k).degree < (q : WithBot ℕ) := by
    intro k hk
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    have hsub : Polynomial.X ^ k -
        ((∑ m ∈ Finset.range k,
            Polynomial.X ^ m * Polynomial.C c ^ (k - m) * ((k.choose m : ℕ) : Polynomial ℝ)) +
          Polynomial.X ^ k) =
        - ∑ m ∈ Finset.range k,
            Polynomial.X ^ m * Polynomial.C c ^ (k - m) * ((k.choose m : ℕ) : Polynomial ℝ) := by
      ring
    rw [hsub, Polynomial.degree_neg]
    refine degree_sum_lt _ _ fun m hm => ?_
    rw [Finset.mem_range] at hm
    have h1 : (Polynomial.X ^ m * Polynomial.C c ^ (k - m) *
        ((k.choose m : ℕ) : Polynomial ℝ)).degree ≤
        (Polynomial.X ^ m : Polynomial ℝ).degree +
        (Polynomial.C c ^ (k - m) * ((k.choose m : ℕ) : Polynomial ℝ)).degree := by
      rw [mul_assoc]
      exact Polynomial.degree_mul_le _ _
    have h2 : (Polynomial.C c ^ (k - m) * ((k.choose m : ℕ) : Polynomial ℝ)).degree ≤ 0 := by
      have hC : (Polynomial.C c ^ (k - m) * ((k.choose m : ℕ) : Polynomial ℝ)) =
          Polynomial.C (c ^ (k - m) * (k.choose m : ℝ)) := by
        simp [map_pow, map_natCast]
      rw [hC]
      exact Polynomial.degree_C_le
    have h3 : (Polynomial.X ^ m : Polynomial ℝ).degree = (m : WithBot ℕ) := by
      simp
    have hle : (Polynomial.X ^ m * Polynomial.C c ^ (k - m) *
        ((k.choose m : ℕ) : Polynomial ℝ)).degree ≤ (m : WithBot ℕ) := by
      calc _ ≤ (m : WithBot ℕ) + 0 := by rw [← h3]; exact le_trans h1 (add_le_add le_rfl h2)
        _ = (m : WithBot ℕ) := add_zero _
    exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (show m < q by omega))
  have hP_eq : P = ∑ k ∈ Finset.range (q + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    ext n
    change P.coeff n = (Polynomial.lcoeff ℝ n) (∑ k ∈ Finset.range (q + 1),
      Polynomial.C (P.coeff k) * Polynomial.X ^ k)
    rw [map_sum]
    change P.coeff n = ∑ k ∈ Finset.range (q + 1), (Polynomial.C (P.coeff k) * Polynomial.X ^ k).coeff n
    by_cases hn : n < q + 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn
        simp [Ne.symm hkn]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
    · have hcoeff0 : P.coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_degree_lt
        exact lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr (show q + 1 ≤ n by omega))
      rw [hcoeff0]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp [show n ≠ k by omega]
  have hdiff : P - P.comp (Polynomial.X + Polynomial.C c) =
      ∑ k ∈ Finset.range (q + 1),
        Polynomial.C (P.coeff k) * (Polynomial.X ^ k - (Polynomial.X + Polynomial.C c) ^ k) := by
    conv_lhs => rw [hP_eq]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, mul_sub]
  rw [hdiff]
  refine degree_sum_lt _ _ fun k hk => ?_
  rw [Finset.mem_range] at hk
  have h1 := Polynomial.degree_mul_le (Polynomial.C (P.coeff k))
    (Polynomial.X ^ k - (Polynomial.X + Polynomial.C c) ^ k)
  have h2 : (Polynomial.C (P.coeff k)).degree ≤ 0 := Polynomial.degree_C_le
  have h3 := hmono k (by omega)
  calc (Polynomial.C (P.coeff k) * (Polynomial.X ^ k - (Polynomial.X + Polynomial.C c) ^ k)).degree
      ≤ 0 + (Polynomial.X ^ k - (Polynomial.X + Polynomial.C c) ^ k).degree :=
        le_trans h1 (add_le_add h2 le_rfl)
    _ = (Polynomial.X ^ k - (Polynomial.X + Polynomial.C c) ^ k).degree := zero_add _
    _ < (q : WithBot ℕ) := h3

/-- The `q`-th finite difference of a real polynomial of degree `< q` vanishes identically. -/
private lemma poly_cubeDiff_eq_zero :
    ∀ (q : ℕ) (P : Polynomial ℝ), P.degree < (q : WithBot ℕ) →
      ∀ (h : Fin q → ℝ) (x : ℝ),
        ∑ ε : Fin q → Bool,
          (-1 : ℝ) ^ (cubeWeight ε) *
            P.eval (x + ∑ j : Fin q, if ε j then h j else 0) = 0
  | 0, P, hdeg, _, _ => by
    have hP0 : P = 0 := by
      by_contra hne
      have h0 : (0 : WithBot ℕ) ≤ P.degree := by
        rw [Polynomial.degree_eq_natDegree hne]
        exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      exact not_lt_of_ge h0 hdeg
    simp [hP0]
  | q + 1, P, hdeg, h, x => by
    let e : (Bool × (Fin q → Bool)) ≃ (Fin (q + 1) → Bool) :=
      { toFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
        invFun := fun ε => (ε 0, fun j => ε j.succ)
        left_inv := fun ⟨b, ε'⟩ => by ext <;> simp
        right_inv := fun ε => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [Fintype.sum_bool, add_comm]
    rw [← Finset.sum_add_distrib]
    let Q : Polynomial ℝ := P - P.comp (Polynomial.X + Polynomial.C (h 0))
    have hQdeg : Q.degree < (q : WithBot ℕ) := degree_sub_comp_X_add_C_lt P hdeg (h 0)
    have hterm : ∀ ε' : Fin q → Bool,
        (-1 : ℝ) ^ cubeWeight (e (false, ε')) *
          P.eval (x + ∑ j : Fin (q + 1), if e (false, ε') j then h j else 0) +
        (-1 : ℝ) ^ cubeWeight (e (true, ε')) *
          P.eval (x + ∑ j : Fin (q + 1), if e (true, ε') j then h j else 0) =
        (-1 : ℝ) ^ cubeWeight ε' *
          Q.eval (x + ∑ j : Fin q, if ε' j then h j.succ else 0) := by
      intro ε'
      have hw_f : cubeWeight (e (false, ε')) = cubeWeight ε' := by
        unfold cubeWeight
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp [e]
      have hw_t : cubeWeight (e (true, ε')) = cubeWeight ε' + 1 := by
        unfold cubeWeight
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp [e, add_comm]
      have hs_f : (∑ j : Fin (q + 1), if e (false, ε') j then h j else 0) =
          ∑ j : Fin q, if ε' j then h j.succ else 0 := by
        rw [Fin.sum_univ_succ]; simp [e]
      have hs_t : (∑ j : Fin (q + 1), if e (true, ε') j then h j else 0) =
          h 0 + ∑ j : Fin q, if ε' j then h j.succ else 0 := by
        rw [Fin.sum_univ_succ]; simp [e]
      rw [hw_f, hw_t, hs_f, hs_t, pow_succ]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      have harg : x + (h 0 + ∑ j : Fin q, if ε' j then h j.succ else 0) =
          (x + ∑ j : Fin q, if ε' j then h j.succ else 0) + h 0 := by ring
      rw [harg]
      ring
    simp_rw [hterm]
    exact poly_cubeDiff_eq_zero q Q hQdeg (fun j => h j.succ) x

/-- **Polynomial-phase invariance of finite-interval Gowers norms**:
for every `q ≥ 1`, `N ≥ 1`, `a` supported on `[1, N]`, and real polynomial `P` of degree `< q`,
multiplying `a(n)` by `e(P(n))` leaves `‖a‖_{U^q([1, N])}` unchanged. -/
theorem gowersNorm_mul_polyPhase {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {a : ℤ → ℂ} (_ha : IsSupportedOnIcc N a)
    (P : Polynomial ℝ) (hdeg : P.natDegree < q) :
    gowersNorm q N (fun n => ePhase (P.eval (n : ℝ)) * a n) = gowersNorm q N a := by
  have hN0 : N ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hdeg' : P.degree < (q : WithBot ℕ) := by
    by_cases hP : P = 0
    · rw [hP, Polynomial.degree_zero]; exact WithBot.bot_lt_coe q
    · rw [Polynomial.degree_eq_natDegree hP]; exact WithBot.coe_lt_coe.mpr hdeg
  by_cases hq1 : q = 1
  · subst hq1
    have hnat0 : P.natDegree = 0 := by omega
    have hPconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnat0
    simp only [gowersNorm, hN0, Nat.one_ne_zero, or_self, ↓reduceIte]
    have hsum :
        ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ePhase (P.eval (n : ℝ)) * a n =
        ePhase (P.coeff 0) * (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) := by
      have hterm : ∀ n : ℤ, ePhase (P.eval (n : ℝ)) * a n = ePhase (P.coeff 0) * a n := fun n => by
        conv_lhs => rw [hPconst]
        simp [Polynomial.eval_C]
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    rw [hsum, norm_mul, norm_ePhase, one_mul]
  · simp only [gowersNorm, gowersPow, gowersInner, hN0, hq0, hq1, or_self, ↓reduceIte]
    congr 3
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun h _ => ?_
    have hprod :
        ∏ ε : Fin q → Bool,
          parityConj (cubeWeight ε)
            (ePhase (P.eval ((n + cubeDot ε (fun j => (h j).1) : ℤ) : ℝ)) *
              a (n + cubeDot ε (fun j => (h j).1))) =
        (∏ ε : Fin q → Bool,
          parityConj (cubeWeight ε)
            (ePhase (P.eval ((n + cubeDot ε (fun j => (h j).1) : ℤ) : ℝ)))) *
        ∏ ε : Fin q → Bool,
          parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ε _ => parityConj_mul _ _ _
    rw [hprod]
    have hphase_one :
        (∏ ε : Fin q → Bool,
          parityConj (cubeWeight ε)
            (ePhase (P.eval ((n + cubeDot ε (fun j => (h j).1) : ℤ) : ℝ)))) = 1 := by
      simp_rw [parityConj_ePhase]
      rw [← ePhase_sum]
      have hcast : ∀ ε : Fin q → Bool,
          ((n + cubeDot ε (fun j => (h j).1) : ℤ) : ℝ) =
            (n : ℝ) + ∑ j : Fin q, if ε j then ((h j).1 : ℝ) else 0 := by
        intro ε
        unfold cubeDot
        push_cast
        rfl
      simp_rw [hcast]
      rw [poly_cubeDiff_eq_zero q P hdeg' (fun j => ((h j).1 : ℝ)) (n : ℝ), ePhase_zero]
    rw [hphase_one, one_mul]

/-- Bound a polynomial-phase weighted average by `U^{deg P + 1}([1, N])`. -/
lemma norm_multAvg_polyPhase_le_gowersNorm {N : ℕ} (hN : 1 ≤ N)
    (P : Polynomial ℝ) (g : ℤ → ℂ) :
    ‖multAvg (fun n => ePhase (P.eval (n : ℝ))) g N‖ ≤
      ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ P.natDegree * gowersNorm (P.natDegree + 1) N (truncSeq N g) := by
  have hN0 : N ≠ 0 := by omega
  let a : ℤ → ℂ := fun n => ePhase (P.eval (n : ℝ)) * truncSeq N g n
  have ha_supp : IsSupportedOnIcc N a := by
    intro n hn; simp [a, truncSeq, hn]
  have havg_eq : ‖multAvg (fun n => ePhase (P.eval (n : ℝ))) g N‖ = gowersNorm 1 N a := by
    simp only [multAvg, gowersNorm, hN0, Nat.one_ne_zero, or_self, ↓reduceIte]
    congr 2
    refine Finset.sum_nbij' (fun n : ℕ => (n : ℤ)) (fun n : ℤ => n.toNat) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n _; simp
    · intro n hn; simp only [Finset.mem_Icc] at hn; omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have hcond : (1 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (N : ℤ) := by omega
      simp [a, truncSeq, hcond]
  rw [havg_eq]
  have hmono := gowersNorm_le_of_le (q := 1) (r := P.natDegree + 1) hN le_rfl (by omega) ha_supp
  rw [Nat.add_sub_cancel] at hmono
  rw [gowersNorm_mul_polyPhase (by omega) hN (IsSupportedOnIcc.truncSeq N g) P (Nat.lt_succ_self _)]
    at hmono
  exact hmono

/-- Simultaneous polynomial-phase orthogonality from `U^q`-vanishing for all `q ≥ 1`. -/
lemma tendsto_multAvg_polyPhase_of_tendsto_gowersNorm {g : ℤ → ℂ}
    (hg : ∀ q : ℕ, 1 ≤ q → Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N g)) atTop (nhds 0))
    (P : Polynomial ℝ) :
    Tendsto (fun N : ℕ => multAvg (fun n => ePhase (P.eval (n : ℝ))) g N) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by
    have hlim := (hg (P.natDegree + 1) (by omega)).const_mul (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ P.natDegree)
    rwa [mul_zero] at hlim)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_multAvg_polyPhase_le_gowersNorm hN P g

/-! ### 3. Scaling and finite-sum triangle inequality for `gowersNorm` -/

lemma prod_parityConj_const {q : ℕ} (hq : 1 ≤ q) (c : ℂ) :
    ∏ ε : Fin q → Bool, parityConj (cubeWeight ε) c = ((‖c‖ ^ (2 ^ q) : ℝ) : ℂ) := by
  let k0 : Fin q := ⟨0, by omega⟩
  let E₀ : Finset (Fin q → Bool) := Finset.univ.filter (fun ε : Fin q → Bool => ε k0 = false)
  let E₁ : Finset (Fin q → Bool) := Finset.univ.filter (fun ε : Fin q → Bool => ε k0 = true)
  have hdisj : Disjoint E₀ E₁ := by
    rw [Finset.disjoint_left]
    intro ε h0 h1
    simp only [E₀, E₁, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1
    exact Bool.false_ne_true h1
  have hunion : E₀ ∪ E₁ = Finset.univ := by
    ext ε
    simp only [E₀, E₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases ε k0 <;> simp
  rw [← hunion, Finset.prod_union hdisj]
  have hE₁ : ∏ ε ∈ E₁, parityConj (cubeWeight ε) c =
      ∏ ε ∈ E₀, starRingEnd ℂ (parityConj (cubeWeight ε) c) := by
    refine Finset.prod_bij (fun ε _ => Function.update ε k0 false) ?_ ?_ ?_ ?_
    · intro ε _; simp [E₀]
    · intro ε₁ h₁ ε₂ h₂ heq
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      ext j
      by_cases hjk : j = k0
      · subst hjk; rw [h₁, h₂]
      · have := congr_fun heq j; simpa [Function.update, hjk] using this
    · intro ε hε
      simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hε
      refine ⟨Function.update ε k0 true, by simp [E₁], ?_⟩
      ext j
      by_cases hjk : j = k0
      · subst hjk; simp [hε]
      · simp [Function.update, hjk]
    · intro ε hε
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at hε
      set ε' := Function.update ε k0 false
      have hupd : Function.update ε' k0 true = ε := by
        ext j
        by_cases hjk : j = k0
        · subst hjk; simp [hε]
        · simp [ε', Function.update, hjk]
      conv_lhs => rw [← hupd]
      rw [cubeWeight_update_true ε' k0 (by simp [ε']), parityConj_succ]
  rw [hE₁, ← Finset.prod_mul_distrib]
  have hpair : ∀ ε ∈ E₀,
      parityConj (cubeWeight ε) c * starRingEnd ℂ (parityConj (cubeWeight ε) c) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    intro ε _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, parityConj_norm]
  rw [Finset.prod_congr rfl hpair, Finset.prod_const]
  have hcard : 2 * E₀.card = 2 ^ q := by
    have hbij : E₁.card = E₀.card := by
      refine Finset.card_bij (fun ε _ => Function.update ε k0 false) ?_ ?_ ?_
      · intro ε _; simp [E₀]
      · intro ε₁ h₁ ε₂ h₂ heq
        simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        ext j
        by_cases hjk : j = k0
        · subst hjk; rw [h₁, h₂]
        · have := congr_fun heq j; simpa [Function.update, hjk] using this
      · intro ε hε
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hε
        refine ⟨Function.update ε k0 true, by simp [E₁], ?_⟩
        ext j
        by_cases hjk : j = k0
        · subst hjk; simp [hε]
        · simp [Function.update, hjk]
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hbij] at htot
    omega
  rw [← Complex.ofReal_pow, ← pow_mul, hcard]

private lemma gowersNorm_const_mul {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) (c : ℂ) :
    gowersNorm q N (fun n => c * a n) = ‖c‖ * gowersNorm q N a := by
  have hN0 : N ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  by_cases hq1 : q = 1
  · subst hq1
    simp only [gowersNorm, hN0, Nat.one_ne_zero, or_self, ↓reduceIte]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((1 : ℂ) / (N : ℂ)) c, mul_assoc, norm_mul]
  · have hq2 : 2 ≤ q := by omega
    have hre_nn : 0 ≤ (gowersPow q N a).re := lemma7a_re_nonneg hN hq2 ha
    have hpow_eq : gowersPow q N (fun n => c * a n) =
        ((‖c‖ ^ (2 ^ q) : ℝ) : ℂ) * gowersPow q N a := by
      simp only [gowersPow, gowersInner, hN0, hq0, hq1, or_self, ↓reduceIte]
      have hterm : ∀ (n : ℤ) (h : Fin q → Finset.Ioo (-(N : ℤ)) (N : ℤ)),
          ∏ ε : Fin q → Bool, parityConj (cubeWeight ε) (c * a (n + cubeDot ε (fun j => (h j).1))) =
          ((‖c‖ ^ (2 ^ q) : ℝ) : ℂ) *
            ∏ ε : Fin q → Bool, parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1))) := by
        intro n h
        have h1 : ∀ ε : Fin q → Bool,
            parityConj (cubeWeight ε) (c * a (n + cubeDot ε (fun j => (h j).1))) =
              parityConj (cubeWeight ε) c *
                parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1))) :=
          fun ε => parityConj_mul _ _ _
        simp_rw [h1]
        rw [Finset.prod_mul_distrib, prod_parityConj_const hq c]
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    simp only [gowersNorm, hN0, hq0, hq1, or_self, ↓reduceIte]
    rw [hpow_eq, Complex.re_ofReal_mul, Real.mul_rpow (pow_nonneg (norm_nonneg c) _) hre_nn]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c)]
    have hexp : ((2 ^ q : ℕ) : ℝ) * (1 / (2 ^ q : ℝ)) = 1 := by
      push_cast
      exact mul_one_div_cancel (by positivity)
    rw [hexp, Real.rpow_one]

lemma gowersNorm_finset_sum_le' {ι : Type*} {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    (S : Finset ι) (g : ι → ℤ → ℂ) (hg : ∀ i ∈ S, IsSupportedOnIcc N (g i)) :
    gowersNorm q N (fun n => ∑ i ∈ S, g i n) ≤ ∑ i ∈ S, gowersNorm q N (g i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    change gowersNorm q N (0 : ℤ → ℂ) ≤ 0
    rw [gowersNorm_zero]
  | @insert a S ha ih =>
    have hsupp_a : IsSupportedOnIcc N (g a) := hg a (Finset.mem_insert_self a S)
    have hsupp_S : IsSupportedOnIcc N (fun n => ∑ i ∈ S, g i n) := by
      intro n hn
      exact Finset.sum_eq_zero fun i hi => hg i (Finset.mem_insert_of_mem hi) n hn
    have hfun : (fun n => ∑ i ∈ insert a S, g i n) = g a + (fun n => ∑ i ∈ S, g i n) := by
      ext n; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact le_trans (lemma7a_triangle hN hq hsupp_a hsupp_S)
      (add_le_add le_rfl (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

/-! ### 4. Collision + quantitative mixing bound on box averages -/

private lemma minSep_ge_of_not_mem_badCollisionSet {m r N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    (w : Fin m → Fin r → ℤ) {n : Fin m → ℤ}
    (hn_box : n ∈ Fintype.piFinset (fun _ : Fin m => Finset.Ioo (-(N : ℤ)) (N : ℤ)))
    (hn_good : n ∉ badCollisionSet w N) :
    Function.Injective (cubeVertexVec w n) ∧
      Real.sqrt (N : ℝ) ≤
        (minSep (Finset.univ.image (cubeVertexVec w n)) : ℝ) := by
  classical
  have hsep : ∀ ε ε' : Fin m → Bool, ε ≠ ε' →
      Real.sqrt (N : ℝ) ≤
        (vecSupNorm (fun c => cubeVertexVec w n ε c - cubeVertexVec w n ε' c) : ℝ) := by
    intro ε ε' hne
    by_contra hlt
    push Not at hlt
    apply hn_good
    simp only [badCollisionSet, Finset.mem_filter]
    exact ⟨hn_box, ε, ε', hne, hlt⟩
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hinj : Function.Injective (cubeVertexVec w n) := by
    intro ε ε' heq
    by_contra hne
    have h1 := hsep ε ε' hne
    have hzero : vecSupNorm (fun c => cubeVertexVec w n ε c - cubeVertexVec w n ε' c) = 0 := by
      unfold vecSupNorm
      simp [heq]
    rw [hzero, Nat.cast_zero] at h1
    linarith
  refine ⟨hinj, ?_⟩
  let F : Finset (Fin r → ℤ) := Finset.univ.image (cubeVertexVec w n)
  let S : Finset ℕ := F.offDiag.image (fun p => vecSupNorm (fun c => p.1 c - p.2 c))
  have hS_nonempty : S.Nonempty := by
    let ε₀ : Fin m → Bool := fun _ => false
    let ε₁ : Fin m → Bool := fun _ => true
    have hne : ε₀ ≠ ε₁ := by
      intro heq
      have := congrFun heq ⟨0, by omega⟩
      simp [ε₀, ε₁] at this
    have hp : (cubeVertexVec w n ε₀, cubeVertexVec w n ε₁) ∈ F.offDiag := by
      refine Finset.mem_offDiag.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h => hne (hinj h)⟩
    exact ⟨_, Finset.mem_image_of_mem _ hp⟩
  obtain ⟨d, hd_eq⟩ := Finset.min_of_nonempty hS_nonempty
  have hd_mem : d ∈ S := Finset.mem_of_min hd_eq
  have hmin_eq : minSep F = d := by
    unfold minSep
    change S.min.untopD 0 = d
    rw [hd_eq]
    rfl
  rw [hmin_eq]
  rcases Finset.mem_image.mp hd_mem with ⟨p, hp_off, rfl⟩
  rcases Finset.mem_offDiag.mp hp_off with ⟨hp1, hp2, hpne⟩
  rcases Finset.mem_image.mp hp1 with ⟨ε, _, hε⟩
  rcases Finset.mem_image.mp hp2 with ⟨ε', _, hε'⟩
  have hne : ε ≠ ε' := fun h => hpne (by rw [← hε, ← hε', h])
  rw [← hε, ← hε']
  exact hsep ε ε' hne

/-- Core box-average bound combining `HasQuantMixing` with `Lemma11_Collision`:
for a 1-bounded `f` satisfying the `2^m`-mixing bound `(C_f, β)` and nonzero shift vectors
`w : Fin m → Fin r → ℤ`, the normalized box average of
`|∫ ∏_ε C^{|ε|} f(T^{u(ε; n)} x) dμ|` is bounded by
`2^m * C_f * 2^β * (log N)^{-β} + 6^{m+1} * N^{-1/2}` for all `N ≥ 2`. -/
lemma box_avg_le_of_quantMixing {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    (w : Fin m → Fin r → ℤ) (hw : ∀ j, w j ≠ 0)
    {f : X → ℂ} (hf_bdd : ∀ x, ‖f x‖ ≤ 1)
    {C_f β : ℝ} (hCf : 0 ≤ C_f) (hβ : 0 < β)
    (hmix : ∀ (F : Finset (Fin r → ℤ)), F.card = 2 ^ m →
      ∀ (sgn : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ u ∈ F, parityConj (sgn u) (f (actX.act (Multiplicative.ofAdd u) x)) ∂μ‖ ≤
          C_f * (Real.log (2 + (minSep F : ℝ))) ^ (-β))
    {N : ℕ} (hN : 2 ≤ N) :
    ((1 : ℝ) / (N : ℝ) ^ m) *
      ∑ n ∈ Fintype.piFinset (fun _ : Fin m => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
        ‖∫ x, ∏ ε : Fin m → Bool,
          parityConj (cubeWeight ε)
            (f (actX.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x)) ∂μ‖ ≤
      ((2 : ℝ) ^ m * C_f * (2 : ℝ) ^ β) * (Real.log (N : ℝ)) ^ (-β) +
        (6 : ℝ) ^ (m + 1) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let box : Finset (Fin m → ℤ) :=
    Fintype.piFinset (fun _ : Fin m => Finset.Ioo (-(N : ℤ)) (N : ℤ))
  let B : Finset (Fin m → ℤ) := badCollisionSet w N
  have hB_sub : B ⊆ box := Finset.filter_subset _ _
  let term : (Fin m → ℤ) → ℝ := fun n =>
    ‖∫ x, ∏ ε : Fin m → Bool,
      parityConj (cubeWeight ε)
        (f (actX.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x)) ∂μ‖
  have hterm_le_one : ∀ n : Fin m → ℤ, term n ≤ 1 := by
    intro n
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hpt : ∀ x : X,
        ‖∏ ε : Fin m → Bool,
          parityConj (cubeWeight ε)
            (f (actX.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x))‖ ≤ 1 := by
      intro x
      rw [norm_prod]
      calc ∏ ε : Fin m → Bool,
              ‖parityConj (cubeWeight ε)
                (f (actX.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x))‖
          ≤ ∏ _ε : Fin m → Bool, (1 : ℝ) := by
            gcongr with ε _
            rw [parityConj_norm]
            exact hf_bdd _
        _ = 1 := by simp
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_const (1 : ℝ)) (ae_of_all _ hpt)) ?_
    simp
  have hterm_good : ∀ n ∈ box \ B,
      term n ≤ C_f * (2 : ℝ) ^ β * (Real.log (N : ℝ)) ^ (-β) := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    obtain ⟨hinj, hsep⟩ := minSep_ge_of_not_mem_badCollisionSet hm hN w hn.1 hn.2
    let F : Finset (Fin r → ℤ) := Finset.univ.image (cubeVertexVec w n)
    have hF_card : F.card = 2 ^ m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    let sgn : (Fin r → ℤ) → ℕ := fun u =>
      if h : ∃ ε : Fin m → Bool, cubeVertexVec w n ε = u then cubeWeight (Classical.choose h) else 0
    have hsgn_eq : ∀ ε : Fin m → Bool, sgn (cubeVertexVec w n ε) = cubeWeight ε := by
      intro ε
      have hex : ∃ ε' : Fin m → Bool, cubeVertexVec w n ε' = cubeVertexVec w n ε := ⟨ε, rfl⟩
      simp only [sgn, hex, ↓reduceDIte]
      have hch := Classical.choose_spec hex
      rw [hinj hch]
    have hprod_eq : ∀ x : X,
        (∏ ε : Fin m → Bool,
          parityConj (cubeWeight ε)
            (f (actX.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x))) =
        ∏ u ∈ F, parityConj (sgn u) (f (actX.act (Multiplicative.ofAdd u) x)) := by
      intro x
      symm
      rw [Finset.prod_image (fun ε₁ _ ε₂ _ h => hinj h)]
      refine Finset.prod_congr rfl fun ε _ => ?_
      rw [hsgn_eq ε]
    have hmix_n : term n ≤ C_f * (Real.log (2 + (minSep F : ℝ))) ^ (-β) := by
      dsimp only [term]
      simp_rw [hprod_eq]
      exact hmix F hF_card sgn
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (2 + (minSep F : ℝ)) := by
      have h1 : Real.sqrt (N : ℝ) ≤ 2 + (minSep F : ℝ) := by linarith
      have h2 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.log (2 + (minSep F : ℝ)) :=
        Real.log_le_log (Real.sqrt_pos.mpr hNpos) h1
      rw [Real.log_sqrt hNpos.le] at h2
      linarith
    have hrpow_le : (Real.log (2 + (minSep F : ℝ))) ^ (-β) ≤
        ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlog_ge (by linarith)
    have hrpow_eq : ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ (-β) =
        (2 : ℝ) ^ β * (Real.log (N : ℝ)) ^ (-β) := by
      rw [Real.mul_rpow (by positivity) hlogN_pos.le]
      congr 1
      rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    calc term n ≤ C_f * (Real.log (2 + (minSep F : ℝ))) ^ (-β) := hmix_n
      _ ≤ C_f * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ (-β) :=
          mul_le_mul_of_nonneg_left hrpow_le hCf
      _ = C_f * (2 : ℝ) ^ β * (Real.log (N : ℝ)) ^ (-β) := by rw [hrpow_eq]; ring
  have hsplit : ∑ n ∈ box, term n = (∑ n ∈ box \ B, term n) + ∑ n ∈ B, term n :=
    (Finset.sum_sdiff hB_sub).symm
  have hgood_sum : ∑ n ∈ box \ B, term n ≤
      ((2 : ℝ) ^ m * (N : ℝ) ^ m) * (C_f * (2 : ℝ) ^ β * (Real.log (N : ℝ)) ^ (-β)) := by
    have hbox_card : (box.card : ℝ) ≤ (2 : ℝ) ^ m * (N : ℝ) ^ m := by
      have hnat : box.card ≤ (2 * N) ^ m := by
        dsimp only [box]
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left (card_Ioo_neg_nat_le N) m
      have hcast : (box.card : ℝ) ≤ ((2 * N) ^ m : ℝ) := by exact_mod_cast hnat
      simpa [mul_pow] using hcast
    have hsdiff_card : ((box \ B).card : ℝ) ≤ (2 : ℝ) ^ m * (N : ℝ) ^ m :=
      le_trans (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) hbox_card
    calc ∑ n ∈ box \ B, term n
        ≤ ∑ _n ∈ box \ B, (C_f * (2 : ℝ) ^ β * (Real.log (N : ℝ)) ^ (-β)) :=
          Finset.sum_le_sum hterm_good
      _ = ((box \ B).card : ℝ) * (C_f * (2 : ℝ) ^ β * (Real.log (N : ℝ)) ^ (-β)) := by simp
      _ ≤ ((2 : ℝ) ^ m * (N : ℝ) ^ m) * (C_f * (2 : ℝ) ^ β * (Real.log (N : ℝ)) ^ (-β)) :=
          mul_le_mul_of_nonneg_right hsdiff_card
            (mul_nonneg (mul_nonneg hCf (Real.rpow_nonneg (by positivity) _))
              (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) _))
  have hbad_sum : ∑ n ∈ B, term n ≤ (6 : ℝ) ^ (m + 1) * (N : ℝ) ^ ((m : ℝ) - 1 / 2) := by
    calc ∑ n ∈ B, term n
        ≤ ∑ _n ∈ B, (1 : ℝ) := Finset.sum_le_sum fun n _ => hterm_le_one n
      _ = (B.card : ℝ) := by simp
      _ ≤ (6 : ℝ) ^ (m + 1) * (N : ℝ) ^ ((m : ℝ) - 1 / 2) :=
          lemma11_collision_count hm hr w hw N hN
  rw [hsplit, mul_add]
  apply add_le_add
  · calc ((1 : ℝ) / (N : ℝ) ^ m) * ∑ n ∈ box \ B, term n
        ≤ ((1 : ℝ) / (N : ℝ) ^ m) *
            (((2 : ℝ) ^ m * (N : ℝ) ^ m) * (C_f * (2 : ℝ) ^ β * (Real.log (N : ℝ)) ^ (-β))) :=
          mul_le_mul_of_nonneg_left hgood_sum (by positivity)
      _ = ((2 : ℝ) ^ m * C_f * (2 : ℝ) ^ β) * (Real.log (N : ℝ)) ^ (-β) := by
          have hNm : (N : ℝ) ^ m ≠ 0 := by positivity
          field_simp
  · calc ((1 : ℝ) / (N : ℝ) ^ m) * ∑ n ∈ B, term n
        ≤ ((1 : ℝ) / (N : ℝ) ^ m) * ((6 : ℝ) ^ (m + 1) * (N : ℝ) ^ ((m : ℝ) - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hbad_sum (by positivity)
      _ = (6 : ℝ) ^ (m + 1) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hdiv : ((1 : ℝ) / (N : ℝ) ^ m) * (N : ℝ) ^ ((m : ℝ) - 1 / 2) =
              (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [one_div, ← Real.rpow_natCast (N : ℝ) m, ← Real.rpow_neg hNpos.le,
              ← Real.rpow_add hNpos]
            congr 1; ring
          rw [mul_left_comm, hdiv]

/-! ### 5. Lacunary summability of logarithmic + power bounds -/

/-- Raising an upper bound `I^(2^k) ≤ K * (C₁ (log N)^{-β} + C₂ N^{-1/2})` to power `1 / 2^k`
and summing along any lacunary sequence `N_j = ⌊(1 + η)^j⌋` (`η ∈ (0, 1)`) yields a summable
series whenever `β > 2^k`. -/
lemma summable_lacunary_of_pow_le {k : ℕ} {I : ℕ → ℝ}
    (hI_nn : ∀ N, 0 ≤ I N)
    {K C₁ C₂ β : ℝ} (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hβ : (2 : ℝ) ^ k < β)
    (hbound : ∀ N : ℕ, 2 ≤ N →
      (I N) ^ (2 ^ k) ≤ K * (C₁ * (Real.log (N : ℝ)) ^ (-β) + C₂ * (N : ℝ) ^ (-(1 / 2 : ℝ))))
    (η : ℚ) (hη0 : 0 < (η : ℝ)) (_hη1 : (η : ℝ) < 1) :
    Summable (fun j : ℕ => I (Nat.floor ((1 + (η : ℝ)) ^ j))) := by
  set p : ℝ := β / (2 : ℝ) ^ k
  have hp1 : 1 < p := by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [one_lt_div h2k]
    exact hβ
  set α : ℝ := 1 / (2 : ℝ) ^ (k + 1)
  have hα : 0 < α := by positivity
  set inv2k : ℝ := 1 / (2 : ℝ) ^ k
  have hinv2k_pos : 0 < inv2k := by positivity
  have hI_le : ∀ N : ℕ, 2 ≤ N →
      I N ≤ (2 * K * C₁) ^ inv2k * (Real.log (N : ℝ)) ^ (-p) +
            (2 * K * C₂) ^ inv2k * (N : ℝ) ^ (-α) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h1 := hbound N hN
    set A : ℝ := K * C₁ * (Real.log (N : ℝ)) ^ (-β)
    set B : ℝ := K * C₂ * (N : ℝ) ^ (-(1 / 2 : ℝ))
    have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg hK hC₁) (Real.rpow_nonneg hlogN.le _)
    have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hK hC₂) (Real.rpow_nonneg hNpos.le _)
    have hI_pow : (I N) ^ (2 ^ k) ≤ A + B := by
      simpa only [A, B, mul_add, mul_assoc] using h1
    have hAB_le : A + B ≤ 2 * max A B := by
      have := le_max_left A B; have := le_max_right A B; linarith
    have hrpow_I : I N = ((I N) ^ (2 ^ k)) ^ inv2k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hI_nn N)]
      have hexp : ((2 ^ k : ℕ) : ℝ) * inv2k = 1 := by
        dsimp only [inv2k]
        push_cast
        exact mul_one_div_cancel (by positivity)
      rw [hexp, Real.rpow_one]
    have hmax_le : (2 * max A B) ^ inv2k ≤ (2 * A) ^ inv2k + (2 * B) ^ inv2k := by
      rcases le_total A B with hle | hle
      · rw [max_eq_right hle]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
      · rw [max_eq_left hle]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _)
    have h2A : (2 * A) ^ inv2k = (2 * K * C₁) ^ inv2k * (Real.log (N : ℝ)) ^ (-p) := by
      have : 2 * A = (2 * K * C₁) * (Real.log (N : ℝ)) ^ (-β) := by dsimp [A]; ring
      rw [this, Real.mul_rpow (by positivity) (Real.rpow_nonneg hlogN.le _),
        ← Real.rpow_mul hlogN.le]
      congr 2; dsimp [p, inv2k]; ring
    have h2B : (2 * B) ^ inv2k = (2 * K * C₂) ^ inv2k * (N : ℝ) ^ (-α) := by
      have : 2 * B = (2 * K * C₂) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by dsimp [B]; ring
      rw [this, Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _),
        ← Real.rpow_mul hNpos.le]
      congr 2; dsimp [α, inv2k]; rw [pow_succ]; ring
    calc I N = ((I N) ^ (2 ^ k)) ^ inv2k := hrpow_I
      _ ≤ (2 * max A B) ^ inv2k :=
          Real.rpow_le_rpow (pow_nonneg (hI_nn N) _) (le_trans hI_pow hAB_le) hinv2k_pos.le
      _ ≤ (2 * A) ^ inv2k + (2 * B) ^ inv2k := hmax_le
      _ = _ := by rw [h2A, h2B]
  have hlogη : 0 < Real.log (1 + (η : ℝ)) := Real.log_pos (by linarith)
  obtain ⟨J₁, hJ₁⟩ := (tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt
    (by linarith : (1 : ℝ) < 1 + (η : ℝ)))) (4 : ℝ)
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (2 * Real.log 2 / Real.log (1 + (η : ℝ)))
  let J₀ : ℕ := max (max J₁ J₂) 1
  rw [← summable_nat_add_iff J₀]
  let c₁ : ℝ := (2 * K * C₁) ^ inv2k * (Real.log (1 + (η : ℝ)) / 2) ^ (-p)
  let c₂ : ℝ := (2 * K * C₂) ^ inv2k * (1 / 2 : ℝ) ^ (-α)
  let r_geom : ℝ := (1 + (η : ℝ)) ^ (-α)
  have hr_nn : 0 ≤ r_geom := Real.rpow_nonneg (by linarith) _
  have hr_lt : r_geom < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hsum1 : Summable (fun j : ℕ => c₁ * (((j + J₀ : ℕ) : ℝ) ^ p)⁻¹) := by
    have hp_sum : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp1
    exact ((summable_nat_add_iff J₀).mpr hp_sum).mul_left c₁
  have hsum2 : Summable (fun j : ℕ => c₂ * r_geom ^ (j + J₀)) := by
    have hgeom : Summable (fun n : ℕ => r_geom ^ n) := summable_geometric_of_lt_one hr_nn hr_lt
    exact ((summable_nat_add_iff J₀).mpr hgeom).mul_left c₂
  refine Summable.of_nonneg_of_le (fun j => hI_nn _) (fun j => ?_) (hsum1.add hsum2)
  set n := j + J₀
  have hn1 : J₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_add_left J₀ j)
  have hn2 : J₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_add_left J₀ j)
  have hn_pos : 1 ≤ n := le_trans (le_max_right _ _) (Nat.le_add_left J₀ j)
  have hpow4 : (4 : ℝ) ≤ (1 + (η : ℝ)) ^ n := hJ₁ n hn1
  set N : ℕ := Nat.floor ((1 + (η : ℝ)) ^ n)
  have hN2 : 2 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hN_ge : (1 / 2 : ℝ) * (1 + (η : ℝ)) ^ n ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 + (η : ℝ)) ^ n)
    linarith
  have hlogN_ge : (Real.log (1 + (η : ℝ)) / 2) * (n : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.log ((1 / 2 : ℝ) * (1 + (η : ℝ)) ^ n) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hN_ge
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, one_div, Real.log_inv] at h1
    have h2 : 2 * Real.log 2 / Real.log (1 + (η : ℝ)) < (n : ℝ) :=
      lt_of_lt_of_le hJ₂ (by exact_mod_cast hn2)
    have h3 : 2 * Real.log 2 < (n : ℝ) * Real.log (1 + (η : ℝ)) := by
      rwa [div_lt_iff₀ hlogη] at h2
    linarith
  have hterm1 : (Real.log (N : ℝ)) ^ (-p) ≤
      (Real.log (1 + (η : ℝ)) / 2) ^ (-p) * (((n : ℝ) ^ p)⁻¹) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hlogN_ge (by linarith : -p ≤ 0)
    rw [Real.mul_rpow (by positivity) hnpos.le, Real.rpow_neg hnpos.le] at hle
    exact hle
  have hterm2 : (N : ℝ) ^ (-α) ≤ (1 / 2 : ℝ) ^ (-α) * r_geom ^ n := by
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge (by linarith : -α ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (1 + (η : ℝ)) n,
      ← Real.rpow_mul (by linarith), mul_comm (n : ℝ) (-α), Real.rpow_mul (by linarith),
      Real.rpow_natCast] at hle
    exact hle
  calc I N
      ≤ (2 * K * C₁) ^ inv2k * (Real.log (N : ℝ)) ^ (-p) +
        (2 * K * C₂) ^ inv2k * (N : ℝ) ^ (-α) := hI_le N hN2
    _ ≤ (2 * K * C₁) ^ inv2k * ((Real.log (1 + (η : ℝ)) / 2) ^ (-p) * (((n : ℝ) ^ p)⁻¹)) +
        (2 * K * C₂) ^ inv2k * ((1 / 2 : ℝ) ^ (-α) * r_geom ^ n) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hterm1 (Real.rpow_nonneg (by positivity) _))
          (mul_le_mul_of_nonneg_left hterm2 (Real.rpow_nonneg (by positivity) _))
    _ = c₁ * (((n : ℝ) ^ p)⁻¹) + c₂ * r_geom ^ n := by
        dsimp only [c₁, c₂]; ring

/-! ### 6. Extension-lift identities for `π : Y → X` and `actX` -/

private lemma actX_ofAdd_add {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    (u v : Fin r → ℤ) (x : X) :
    actX.act (Multiplicative.ofAdd (u + v)) x =
      actX.act (Multiplicative.ofAdd u) (actX.act (Multiplicative.ofAdd v) x) := by
  rw [ofAdd_add, actX.act_mul]

private lemma actX_ofAdd_zero {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ) (x : X) :
    actX.act (Multiplicative.ofAdd (0 : Fin r → ℤ)) x = x := by
  simpa using actX.act_one x

private lemma lift_symm {r : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {π : Y → X} {T : Y ≃ᵐ Y} {v : Fin r → ℤ}
    (hlift : ∀ y, π (T y) = actX.act (Multiplicative.ofAdd v) (π y)) (y : Y) :
    π (T.symm y) = actX.act (Multiplicative.ofAdd (-v)) (π y) := by
  have h1 := hlift (T.symm y)
  rw [MeasurableEquiv.apply_symm_apply] at h1
  calc π (T.symm y)
      = actX.act (Multiplicative.ofAdd (-v + v)) (π (T.symm y)) := by
        rw [neg_add_cancel, actX_ofAdd_zero]
    _ = actX.act (Multiplicative.ofAdd (-v)) (actX.act (Multiplicative.ofAdd v) (π (T.symm y))) :=
        actX_ofAdd_add actX (-v) v _
    _ = actX.act (Multiplicative.ofAdd (-v)) (π y) := by rw [← h1]

private lemma lift_zpowMap {r : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {π : Y → X} {T : Y ≃ᵐ Y} {v : Fin r → ℤ}
    (hlift : ∀ y, π (T y) = actX.act (Multiplicative.ofAdd v) (π y)) (n : ℤ) (y : Y) :
    π (zpowMap T n y) = actX.act (Multiplicative.ofAdd (n • v)) (π y) := by
  have hnat : ∀ (k : ℕ) (z : Y),
      π ((T.toEquiv ^ k) z) = actX.act (Multiplicative.ofAdd ((k : ℤ) • v)) (π z) := by
    intro k
    induction k with
    | zero => intro z; simp [actX.act_one]
    | succ k ih =>
      intro z
      rw [pow_succ', Equiv.Perm.mul_apply]
      change π (T ((T.toEquiv ^ k) z)) = _
      rw [hlift, ih, ← actX_ofAdd_add]
      apply congrArg (fun u => actX.act (Multiplicative.ofAdd u) (π z))
      ext c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  have hnat_inv : ∀ (k : ℕ) (z : Y),
      π ((T.symm.toEquiv ^ k) z) = actX.act (Multiplicative.ofAdd ((-(k : ℤ)) • v)) (π z) := by
    intro k
    induction k with
    | zero => intro z; simp [actX.act_one]
    | succ k ih =>
      intro z
      rw [pow_succ', Equiv.Perm.mul_apply]
      change π (T.symm ((T.symm.toEquiv ^ k) z)) = _
      rw [lift_symm actX hlift, ih, ← actX_ofAdd_add]
      apply congrArg (fun u => actX.act (Multiplicative.ofAdd u) (π z))
      ext c
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  cases n with
  | ofNat k => exact hnat k y
  | negSucc k =>
    change π (((T.toEquiv ^ (k + 1))⁻¹) y) = _
    rw [← inv_pow]
    have heq : (T.toEquiv⁻¹ ^ (k + 1)) y = (T.symm.toEquiv ^ (k + 1)) y := rfl
    rw [heq, hnat_inv (k + 1) y]
    apply congrArg (fun u => actX.act (Multiplicative.ofAdd u) (π y))
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, Int.negSucc_eq]
    push_cast
    ring

private lemma lift_composeShifts {r m : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {π : Y → X} {S : Fin m → Y ≃ᵐ Y} {w : Fin m → Fin r → ℤ}
    (hlift : ∀ j y, π (S j y) = actX.act (Multiplicative.ofAdd (w j)) (π y))
    (u : Fin m → ℤ) (y : Y) :
    π (composeShifts S u y) =
      actX.act (Multiplicative.ofAdd (fun c => ∑ j : Fin m, u j * w j c)) (π y) := by
  induction m with
  | zero =>
    simp only [composeShifts, List.finRange_zero, List.foldr_nil, Equiv.Perm.one_apply,
      Finset.univ_eq_empty, Finset.sum_empty]
    change π y = actX.act (Multiplicative.ofAdd (0 : Fin r → ℤ)) (π y)
    rw [actX_ofAdd_zero]
  | succ m ih =>
    have hcons : composeShifts S u =
        ((S 0).toEquiv ^ u 0) *
          composeShifts (fun j : Fin m => S j.succ) (fun j : Fin m => u j.succ) := by
      unfold composeShifts
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
    rw [hcons, Equiv.Perm.mul_apply]
    change π (zpowMap (S 0) (u 0)
      (composeShifts (fun j : Fin m => S j.succ) (fun j : Fin m => u j.succ) y)) = _
    rw [lift_zpowMap actX (hlift 0), ih (fun j => hlift j.succ), ← actX_ofAdd_add]
    apply congrArg (fun a => actX.act (Multiplicative.ofAdd a) (π y))
    ext c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ]

/-- Pulling a box-seminorm integral on `Y` down to `X` along a measure-preserving lift `π : Y → X`. -/
lemma integral_iterMapMulDiff_lift {r m : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y}
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {π : Y → X} (hπ : MeasurePreserving π μY μ)
    {S : Fin m → Y ≃ᵐ Y} {w : Fin m → Fin r → ℤ}
    (hlift : ∀ j y, π (S j y) = actX.act (Multiplicative.ofAdd (w j)) (π y))
    {f : X → ℂ} (hf_meas : Measurable f)
    (n : Fin m → ℤ) :
    ∫ y, iterMapMulDiff S n (fun y => f (π y)) y ∂μY =
      ∫ x, ∏ ε : Fin m → Bool,
        parityConj (cubeWeight ε)
          (f (actX.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x)) ∂μ := by
  let H : X → ℂ := fun x =>
    ∏ ε : Fin m → Bool,
      parityConj (cubeWeight ε)
        (f (actX.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x))
  have hpt : ∀ y : Y, iterMapMulDiff S n (fun y => f (π y)) y = H (π y) := by
    intro y
    unfold iterMapMulDiff
    dsimp only [H]
    refine Finset.prod_congr rfl fun ε _ => ?_
    rw [lift_composeShifts actX hlift]
    apply congrArg (fun u => parityConj (cubeWeight ε) (f (actX.act (Multiplicative.ofAdd u) (π y))))
    ext c
    unfold cubeVertexVec
    refine Finset.sum_congr rfl fun j _ => ?_
    cases ε j <;> simp
  have hmeas_H : Measurable H := by
    refine Finset.measurable_prod _ fun ε _ => ?_
    exact (measurable_parityConj _).comp (hf_meas.comp (actX.act _).measurable)
  change ∫ y, iterMapMulDiff S n (fun y => f (π y)) y ∂μY = ∫ x, H x ∂μ
  simp_rw [hpt]
  rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable
    (by rw [hπ.map_eq]; exact hmeas_H.aestronglyMeasurable)]

private lemma lift_slotDirections {r k : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {π : Y → X} {T : Fin (k + 1) → Y ≃ᵐ Y} {v : Fin (k + 1) → Fin r → ℤ}
    (hlift : ∀ m y, π (T m y) = actX.act (Multiplicative.ofAdd (v m)) (π y))
    (l : Fin (k + 1)) (j : Fin (k + 1)) (y : Y) :
    π (slotDirections T l j y) =
      actX.act (Multiplicative.ofAdd
        (Fin.cons (α := fun _ => Fin r → ℤ) (v l)
          (fun m : Fin k => v l - v (l.succAbove m)) j)) (π y) := by
  refine Fin.cases ?_ ?_ j
  · simpa [slotDirections] using hlift l y
  · intro m
    simp only [slotDirections, Fin.cons_succ, MeasurableEquiv.trans_apply]
    rw [hlift l, lift_symm actX (hlift (l.succAbove m)), ← actX_ofAdd_add, sub_eq_add_neg]

/-! ### 7. Slot-`l` `L^2`-density transfer (both untwisted and twisted) -/

private lemma norm_unitary_entry_le_one' {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (a b : Fin d) :
    ‖U.1 a b‖ ≤ 1 := by
  have hU := Matrix.mem_unitaryGroup_iff.mp U.2
  have hdiag : (U.1 * star U.1) a a = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ c : Fin d, ‖U.1 a c‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hdiag
    simp only [Complex.one_re, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun c _ => ?_
    change ‖U.1 a c‖ ^ 2 = (U.1 a c * starRingEnd ℂ (U.1 a c)).re
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hle : ‖U.1 a b‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun c _ => sq_nonneg (‖U.1 a c‖)) (Finset.mem_univ b)
  nlinarith [norm_nonneg (U.1 a b)]

private lemma measurable_cocycleIterate {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (R : Y ≃ᵐ Y) {A : Y → Matrix.unitaryGroup (Fin d) ℂ} (hA : Measurable A) :
    ∀ n : ℕ, Measurable (cocycleIterate R A n)
  | 0 => measurable_const
  | n + 1 => (hA.comp (measurable_zpowMap R (n : ℤ))).mul (measurable_cocycleIterate R hA n)

private lemma measurable_twistedProdSeq_at {Y : Type*} [MeasurableSpace Y] {k d : ℕ}
    (T : Fin k → Y ≃ᵐ Y) (i j : Fin k)
    {A : Y → Matrix.unitaryGroup (Fin d) ℂ} (hA : Measurable A)
    (a b : Fin d) {f : Fin k → Y → ℂ} (hf_meas : ∀ m, Measurable (f m)) (n : ℤ) :
    Measurable (fun y : Y => twistedProdSeq T i j A a b f y n) := by
  unfold twistedProdSeq
  split_ifs
  · refine Measurable.mul ?_ (Finset.measurable_prod _ fun m _ =>
        (hf_meas m).comp (measurable_zpowMap (T m) n))
    exact (Matrix.measurable_apply.comp measurable_subtypeVal).comp
      ((measurable_cocycleIterate ((T j).symm.trans (T i)) hA n.toNat).comp
        (measurable_zpowMap (T j) n))
  · exact measurable_const

private lemma norm_twistedProdSeq_le {Y : Type*} [MeasurableSpace Y] {k d : ℕ}
    (T : Fin k → Y ≃ᵐ Y) (i j : Fin k)
    (A : Y → Matrix.unitaryGroup (Fin d) ℂ) (a b : Fin d)
    {f : Fin k → Y → ℂ} (hf_bdd : ∀ m y, ‖f m y‖ ≤ 1) (y : Y) (n : ℤ) :
    ‖twistedProdSeq T i j A a b f y n‖ ≤ 1 := by
  unfold twistedProdSeq
  split_ifs
  · rw [norm_mul, norm_prod]
    refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (norm_unitary_entry_le_one' _ a b) |>.trans ?_
    calc ∏ m : Fin k, ‖f m (zpowMap (T m) n y)‖
        ≤ ∏ _m : Fin k, (1 : ℝ) := by gcongr with m _; exact hf_bdd m _
      _ = 1 := by simp
  · simp

private lemma integral_norm_le_sqrt_integral_norm_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℂ} (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C)
    {ε : ℝ} (hε : 0 ≤ ε) (hsq : ∫ x, ‖g x‖ ^ 2 ∂μ ≤ ε ^ 2) :
    ∫ x, ‖g x‖ ∂μ ≤ ε := by
  rcases hg_bdd with ⟨C, hC⟩
  set M := max C 0
  have hM : ∀ x, ‖g x‖ ≤ M := fun x => le_trans (hC x) (le_max_left _ _)
  have hint1 : Integrable (fun x => ‖g x‖) μ :=
    Integrable.of_bound hg_meas.norm.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hM x)
  have hint2 : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    Integrable.of_bound (hg_meas.norm.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2)
  set c : ℝ := ∫ x, ‖g x‖ ∂μ
  have hnn : 0 ≤ ∫ x, (‖g x‖ - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun x => (‖g x‖ - c) ^ 2) = fun x => (‖g x‖ ^ 2 - (2 * c) * ‖g x‖) + c ^ 2 := by
    ext x; ring
  have hint_sub : Integrable (fun x => ‖g x‖ ^ 2 - (2 * c) * ‖g x‖) μ :=
    hint2.sub (hint1.const_mul (2 * c))
  rw [hexp, integral_add hint_sub (integrable_const (c ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnn
  have hcs : c ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by dsimp only [c] at hnn ⊢; linarith
  have hc_nn : 0 ≤ c := integral_nonneg fun _ => norm_nonneg _
  nlinarith

private lemma tendsto_finset_sum_zero {ι E : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (f : ι → ℕ → E) (hf : ∀ i ∈ S, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ∑ i ∈ S, f i N) atTop (nhds 0) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa using h1.add h2

/-- Generic `L^2`-density transfer for fixed-weight multiple ergodic averages (`s = 0`). -/
lemma ae_tendsto_multAvg_of_dense_span
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    {π : Y → X} (hπ : MeasurePreserving π μY μ)
    {Tl : Y ≃ᵐ Y} (hTl : MeasurePreserving Tl μY μY)
    {𝒟 : Set (X → ℂ)} (h𝒟 : HasDenseMeanZeroSpan μ 𝒟)
    (G : (X → ℂ) → Y → ℤ → ℂ)
    (hG_add : ∀ h₁ h₂ y n, G (fun x => h₁ x + h₂ x) y n = G h₁ y n + G h₂ y n)
    (hG_smul : ∀ (c : ℂ) h y n, G (fun x => c * h x) y n = c * G h y n)
    (hG_zero : ∀ y n, G (fun _ => 0) y n = 0)
    (hG_sub_le : ∀ h₁ h₂ y (n : ℕ), 1 ≤ n →
      ‖G h₁ y (n : ℤ) - G h₂ y (n : ℤ)‖ ≤
        ‖h₁ (π (zpowMap Tl (n : ℤ) y)) - h₂ (π (zpowMap Tl (n : ℤ) y))‖)
    {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ ≤ 1)
    (h𝒟_vanish : ∀ g ∈ 𝒟, ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (G g y) N) atTop (nhds 0))
    {f_l : X → ℂ} (hfl_meas : Measurable f_l) (hfl_bdd : ∃ C : ℝ, ∀ x, ‖f_l x‖ ≤ C)
    (hfl_zero : ∫ x, f_l x ∂μ = 0) :
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (G f_l y) N) atTop (nhds 0) := by
  have hspan_vanish : ∀ (t : ℕ) (c : Fin t → ℂ) (g : Fin t → X → ℂ), (∀ i, g i ∈ 𝒟) →
      ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (G (fun x => ∑ i : Fin t, c i * g i x) y) N)
        atTop (nhds 0) := by
    intro t c g hg
    have hall : ∀ᵐ y ∂μY, ∀ i : Fin t, Tendsto (fun N : ℕ => multAvg w (G (g i) y) N) atTop (nhds 0) :=
      ae_all_iff.mpr fun i => h𝒟_vanish (g i) (hg i)
    filter_upwards [hall] with y hy
    have hlin : ∀ N : ℕ,
        multAvg w (G (fun x => ∑ i : Fin t, c i * g i x) y) N =
          ∑ i : Fin t, c i * multAvg w (G (g i) y) N := by
      intro N
      have hG_sum : ∀ (S : Finset (Fin t)) (n : ℤ),
          G (fun x => ∑ i ∈ S, c i * g i x) y n = ∑ i ∈ S, c i * G (g i) y n := by
        intro S n
        classical
        induction S using Finset.induction with
        | empty => simp [hG_zero]
        | @insert a S ha ih =>
          have heq : (fun x => ∑ i ∈ insert a S, c i * g i x) =
              fun x => (c a * g a x) + ∑ i ∈ S, c i * g i x := by
            ext x; exact Finset.sum_insert ha
          rw [heq, hG_add, hG_smul, ih, Finset.sum_insert ha]
      unfold multAvg
      split_ifs
      · simp
      · simp_rw [hG_sum Finset.univ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    simp_rw [hlin]
    exact tendsto_finset_sum_zero Finset.univ _ fun i _ => by simpa using (hy i).const_mul (c i)
  have hex : ∀ j : ℕ, ∃ (t : ℕ) (c : Fin t → ℂ) (g : Fin t → X → ℂ),
      (∀ i, g i ∈ 𝒟) ∧
      ∫ x, ‖f_l x - ∑ i : Fin t, c i * g i x‖ ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 :=
    fun j => h𝒟.2 f_l hfl_meas hfl_bdd hfl_zero ((1 / 2 : ℝ) ^ (j + 1)) (by positivity)
  choose t c g hg hL2 using hex
  let p : ℕ → X → ℂ := fun j x => ∑ i : Fin (t j), c j i * g j i x
  have hp_meas : ∀ j, Measurable (p j) := fun j =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul (h𝒟.1 (g j i) (hg j i)).1
  have hp_bdd : ∀ j, ∃ C : ℝ, ∀ x, ‖p j x‖ ≤ C := by
    intro j
    choose Cg hCg using fun i => (h𝒟.1 (g j i) (hg j i)).2.1
    refine ⟨∑ i : Fin (t j), ‖c j i‖ * max (Cg i) 0, fun x => ?_⟩
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (hCg i x) (le_max_left _ _)) (norm_nonneg _)
  let h : ℕ → Y → ℝ := fun j y => ‖f_l (π y) - p j (π y)‖
  have hh_nn : ∀ j y, 0 ≤ h j y := fun _ _ => norm_nonneg _
  have hh_int : ∀ j, Integrable (h j) μY := by
    intro j
    rcases hfl_bdd with ⟨C₁, hC₁⟩
    rcases hp_bdd j with ⟨C₂, hC₂⟩
    refine Integrable.of_bound
      (((hfl_meas.sub (hp_meas j)).comp hπ.measurable).norm.aestronglyMeasurable)
      (max C₁ 0 + max C₂ 0) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖f_l (π y) - p j (π y)‖ ≤ ‖f_l (π y)‖ + ‖p j (π y)‖ := norm_sub_le _ _
      _ ≤ max C₁ 0 + max C₂ 0 :=
          add_le_add (le_trans (hC₁ _) (le_max_left _ _)) (le_trans (hC₂ _) (le_max_left _ _))
  have hh_int_le : ∀ j, ∫ y, h j y ∂μY ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    intro j
    let H : X → ℝ := fun x => ‖f_l x - p j x‖
    have hpull : ∫ y, h j y ∂μY = ∫ x, H x ∂μ := by
      change ∫ y, H (π y) ∂μY = ∫ x, H x ∂μ
      rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable
        (by rw [hπ.map_eq]; exact (hfl_meas.sub (hp_meas j)).norm.aestronglyMeasurable)]
    rw [hpull]
    rcases hfl_bdd with ⟨C₁, hC₁⟩
    rcases hp_bdd j with ⟨C₂, hC₂⟩
    exact integral_norm_le_sqrt_integral_norm_sq (hfl_meas.sub (hp_meas j))
      ⟨max C₁ 0 + max C₂ 0, fun x =>
        le_trans (norm_sub_le _ _)
          (add_le_add (le_trans (hC₁ x) (le_max_left _ _)) (le_trans (hC₂ x) (le_max_left _ _)))⟩
      (by positivity) (hL2 j)
  have hh_sum : Summable (fun j : ℕ => ∫ y, h j y ∂μY) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (hh_nn j)) hh_int_le ?_
    have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (1 / 2 : ℝ)
    simpa [pow_succ'] using this
  have hbirk := ae_eventually_birkhoff_le hTl hh_nn hh_int hh_sum
  have hp_vanish : ∀ᵐ y ∂μY, ∀ j : ℕ, Tendsto (fun N : ℕ => multAvg w (G (p j) y) N) atTop (nhds 0) :=
    ae_all_iff.mpr fun j => hspan_vanish (t j) (c j) (g j) (hg j)
  filter_upwards [hbirk, hp_vanish] with y hy_birk hy_p
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := hy_birk (ε / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hy_p J) (ε / 2) (by linarith)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N ≠ 0 := by omega
  have hdiff : ‖multAvg w (G f_l y) N - multAvg w (G (p J) y) N‖ ≤ ε / 2 := by
    simp only [multAvg, hN0, ↓reduceIte, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [norm_mul]
    have hNc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
    rw [hNc]
    calc ((1 : ℝ) / (N : ℝ)) * ‖∑ n ∈ Finset.Icc 1 N, w n * (G f_l y (n : ℤ) - G (p J) y (n : ℤ))‖
        ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖w n * (G f_l y (n : ℤ) - G (p J) y (n : ℤ))‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, h J (zpowMap Tl (n : ℤ) y) := by
          gcongr with n hn
          rw [Finset.mem_Icc] at hn
          rw [norm_mul]
          exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hw n)) (hG_sub_le f_l (p J) y n hn.1)
      _ ≤ ε / 2 := hJ J le_rfl N hN1
  have hmain : ‖multAvg w (G (p J) y) N‖ < ε / 2 := by
    simpa [dist_zero_right] using hN₀ N (le_trans (le_max_left _ _) hN)
  rw [dist_zero_right]
  calc ‖multAvg w (G f_l y) N‖
      = ‖multAvg w (G (p J) y) N + (multAvg w (G f_l y) N - multAvg w (G (p J) y) N)‖ := by ring_nf
    _ ≤ ‖multAvg w (G (p J) y) N‖ + ‖multAvg w (G f_l y) N - multAvg w (G (p J) y) N‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hmain hdiff
    _ = ε := by ring

/-- Generic `L^2`-density transfer for simultaneous `U^q([1, N])`-vanishing (`q ≥ 1`). -/
lemma ae_tendsto_gowers_of_dense_span
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    {π : Y → X} (hπ : MeasurePreserving π μY μ)
    {Tl : Y ≃ᵐ Y} (hTl : MeasurePreserving Tl μY μY)
    {𝒟 : Set (X → ℂ)} (h𝒟 : HasDenseMeanZeroSpan μ 𝒟)
    (G : (X → ℂ) → Y → ℤ → ℂ)
    (hG_add : ∀ h₁ h₂ y n, G (fun x => h₁ x + h₂ x) y n = G h₁ y n + G h₂ y n)
    (hG_smul : ∀ (c : ℂ) h y n, G (fun x => c * h x) y n = c * G h y n)
    (hG_zero : ∀ y n, G (fun _ => 0) y n = 0)
    (hG_sub_le : ∀ h₁ h₂ y (n : ℕ), 1 ≤ n →
      ‖G h₁ y (n : ℤ) - G h₂ y (n : ℤ)‖ ≤
        ‖h₁ (π (zpowMap Tl (n : ℤ) y)) - h₂ (π (zpowMap Tl (n : ℤ) y))‖)
    (h𝒟_vanish : ∀ g ∈ 𝒟, ∀ᵐ y ∂μY,
      ∀ q : ℕ, 1 ≤ q → Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G g y))) atTop (nhds 0))
    {f_l : X → ℂ} (hfl_meas : Measurable f_l) (hfl_bdd : ∀ x, ‖f_l x‖ ≤ 1)
    (hGfl_bdd : ∀ y n, ‖G f_l y n‖ ≤ 1)
    (hfl_zero : ∫ x, f_l x ∂μ = 0) :
    ∀ᵐ y ∂μY,
      ∀ q : ℕ, 1 ≤ q → Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G f_l y))) atTop (nhds 0) := by
  have hspan_vanish : ∀ (t : ℕ) (c : Fin t → ℂ) (g : Fin t → X → ℂ), (∀ i, g i ∈ 𝒟) →
      ∀ᵐ y ∂μY, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G (fun x => ∑ i : Fin t, c i * g i x) y)))
          atTop (nhds 0) := by
    intro t c g hg
    have hall : ∀ᵐ y ∂μY, ∀ i : Fin t, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G (g i) y))) atTop (nhds 0) :=
      ae_all_iff.mpr fun i => h𝒟_vanish (g i) (hg i)
    filter_upwards [hall] with y hy q hq
    have hle : ∀ N : ℕ, 1 ≤ N →
        gowersNorm q N (truncSeq N (G (fun x => ∑ i : Fin t, c i * g i x) y)) ≤
          ∑ i : Fin t, ‖c i‖ * gowersNorm q N (truncSeq N (G (g i) y)) := by
      intro N hN
      have hG_sum : ∀ (S : Finset (Fin t)) (n : ℤ),
          G (fun x => ∑ i ∈ S, c i * g i x) y n = ∑ i ∈ S, c i * G (g i) y n := by
        intro S n
        classical
        induction S using Finset.induction with
        | empty => simp [hG_zero]
        | @insert a S ha ih =>
          have heq : (fun x => ∑ i ∈ insert a S, c i * g i x) =
              fun x => (c a * g a x) + ∑ i ∈ S, c i * g i x := by
            ext x; exact Finset.sum_insert ha
          rw [heq, hG_add, hG_smul, ih, Finset.sum_insert ha]
      have htrunc : truncSeq N (G (fun x => ∑ i : Fin t, c i * g i x) y) =
          fun n => ∑ i : Fin t, (fun m => c i * truncSeq N (G (g i) y) m) n := by
        ext n
        unfold truncSeq
        split_ifs with hn
        · simp only [hn, and_self, ↓reduceIte]
          exact hG_sum Finset.univ n
        · simp [hn]
      rw [htrunc]
      refine le_trans (gowersNorm_finset_sum_le' hq hN Finset.univ _
        (fun i _ n hn => by simp [truncSeq, hn])) ?_
      refine Finset.sum_le_sum fun i _ => le_of_eq ?_
      exact gowersNorm_const_mul hq hN (IsSupportedOnIcc.truncSeq N _) (c i)
    refine squeeze_zero_norm' ?_
      (tendsto_finset_sum_zero Finset.univ _ fun i _ => by simpa using (hy i q hq).const_mul ‖c i‖)
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _))]
    exact hle N hN
  have hex : ∀ j : ℕ, ∃ (t : ℕ) (c : Fin t → ℂ) (g : Fin t → X → ℂ),
      (∀ i, g i ∈ 𝒟) ∧
      ∫ x, ‖f_l x - ∑ i : Fin t, c i * g i x‖ ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 :=
    fun j => h𝒟.2 f_l hfl_meas ⟨1, hfl_bdd⟩ hfl_zero ((1 / 2 : ℝ) ^ (j + 1)) (by positivity)
  choose t c g hg hL2 using hex
  let p : ℕ → X → ℂ := fun j x => ∑ i : Fin (t j), c j i * g j i x
  have hp_meas : ∀ j, Measurable (p j) := fun j =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul (h𝒟.1 (g j i) (hg j i)).1
  have hp_bdd : ∀ j, ∃ C : ℝ, ∀ x, ‖p j x‖ ≤ C := by
    intro j
    choose Cg hCg using fun i => (h𝒟.1 (g j i) (hg j i)).2.1
    refine ⟨∑ i : Fin (t j), ‖c j i‖ * max (Cg i) 0, fun x => ?_⟩
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (hCg i x) (le_max_left _ _)) (norm_nonneg _)
  let h : ℕ → Y → ℝ := fun j y => ‖f_l (π y) - p j (π y)‖
  have hh_nn : ∀ j y, 0 ≤ h j y := fun _ _ => norm_nonneg _
  have hh_int : ∀ j, Integrable (h j) μY := by
    intro j
    rcases hp_bdd j with ⟨C₂, hC₂⟩
    refine Integrable.of_bound
      (((hfl_meas.sub (hp_meas j)).comp hπ.measurable).norm.aestronglyMeasurable)
      (1 + max C₂ 0) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖f_l (π y) - p j (π y)‖ ≤ ‖f_l (π y)‖ + ‖p j (π y)‖ := norm_sub_le _ _
      _ ≤ 1 + max C₂ 0 := add_le_add (hfl_bdd _) (le_trans (hC₂ _) (le_max_left _ _))
  have hh_int_le : ∀ j, ∫ y, h j y ∂μY ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    intro j
    let H : X → ℝ := fun x => ‖f_l x - p j x‖
    have hpull : ∫ y, h j y ∂μY = ∫ x, H x ∂μ := by
      change ∫ y, H (π y) ∂μY = ∫ x, H x ∂μ
      rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable
        (by rw [hπ.map_eq]; exact (hfl_meas.sub (hp_meas j)).norm.aestronglyMeasurable)]
    rw [hpull]
    rcases hp_bdd j with ⟨C₂, hC₂⟩
    exact integral_norm_le_sqrt_integral_norm_sq (hfl_meas.sub (hp_meas j))
      ⟨1 + max C₂ 0, fun x =>
        le_trans (norm_sub_le _ _) (add_le_add (hfl_bdd x) (le_trans (hC₂ x) (le_max_left _ _)))⟩
      (by positivity) (hL2 j)
  have hh_sum : Summable (fun j : ℕ => ∫ y, h j y ∂μY) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (hh_nn j)) hh_int_le ?_
    have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (1 / 2 : ℝ)
    simpa [pow_succ'] using this
  have hbirk := ae_eventually_birkhoff_le hTl hh_nn hh_int hh_sum
  have hp_vanish : ∀ᵐ y ∂μY, ∀ j : ℕ, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G (p j) y))) atTop (nhds 0) :=
    ae_all_iff.mpr fun j => hspan_vanish (t j) (c j) (g j) (hg j)
  filter_upwards [hbirk, hp_vanish] with y hy_birk hy_p q hq
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ₁ : ℝ := (ε ^ (2 ^ q) / 2) / (2 : ℝ) ^ q
  let δ₂ : ℝ := (ε ^ (2 ^ q) / 2) / (2 : ℝ) ^ (2 ^ q - 1)
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  obtain ⟨J, hJ⟩ := hy_birk δ₁ hδ₁
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hy_p J q hq) δ₂ hδ₂
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  let a := truncSeq N (G f_l y)
  let b := truncSeq N (G (p J) y)
  have ha_bdd : ∀ n : ℤ, ‖a n‖ ≤ 1 := fun n => by
    unfold a truncSeq; split_ifs; exact hGfl_bdd y n; simp
  have ha_le2 : gowersNorm q N a ≤ 2 := by
    have hbd := lemma7b_bound hN1 hq (IsSupportedOnIcc.truncSeq N _) zero_le_one ha_bdd
    rw [mul_one] at hbd
    have hpow_le : (q : ℝ) / (2 ^ q : ℝ) ≤ 1 := by
      have hq2 : (q : ℝ) ≤ (2 : ℝ) ^ q := by
        exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
      exact (div_le_one (by positivity)).mpr hq2
    calc gowersNorm q N a ≤ (2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ)) := hbd
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow_le
      _ = 2 := Real.rpow_one 2
  have hl1 : ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖ ≤ δ₁ := by
    have hsum_eq : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖ =
        ∑ n ∈ Finset.Icc (1 : ℕ) N, ‖G f_l y (n : ℤ) - G (p J) y (n : ℤ)‖ := by
      symm
      refine Finset.sum_nbij' (fun n : ℕ => (n : ℤ)) (fun n : ℤ => n.toNat) ?_ ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n _; simp
      · intro n hn; simp only [Finset.mem_Icc] at hn; omega
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have hcond : (1 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (N : ℤ) := by omega
        simp [a, b, truncSeq, hcond]
    rw [hsum_eq]
    calc ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N, ‖G f_l y (n : ℤ) - G (p J) y (n : ℤ)‖
        ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N, h J (zpowMap Tl (n : ℤ) y) := by
          gcongr with n hn
          rw [Finset.mem_Icc] at hn
          exact hG_sub_le f_l (p J) y n hn.1
      _ ≤ δ₁ := hJ J le_rfl N hN1
  have hb_lt : gowersNorm q N b < δ₂ := by
    have := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _))] at this
    exact this
  have hasym := lemma7b_asym_l1 hN1 hq (IsSupportedOnIcc.truncSeq N (G f_l y))
    (IsSupportedOnIcc.truncSeq N (G (p J) y)) zero_le_one ha_bdd
  rw [one_pow, mul_one] at hasym
  have hpow_lt : (gowersNorm q N a) ^ (2 ^ q) < ε ^ (2 ^ q) := by
    have h1 : gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1) < ε ^ (2 ^ q) / 2 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ q - 1) := by positivity
      calc gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1)
          ≤ gowersNorm q N b * (2 : ℝ) ^ (2 ^ q - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _)) ha_le2 _)
              (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _))
        _ < δ₂ * (2 : ℝ) ^ (2 ^ q - 1) := mul_lt_mul_of_pos_right hb_lt hpos
        _ = ε ^ (2 ^ q) / 2 := div_mul_cancel₀ _ hpos.ne'
    have h2 : (2 : ℝ) ^ q * (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) ≤
        ε ^ (2 ^ q) / 2 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
      calc (2 : ℝ) ^ q * (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖)
          ≤ (2 : ℝ) ^ q * δ₁ := mul_le_mul_of_nonneg_left hl1 hpos.le
        _ = ε ^ (2 ^ q) / 2 := mul_div_cancel₀ _ hpos.ne'
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _))]
  exact lt_of_pow_lt_pow_left₀ (2 ^ q) hε.le hpow_lt

/-! ### 8. Helper lemmas for rescaling `f ∈ 𝒟`, slot-`l` linearity, and Theorem 1 box bounds -/

private lemma quantMixing_scale {r k s : ℕ}
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {f : X → ℂ} {C_f β M : ℝ} (_hCf : 0 ≤ C_f) (hM : 1 ≤ M)
    (hmix : ∀ (F : Finset (Fin r → ℤ)), F.card = 2 ^ (s + (k + 1)) →
      ∀ (sgn : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ u ∈ F, parityConj (sgn u) (f (actX.act (Multiplicative.ofAdd u) x)) ∂μ‖ ≤
          C_f * (Real.log (2 + (minSep F : ℝ))) ^ (-β)) :
    ∀ (F : Finset (Fin r → ℤ)), F.card = 2 ^ (s + (k + 1)) →
      ∀ (sgn : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ u ∈ F, parityConj (sgn u)
            ((((1 / M : ℝ) : ℂ) * f (actX.act (Multiplicative.ofAdd u) x))) ∂μ‖ ≤
          C_f * (Real.log (2 + (minSep F : ℝ))) ^ (-β) := by
  intro F hF sgn
  have hpc_real : ∀ (m : ℕ) (t : ℝ), parityConj m (t : ℂ) = (t : ℂ) := by
    intro m t; unfold parityConj; split_ifs <;> simp
  have hprod : ∀ x : X,
      (∏ u ∈ F, parityConj (sgn u) (((1 / M : ℝ) : ℂ) * f (actX.act (Multiplicative.ofAdd u) x))) =
      (((1 / M : ℝ) : ℂ) ^ F.card) *
        ∏ u ∈ F, parityConj (sgn u) (f (actX.act (Multiplicative.ofAdd u) x)) := by
    intro x
    have h1 : ∀ u ∈ F,
        parityConj (sgn u) (((1 / M : ℝ) : ℂ) * f (actX.act (Multiplicative.ofAdd u) x)) =
          ((1 / M : ℝ) : ℂ) * parityConj (sgn u) (f (actX.act (Multiplicative.ofAdd u) x)) := by
      intro u _; rw [parityConj_mul, hpc_real]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hprod]
  rw [integral_const_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / M)]
  have h1le : (1 / M) ^ F.card ≤ 1 := pow_le_one₀ (by positivity) (div_le_one_of_le₀ hM (by positivity))
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) h1le) (hmix F hF sgn)

private lemma slot_update_prodSeq_eq {X Y : Type*} [MeasurableSpace Y] {k : ℕ}
    (T : Fin (k + 1) → Y ≃ᵐ Y) (π : Y → X) (l : Fin (k + 1))
    (f : Fin (k + 1) → Y → ℂ) (h : X → ℂ) (y : Y) (n : ℤ) :
    prodSeq T (Function.update f l (fun z => h (π z))) y n =
      if 1 ≤ n then
        (∏ m ∈ Finset.univ.erase l, f m (zpowMap (T m) n y)) * h (π (zpowMap (T l) n y))
      else 0 := by
  unfold prodSeq
  split_ifs
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  · rfl

private lemma slot_update_twistedProdSeq_eq {X Y : Type*} [MeasurableSpace Y] {k d : ℕ}
    (T : Fin (k + 1) → Y ≃ᵐ Y) (i j l : Fin (k + 1))
    (A : Y → Matrix.unitaryGroup (Fin d) ℂ) (a b : Fin d)
    (π : Y → X) (f : Fin (k + 1) → Y → ℂ) (h : X → ℂ) (y : Y) (n : ℤ) :
    twistedProdSeq T i j A a b (Function.update f l (fun z => h (π z))) y n =
      if 1 ≤ n then
        (((cocycleIterate ((T j).symm.trans (T i)) A n.toNat (zpowMap (T j) n y)).1 a b) *
          ∏ m ∈ Finset.univ.erase l, f m (zpowMap (T m) n y)) * h (π (zpowMap (T l) n y))
      else 0 := by
  unfold twistedProdSeq
  split_ifs
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self]
    have hrest : ∏ m ∈ Finset.univ.erase l,
        Function.update f l (fun z => h (π z)) m (zpowMap (T m) n y) =
        ∏ m ∈ Finset.univ.erase l, f m (zpowMap (T m) n y) :=
      Finset.prod_congr rfl fun m hm => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [hrest]
    ring
  · rfl

private lemma box_sum_s0_le {r k : ℕ} (hr : 1 ≤ r)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {v : Fin (k + 1) → Fin r → ℤ} {l : Fin (k + 1)}
    (hv0 : v l ≠ 0) (hvd : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    {π : Y → X} (hπ : MeasurePreserving π μY μ)
    (sys : CommutingMPS Y μY (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = actX.act (Multiplicative.ofAdd (v m)) (π y))
    {g : X → ℂ} (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1)
    {C_g β : ℝ} (hCg : 0 ≤ C_g) (hβ : 0 < β)
    (hmix : ∀ (F : Finset (Fin r → ℤ)), F.card = 2 ^ (0 + (k + 1)) →
      ∀ (sgn : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ u ∈ F, parityConj (sgn u) (g (actX.act (Multiplicative.ofAdd u) x)) ∂μ‖ ≤
          C_g * (Real.log (2 + (minSep F : ℝ))) ^ (-β))
    {N : ℕ} (hN : 2 ≤ N) :
    ((1 : ℝ) / (N : ℝ) ^ (k + 1)) *
      ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ‖∫ y, iterMapMulDiff (slotDirections sys.T l) (fun j => (u j).1) (fun y => g (π y)) y ∂μY‖ ≤
      ((2 : ℝ) ^ (k + 1) * C_g * (2 : ℝ) ^ β) * (Real.log (N : ℝ)) ^ (-β) +
        (6 : ℝ) ^ (k + 2) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  let w : Fin (k + 1) → Fin r → ℤ := Fin.cons (v l) (fun m : Fin k => v l - v (l.succAbove m))
  have hw_ne : ∀ j : Fin (k + 1), w j ≠ 0 := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simpa [w] using hv0
    · intro m
      simp only [w, Fin.cons_succ]
      exact sub_ne_zero.mpr (hvd (l.succAbove m) (Fin.succAbove_ne l m))
  have hrew :
      ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ‖∫ y, iterMapMulDiff (slotDirections sys.T l) (fun j => (u j).1) (fun y => g (π y)) y ∂μY‖ =
      ∑ n ∈ Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
        ‖∫ x, ∏ ε : Fin (k + 1) → Bool,
          parityConj (cubeWeight ε)
            (g (actX.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x)) ∂μ‖ := by
    refine Finset.sum_nbij (fun u => fun j => (u j).1) ?_ ?_ ?_ ?_
    · intro u _; exact Fintype.mem_piFinset.mpr fun j => (u j).2
    · intro u₁ _ u₂ _ heq
      funext j; apply Subtype.ext; exact congrFun heq j
    · intro n hn
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hn
      exact ⟨fun j => ⟨n j, hn j⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro u _
      congr 1
      exact integral_iterMapMulDiff_lift actX hπ (lift_slotDirections actX hlift l) hg_meas _
  rw [hrew]
  exact box_avg_le_of_quantMixing (by omega) hr actX w hw_ne hg_bdd hCg hβ
    (fun F hF sgn => hmix F (by simpa using hF) sgn) hN

private lemma box_sum_s_le {r k s : ℕ} (hr : 1 ≤ r)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    {v : Fin (k + 1) → Fin r → ℤ} {l : Fin (k + 1)}
    (hv0 : v l ≠ 0) (hvd : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    {π : Y → X} (hπ : MeasurePreserving π μY μ)
    (sys : CommutingMPS Y μY (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = actX.act (Multiplicative.ofAdd (v m)) (π y))
    {g : X → ℂ} (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1)
    {C_g β : ℝ} (hCg : 0 ≤ C_g) (hβ : 0 < β)
    (hmix : ∀ (F : Finset (Fin r → ℤ)), F.card = 2 ^ (s + (k + 1)) →
      ∀ (sgn : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ u ∈ F, parityConj (sgn u) (g (actX.act (Multiplicative.ofAdd u) x)) ∂μ‖ ≤
          C_g * (Real.log (2 + (minSep F : ℝ))) ^ (-β))
    {N : ℕ} (hN : 2 ≤ N) :
    ((1 : ℝ) / (N : ℝ) ^ (s + (k + 1))) *
      ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ y, iterMapMulDiff
            (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
              (fun m : Fin k => slotDirections sys.T l m.succ))
            (Fin.append (fun j => (h j).1) (fun m => (u m).1))
            (fun y => g (π y)) y ∂μY‖ ≤
      ((2 : ℝ) ^ ((s + 1) + k) * C_g * (2 : ℝ) ^ β) * (Real.log (N : ℝ)) ^ (-β) +
        (6 : ℝ) ^ (((s + 1) + k) + 1) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  let S : Fin ((s + 1) + k) → Y ≃ᵐ Y :=
    Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
      (fun m : Fin k => slotDirections sys.T l m.succ)
  let w : Fin ((s + 1) + k) → Fin r → ℤ :=
    Fin.append (fun _ : Fin (s + 1) => v l) (fun m : Fin k => v l - v (l.succAbove m))
  have hw_ne : ∀ j : Fin ((s + 1) + k), w j ≠ 0 := by
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i; simpa [w, Fin.append_left] using hv0
    · intro m
      simp only [w, Fin.append_right]
      exact sub_ne_zero.mpr (hvd (l.succAbove m) (Fin.succAbove_ne l m))
  have hS_lift : ∀ j y, π (S j y) = actX.act (Multiplicative.ofAdd (w j)) (π y) := by
    intro j y
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp only [S, w, Fin.append_left]
      exact lift_slotDirections actX hlift l 0 y
    · intro m
      simp only [S, w, Fin.append_right]
      exact lift_slotDirections actX hlift l m.succ y
  have hexp_eq : s + (k + 1) = (s + 1) + k := by omega
  rw [hexp_eq]
  have hrew :
      (∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ y, iterMapMulDiff S (Fin.append (fun j => (h j).1) (fun m => (u m).1))
            (fun y => g (π y)) y ∂μY‖) =
      ∑ n ∈ Fintype.piFinset (fun _ : Fin ((s + 1) + k) => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
        ‖∫ x, ∏ ε : Fin ((s + 1) + k) → Bool,
          parityConj (cubeWeight ε)
            (g (actX.act (Multiplicative.ofAdd (cubeVertexVec w n ε)) x)) ∂μ‖ := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_nbij
      (fun p => Fin.append (fun j => (p.1 j).1) (fun m => (p.2 m).1)) ?_ ?_ ?_ ?_
    · intro p _
      refine Fintype.mem_piFinset.mpr fun j => ?_
      refine Fin.addCases ?_ ?_ j
      · intro i; simp only [Fin.append_left]; exact (p.1 i).2
      · intro m; simp only [Fin.append_right]; exact (p.2 m).2
    · intro p₁ _ p₂ _ heq
      refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun m => Subtype.ext ?_)
      · have := congrFun heq (Fin.castAdd k i)
        simpa only [Fin.append_left] using this
      · have := congrFun heq (Fin.natAdd (s + 1) m)
        simpa only [Fin.append_right] using this
    · intro n hn
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hn
      refine ⟨(fun i => ⟨n (Fin.castAdd k i), hn _⟩, fun m => ⟨n (Fin.natAdd (s + 1) m), hn _⟩),
        Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext j
      refine Fin.addCases ?_ ?_ j
      · intro i; simp [Fin.append_left]
      · intro m; simp [Fin.append_right]
    · intro p _
      congr 1
      exact integral_iterMapMulDiff_lift actX hπ hS_lift hg_meas _
  rw [hrew]
  exact box_avg_le_of_quantMixing (by omega) hr actX w hw_ne hg_bdd hCg hβ
    (fun F hF sgn => hmix F (by rw [hexp_eq]; exact hF) sgn) hN

/-! ### 9. Main theorems: Theorem 6(a) (untwisted and one-ratio unitary cocycle twisted) -/

/-- **Theorem 6(a) (`s = 0`, untwisted)**:
under quantitative `2^{k+1}`-mixing on an `L^2`-dense mean-zero family `𝒟`, for every bounded
measurable mean-zero `f_l` on `X`, arbitrary bounded measurable `f_m` on `Y` (`m ≠ l`), and
every fixed bounded weight `w : ℕ → ℂ`, `multAvg w (prodSeq sys.T f y) N → 0` for `μY`-a.e. `y`. -/
theorem theorem6a_mixing_s0_untwisted
    {r k : ℕ} (hr : 1 ≤ r)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1))
    (hv0 : v l ≠ 0) (hvd : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (π : Y → X) (hπ : MeasurePreserving π μY μ)
    (sys : CommutingMPS Y μY (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = actX.act (Multiplicative.ofAdd (v m)) (π y))
    (𝒟 : Set (X → ℂ)) (h𝒟 : HasDenseMeanZeroSpan μ 𝒟)
    (hmix : HasQuantMixing actX k 0 𝒟)
    (f : Fin (k + 1) → Y → ℂ) (f_l : X → ℂ)
    (hf_meas : ∀ m : Fin (k + 1), m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m : Fin (k + 1), m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hfl_meas : Measurable f_l) (hfl_bdd : ∃ C : ℝ, ∀ x, ‖f_l x‖ ≤ C)
    (hfl_zero : ∫ x, f_l x ∂μ = 0) (hfl_eq : ∀ y, f l y = f_l (π y))
    (w : ℕ → ℂ) (hw_bdd : ∃ C : ℝ, ∀ n, ‖w n‖ ≤ C) :
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f y) N) atTop (nhds 0) := by
  classical
  -- Rescale `f m` (`m ≠ l`) and `w` to be 1-bounded
  have hM_ex : ∀ m : Fin (k + 1), ∃ M : ℝ, 1 ≤ M ∧ ∀ y, ‖f m y‖ ≤ M := by
    intro m
    by_cases hm : m = l
    · subst hm
      rcases hfl_bdd with ⟨C, hC⟩
      exact ⟨max C 1, le_max_right _ _, fun y => by rw [hfl_eq y]; exact le_trans (hC _) (le_max_left _ _)⟩
    · rcases hf_bdd m hm with ⟨C, hC⟩
      exact ⟨max C 1, le_max_right _ _, fun y => le_trans (hC y) (le_max_left _ _)⟩
  choose M hM1 hMbdd using hM_ex
  rcases hw_bdd with ⟨Cw, hCw⟩
  let Mw : ℝ := max Cw 1
  have hMw1 : 1 ≤ Mw := le_max_right _ _
  let w' : ℕ → ℂ := fun n => ((1 / Mw : ℝ) : ℂ) * w n
  have hw' : ∀ n, ‖w' n‖ ≤ 1 := fun n => by
    simp only [w', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Mw)]
    rw [one_div_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (le_trans (hCw n) (le_max_left _ _))
  let f' : Fin (k + 1) → Y → ℂ := fun m y => ((1 / M m : ℝ) : ℂ) * f m y
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => by
    by_cases hm : m = l
    · subst hm
      have : f' m = fun y => ((1 / M m : ℝ) : ℂ) * f_l (π y) := by ext y; simp [f', hfl_eq]
      rw [this]; exact measurable_const.mul (hfl_meas.comp hπ.measurable)
    · exact measurable_const.mul (hf_meas m hm)
  have hf'_bdd : ∀ m y, ‖f' m y‖ ≤ 1 := fun m y => by
    have hMm : 0 < M m := by linarith [hM1 m]
    simp only [f', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / M m)]
    rw [one_div_mul_eq_div]
    exact (div_le_one hMm).mpr (hMbdd m y)
  -- Define slot-`l` linear operator `G` using 1-bounded `f'` in slots `m ≠ l`
  let G : (X → ℂ) → Y → ℤ → ℂ := fun h y =>
    prodSeq sys.T (Function.update f' l (fun z => h (π z))) y
  -- Step 1: Every `g ∈ 𝒟` vanishes a.e. via Theorem 1(a) + Collision + Remark 8
  have h𝒟_vanish : ∀ g ∈ 𝒟, ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w' (G g y) N) atTop (nhds 0) := by
    intro g hg
    obtain ⟨hg_meas, ⟨Cg, hCg⟩, _⟩ := h𝒟.1 g hg
    obtain ⟨C_g, β, hCg_nn, hβ, hmix_g⟩ := hmix g hg
    let Mg : ℝ := max Cg 1
    have hMg1 : 1 ≤ Mg := le_max_right _ _
    let g' : X → ℂ := fun x => ((1 / Mg : ℝ) : ℂ) * g x
    have hg'_meas : Measurable g' := measurable_const.mul hg_meas
    have hg'_bdd : ∀ x, ‖g' x‖ ≤ 1 := fun x => by
      simp only [g', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Mg)]
      rw [one_div_mul_eq_div]
      exact (div_le_one (by positivity)).mpr (le_trans (hCg x) (le_max_left _ _))
    have hmix_g' := quantMixing_scale actX hCg_nn hMg1 hmix_g
    have hvan_g' : ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w' (G g' y) N) atTop (nhds 0) := by
      refine remark8_lacunary_avg hw'
        (fun n => measurable_prodSeq_at sys.T (fun m => by
          by_cases hm : m = l
          · subst hm; simp only [Function.update_self]; exact hg'_meas.comp hπ.measurable
          · simp only [Function.update_of_ne hm]; exact hf'_meas m) n)
        (fun y n => norm_prodSeq_le sys.T (fun m z => by
          by_cases hm : m = l
          · subst hm; simp only [Function.update_self]; exact hg'_bdd _
          · simp only [Function.update_of_ne hm]; exact hf'_bdd m z) y n)
        (fun η hη0 hη1 => ?_)
      refine summable_lacunary_of_pow_le (k := k)
        (I := fun N => ∫ y, ‖multAvg w' (G g' y) N‖ ^ 2 ∂μY)
        (fun _ => integral_nonneg fun _ => sq_nonneg _)
        (K := Bconst (k + 1)) (C₁ := (2 : ℝ) ^ (k + 1) * C_g * (2 : ℝ) ^ β)
        (C₂ := (6 : ℝ) ^ (k + 2)) (β := β)
        (by unfold Bconst; positivity) (by positivity) (by positivity) hβ
        (fun N hN => ?_) η hη0 hη1
      have h1a := theorem1a_l2 sys l (Function.update f' l (fun z => g' (π z)))
        (fun m => by
          by_cases hm : m = l
          · subst hm; simp only [Function.update_self]; exact hg'_meas.comp hπ.measurable
          · simp only [Function.update_of_ne hm]; exact hf'_meas m)
        (fun m z => by
          by_cases hm : m = l
          · subst hm; simp only [Function.update_self]; exact hg'_bdd _
          · simp only [Function.update_of_ne hm]; exact hf'_bdd m z)
        (by omega : 1 ≤ N) w' hw'
      simp only [Function.update_self] at h1a
      have hbox := box_sum_s0_le hr actX hv0 hvd hπ sys hlift hg'_meas hg'_bdd hCg_nn
        (lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hβ) hmix_g' hN
      calc (∫ y, ‖multAvg w' (G g' y) N‖ ^ 2 ∂μY) ^ (2 ^ k)
          ≤ (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
              ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ‖∫ y, iterMapMulDiff (slotDirections sys.T l) (fun j => (u j).1)
                  (fun y => g' (π y)) y ∂μY‖ := h1a
        _ = Bconst (k + 1) * (((1 : ℝ) / (N : ℝ) ^ (k + 1)) *
              ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ‖∫ y, iterMapMulDiff (slotDirections sys.T l) (fun j => (u j).1)
                  (fun y => g' (π y)) y ∂μY‖) := by ring
        _ ≤ Bconst (k + 1) * (((2 : ℝ) ^ (k + 1) * C_g * (2 : ℝ) ^ β) * (Real.log (N : ℝ)) ^ (-β) +
              (6 : ℝ) ^ (k + 2) * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hbox (by unfold Bconst; positivity)
    filter_upwards [hvan_g'] with y hy
    have hscale : ∀ N : ℕ, multAvg w' (G g y) N = ((Mg : ℝ) : ℂ) * multAvg w' (G g' y) N := by
      intro N
      have hMgne : ((Mg : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Mg ≠ 0)
      unfold multAvg
      split_ifs
      · simp
      · conv_rhs => rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [G]
        rw [slot_update_prodSeq_eq (h := g), slot_update_prodSeq_eq (h := g')]
        split_ifs
        · dsimp only [g']; push_cast; field_simp
        · ring
    simp_rw [hscale]
    simpa using hy.const_mul ((Mg : ℝ) : ℂ)
  -- Step 2: Transfer from `𝒟` to `f_l` via `L^2`-density + Birkhoff maximal theorem
  have hvan_fl : ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w' (G f_l y) N) atTop (nhds 0) := by
    refine ae_tendsto_multAvg_of_dense_span hπ (sys.mp l) h𝒟 G
      (fun h₁ h₂ y n => by
        dsimp only [G]
        rw [slot_update_prodSeq_eq (h := fun x => h₁ x + h₂ x),
          slot_update_prodSeq_eq (h := h₁), slot_update_prodSeq_eq (h := h₂)]
        split_ifs <;> ring)
      (fun c h y n => by
        dsimp only [G]
        rw [slot_update_prodSeq_eq (h := fun x => c * h x), slot_update_prodSeq_eq (h := h)]
        split_ifs <;> ring)
      (fun y n => by
        dsimp only [G]
        rw [slot_update_prodSeq_eq (π := π) (h := fun _ => 0)]
        split_ifs <;> ring)
      (fun h₁ h₂ y n hn => by
        dsimp only [G]
        rw [slot_update_prodSeq_eq (h := h₁), slot_update_prodSeq_eq (h := h₂)]
        simp only [show (1 : ℤ) ≤ (n : ℤ) by omega, ↓reduceIte]
        rw [← mul_sub, norm_mul, norm_prod]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        calc ∏ m ∈ Finset.univ.erase l, ‖f' m (zpowMap (sys.T m) (n : ℤ) y)‖
            ≤ ∏ _m ∈ Finset.univ.erase l, (1 : ℝ) := by gcongr with m _; exact hf'_bdd m _
          _ = 1 := by simp)
      hw' h𝒟_vanish hfl_meas hfl_bdd hfl_zero
  -- Step 3: Undo rescaling of `f m` (`m ≠ l`) and `w`
  filter_upwards [hvan_fl] with y hy
  let Ctot : ℂ := ((Mw : ℝ) : ℂ) * ∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)
  have hundo : ∀ N : ℕ, multAvg w (prodSeq sys.T f y) N = Ctot * multAvg w' (G f_l y) N := by
    intro N
    unfold multAvg
    split_ifs
    · simp
    · conv_rhs => rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
      have hMw_eq : ((Mw : ℝ) : ℂ) * w' n = w n := by
        dsimp only [w']
        have hne : ((Mw : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Mw ≠ 0)
        push_cast; field_simp
      have hprod_eq : (∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)) *
          (∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y)) =
          ∏ m ∈ Finset.univ.erase l, f m (zpowMap (sys.T m) (n : ℤ) y) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ => ?_
        dsimp only [f']
        have hne : ((M m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hM1 m] : M m ≠ 0)
        push_cast; field_simp
      have hGl : G f_l y (n : ℤ) =
          (∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y)) *
            f_l (π (zpowMap (sys.T l) (n : ℤ) y)) := by
        simp [G, slot_update_prodSeq_eq, hn1]
      have hfl_prod : prodSeq sys.T f y (n : ℤ) =
          (∏ m ∈ Finset.univ.erase l, f m (zpowMap (sys.T m) (n : ℤ) y)) *
            f_l (π (zpowMap (sys.T l) (n : ℤ) y)) := by
        simp only [prodSeq, hn1, ↓reduceIte]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm, hfl_eq]
      rw [hGl, hfl_prod]
      dsimp only [Ctot]
      calc w n * ((∏ m ∈ Finset.univ.erase l, f m (zpowMap (sys.T m) (n : ℤ) y)) *
              f_l (π (zpowMap (sys.T l) (n : ℤ) y)))
          = (((Mw : ℝ) : ℂ) * w' n) *
              (((∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)) *
                (∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y))) *
                f_l (π (zpowMap (sys.T l) (n : ℤ) y))) := by rw [hMw_eq, hprod_eq]
        _ = ((Mw : ℝ) : ℂ) * (∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)) *
              (w' n * ((∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y)) *
                f_l (π (zpowMap (sys.T l) (n : ℤ) y)))) := by ring
  simp_rw [hundo]
  simpa using hy.const_mul Ctot

/-- **Theorem 6(a) (`s = 0`, one-ratio unitary cocycle twisted)**:
under quantitative `2^{k+1}`-mixing on an `L^2`-dense mean-zero family `𝒟`, for any one-ratio
unitary cocycle `A : Y → U(d)` along `T_i T_j^{-1}` (`i, j, l` distinct), every bounded
measurable mean-zero `f_l` on `X`, arbitrary bounded measurable `f_m` on `Y` (`m ≠ l`), and
every fixed bounded weight `w : ℕ → ℂ`,
`multAvg w (twistedProdSeq sys.T i j A a b f y) N → 0` for `μY`-a.e. `y`. -/
theorem theorem6a_mixing_s0_twisted
    {r k d : ℕ} (hr : 1 ≤ r)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    (v : Fin (k + 1) → Fin r → ℤ) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hv0 : v l ≠ 0) (hvd : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (π : Y → X) (hπ : MeasurePreserving π μY μ)
    (sys : CommutingMPS Y μY (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = actX.act (Multiplicative.ofAdd (v m)) (π y))
    (A : Y → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A) (a b : Fin d)
    (𝒟 : Set (X → ℂ)) (h𝒟 : HasDenseMeanZeroSpan μ 𝒟)
    (hmix : HasQuantMixing actX k 0 𝒟)
    (f : Fin (k + 1) → Y → ℂ) (f_l : X → ℂ)
    (hf_meas : ∀ m : Fin (k + 1), m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m : Fin (k + 1), m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hfl_meas : Measurable f_l) (hfl_bdd : ∃ C : ℝ, ∀ x, ‖f_l x‖ ≤ C)
    (hfl_zero : ∫ x, f_l x ∂μ = 0) (hfl_eq : ∀ y, f l y = f_l (π y))
    (w : ℕ → ℂ) (hw_bdd : ∃ C : ℝ, ∀ n, ‖w n‖ ≤ C) :
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (twistedProdSeq sys.T i j A a b f y) N)
      atTop (nhds 0) := by
  classical
  have hM_ex : ∀ m : Fin (k + 1), ∃ M : ℝ, 1 ≤ M ∧ ∀ y, ‖f m y‖ ≤ M := by
    intro m
    by_cases hm : m = l
    · subst hm
      rcases hfl_bdd with ⟨C, hC⟩
      exact ⟨max C 1, le_max_right _ _, fun y => by rw [hfl_eq y]; exact le_trans (hC _) (le_max_left _ _)⟩
    · rcases hf_bdd m hm with ⟨C, hC⟩
      exact ⟨max C 1, le_max_right _ _, fun y => le_trans (hC y) (le_max_left _ _)⟩
  choose M hM1 hMbdd using hM_ex
  rcases hw_bdd with ⟨Cw, hCw⟩
  let Mw : ℝ := max Cw 1
  have hMw1 : 1 ≤ Mw := le_max_right _ _
  let w' : ℕ → ℂ := fun n => ((1 / Mw : ℝ) : ℂ) * w n
  have hw' : ∀ n, ‖w' n‖ ≤ 1 := fun n => by
    simp only [w', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Mw)]
    rw [one_div_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (le_trans (hCw n) (le_max_left _ _))
  let f' : Fin (k + 1) → Y → ℂ := fun m y => ((1 / M m : ℝ) : ℂ) * f m y
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => by
    by_cases hm : m = l
    · subst hm
      have : f' m = fun y => ((1 / M m : ℝ) : ℂ) * f_l (π y) := by ext y; simp [f', hfl_eq]
      rw [this]; exact measurable_const.mul (hfl_meas.comp hπ.measurable)
    · exact measurable_const.mul (hf_meas m hm)
  have hf'_bdd : ∀ m y, ‖f' m y‖ ≤ 1 := fun m y => by
    have hMm : 0 < M m := by linarith [hM1 m]
    simp only [f', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / M m)]
    rw [one_div_mul_eq_div]
    exact (div_le_one hMm).mpr (hMbdd m y)
  let G : (X → ℂ) → Y → ℤ → ℂ := fun h y =>
    twistedProdSeq sys.T i j A a b (Function.update f' l (fun z => h (π z))) y
  have h𝒟_vanish : ∀ g ∈ 𝒟, ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w' (G g y) N) atTop (nhds 0) := by
    intro g hg
    obtain ⟨hg_meas, ⟨Cg, hCg⟩, _⟩ := h𝒟.1 g hg
    obtain ⟨C_g, β, hCg_nn, hβ, hmix_g⟩ := hmix g hg
    let Mg : ℝ := max Cg 1
    have hMg1 : 1 ≤ Mg := le_max_right _ _
    let g' : X → ℂ := fun x => ((1 / Mg : ℝ) : ℂ) * g x
    have hg'_meas : Measurable g' := measurable_const.mul hg_meas
    have hg'_bdd : ∀ x, ‖g' x‖ ≤ 1 := fun x => by
      simp only [g', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Mg)]
      rw [one_div_mul_eq_div]
      exact (div_le_one (by positivity)).mpr (le_trans (hCg x) (le_max_left _ _))
    have hmix_g' := quantMixing_scale actX hCg_nn hMg1 hmix_g
    have hvan_g' : ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w' (G g' y) N) atTop (nhds 0) := by
      refine remark8_lacunary_avg hw'
        (fun n => measurable_twistedProdSeq_at sys.T i j hA a b (fun m => by
          by_cases hm : m = l
          · subst hm; simp only [Function.update_self]; exact hg'_meas.comp hπ.measurable
          · simp only [Function.update_of_ne hm]; exact hf'_meas m) n)
        (fun y n => norm_twistedProdSeq_le sys.T i j A a b (fun m z => by
          by_cases hm : m = l
          · subst hm; simp only [Function.update_self]; exact hg'_bdd _
          · simp only [Function.update_of_ne hm]; exact hf'_bdd m z) y n)
        (fun η hη0 hη1 => ?_)
      refine summable_lacunary_of_pow_le (k := k)
        (I := fun N => ∫ y, ‖multAvg w' (G g' y) N‖ ^ 2 ∂μY)
        (fun _ => integral_nonneg fun _ => sq_nonneg _)
        (K := (d : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1))
        (C₁ := (2 : ℝ) ^ (k + 1) * C_g * (2 : ℝ) ^ β)
        (C₂ := (6 : ℝ) ^ (k + 2)) (β := β)
        (by unfold Bconst; positivity) (by positivity) (by positivity) hβ
        (fun N hN => ?_) η hη0 hη1
      have h1b := theorem1b_cocycle_l2 sys l i j hij hil hjl A hA a b
        (Function.update f' l (fun z => g' (π z)))
        (fun m => by
          by_cases hm : m = l
          · subst hm; simp only [Function.update_self]; exact hg'_meas.comp hπ.measurable
          · simp only [Function.update_of_ne hm]; exact hf'_meas m)
        (fun m z => by
          by_cases hm : m = l
          · subst hm; simp only [Function.update_self]; exact hg'_bdd _
          · simp only [Function.update_of_ne hm]; exact hf'_bdd m z)
        (by omega : 1 ≤ N) w' hw'
      simp only [Function.update_self] at h1b
      have hbox := box_sum_s0_le hr actX hv0 hvd hπ sys hlift hg'_meas hg'_bdd hCg_nn
        (lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hβ) hmix_g' hN
      calc (∫ y, ‖multAvg w' (G g' y) N‖ ^ 2 ∂μY) ^ (2 ^ k)
          ≤ ((d : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
              ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ‖∫ y, iterMapMulDiff (slotDirections sys.T l) (fun j => (u j).1)
                  (fun y => g' (π y)) y ∂μY‖ := h1b
        _ = ((d : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1)) * (((1 : ℝ) / (N : ℝ) ^ (k + 1)) *
              ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ‖∫ y, iterMapMulDiff (slotDirections sys.T l) (fun j => (u j).1)
                  (fun y => g' (π y)) y ∂μY‖) := by ring
        _ ≤ ((d : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1)) *
              (((2 : ℝ) ^ (k + 1) * C_g * (2 : ℝ) ^ β) * (Real.log (N : ℝ)) ^ (-β) +
                (6 : ℝ) ^ (k + 2) * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hbox (by unfold Bconst; positivity)
    filter_upwards [hvan_g'] with y hy
    have hscale : ∀ N : ℕ, multAvg w' (G g y) N = ((Mg : ℝ) : ℂ) * multAvg w' (G g' y) N := by
      intro N
      have hMgne : ((Mg : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Mg ≠ 0)
      unfold multAvg
      split_ifs
      · simp
      · conv_rhs => rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [G]
        rw [slot_update_twistedProdSeq_eq (h := g), slot_update_twistedProdSeq_eq (h := g')]
        split_ifs
        · dsimp only [g']; push_cast; field_simp
        · ring
    simp_rw [hscale]
    simpa using hy.const_mul ((Mg : ℝ) : ℂ)
  have hvan_fl : ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w' (G f_l y) N) atTop (nhds 0) := by
    refine ae_tendsto_multAvg_of_dense_span hπ (sys.mp l) h𝒟 G
      (fun h₁ h₂ y n => by
        dsimp only [G]
        rw [slot_update_twistedProdSeq_eq (h := fun x => h₁ x + h₂ x),
          slot_update_twistedProdSeq_eq (h := h₁), slot_update_twistedProdSeq_eq (h := h₂)]
        split_ifs <;> ring)
      (fun c h y n => by
        dsimp only [G]
        rw [slot_update_twistedProdSeq_eq (h := fun x => c * h x),
          slot_update_twistedProdSeq_eq (h := h)]
        split_ifs <;> ring)
      (fun y n => by
        dsimp only [G]
        rw [slot_update_twistedProdSeq_eq (π := π) (h := fun _ => 0)]
        split_ifs <;> ring)
      (fun h₁ h₂ y n hn => by
        dsimp only [G]
        rw [slot_update_twistedProdSeq_eq (h := h₁), slot_update_twistedProdSeq_eq (h := h₂)]
        simp only [show (1 : ℤ) ≤ (n : ℤ) by omega, ↓reduceIte]
        rw [← mul_sub, norm_mul, norm_mul, norm_prod]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        refine le_trans (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (norm_unitary_entry_le_one' _ a b)) ?_
        calc ∏ m ∈ Finset.univ.erase l, ‖f' m (zpowMap (sys.T m) (n : ℤ) y)‖
            ≤ ∏ _m ∈ Finset.univ.erase l, (1 : ℝ) := by gcongr with m _; exact hf'_bdd m _
          _ = 1 := by simp)
      hw' h𝒟_vanish hfl_meas hfl_bdd hfl_zero
  filter_upwards [hvan_fl] with y hy
  let Ctot : ℂ := ((Mw : ℝ) : ℂ) * ∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)
  have hundo : ∀ N : ℕ, multAvg w (twistedProdSeq sys.T i j A a b f y) N =
      Ctot * multAvg w' (G f_l y) N := by
    intro N
    unfold multAvg
    split_ifs
    · simp
    · conv_rhs => rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
      have hMw_eq : ((Mw : ℝ) : ℂ) * w' n = w n := by
        dsimp only [w']
        have hne : ((Mw : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Mw ≠ 0)
        push_cast; field_simp
      have hprod_eq : (∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)) *
          (∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y)) =
          ∏ m ∈ Finset.univ.erase l, f m (zpowMap (sys.T m) (n : ℤ) y) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ => ?_
        dsimp only [f']
        have hne : ((M m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hM1 m] : M m ≠ 0)
        push_cast; field_simp
      have hGl : G f_l y (n : ℤ) =
          (((cocycleIterate ((sys.T j).symm.trans (sys.T i)) A (n : ℤ).toNat
              (zpowMap (sys.T j) (n : ℤ) y)).1 a b) *
            ∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y)) *
            f_l (π (zpowMap (sys.T l) (n : ℤ) y)) := by
        simp [G, slot_update_twistedProdSeq_eq, hn1]
      have hfl_prod : twistedProdSeq sys.T i j A a b f y (n : ℤ) =
          (((cocycleIterate ((sys.T j).symm.trans (sys.T i)) A (n : ℤ).toNat
              (zpowMap (sys.T j) (n : ℤ) y)).1 a b) *
            ∏ m ∈ Finset.univ.erase l, f m (zpowMap (sys.T m) (n : ℤ) y)) *
            f_l (π (zpowMap (sys.T l) (n : ℤ) y)) := by
        simp only [twistedProdSeq, hn1, ↓reduceIte]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), hfl_eq]
        ring
      rw [hGl, hfl_prod]
      dsimp only [Ctot]
      set Uab := (cocycleIterate ((sys.T j).symm.trans (sys.T i)) A (n : ℤ).toNat
        (zpowMap (sys.T j) (n : ℤ) y)).1 a b
      calc w n * ((Uab * ∏ m ∈ Finset.univ.erase l, f m (zpowMap (sys.T m) (n : ℤ) y)) *
              f_l (π (zpowMap (sys.T l) (n : ℤ) y)))
          = (((Mw : ℝ) : ℂ) * w' n) *
              ((Uab * ((∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)) *
                (∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y)))) *
                f_l (π (zpowMap (sys.T l) (n : ℤ) y))) := by rw [hMw_eq, hprod_eq]
        _ = ((Mw : ℝ) : ℂ) * (∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)) *
              (w' n * ((Uab * ∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) (n : ℤ) y)) *
                f_l (π (zpowMap (sys.T l) (n : ℤ) y)))) := by ring
  simp_rw [hundo]
  simpa using hy.const_mul Ctot

/-- **Theorem 6(a) (infinitely many `s ≥ 1`, untwisted)**:
under quantitative `2^{s+k+1}`-mixing for infinitely many `s ≥ 1`, on a single conull set in `Y`
both `‖g̃_y‖_{U^q([1, N])} → 0` for all `q ≥ 1` and `multAvg (e ∘ P) (g_y) N → 0` for every real
polynomial `P : Polynomial ℝ`. -/
theorem theorem6a_mixing_inf_untwisted
    {r k : ℕ} (hr : 1 ≤ r)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1))
    (hv0 : v l ≠ 0) (hvd : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (π : Y → X) (hπ : MeasurePreserving π μY μ)
    (sys : CommutingMPS Y μY (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = actX.act (Multiplicative.ofAdd (v m)) (π y))
    (𝒟 : Set (X → ℂ)) (h𝒟 : HasDenseMeanZeroSpan μ 𝒟)
    (hmix : ∀ S : ℕ, ∃ s : ℕ, S ≤ s ∧ 1 ≤ s ∧ HasQuantMixing actX k s 𝒟)
    (f : Fin (k + 1) → Y → ℂ) (f_l : X → ℂ)
    (hf_meas : ∀ m : Fin (k + 1), m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m : Fin (k + 1), m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hfl_meas : Measurable f_l) (hfl_bdd : ∃ C : ℝ, ∀ x, ‖f_l x‖ ≤ C)
    (hfl_zero : ∫ x, f_l x ∂μ = 0) (hfl_eq : ∀ y, f l y = f_l (π y)) :
    ∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (prodSeq sys.T f y))) atTop (nhds 0)) ∧
      (∀ P : Polynomial ℝ,
        Tendsto (fun N : ℕ => multAvg (fun n => ePhase (P.eval (n : ℝ))) (prodSeq sys.T f y) N)
          atTop (nhds 0)) := by
  classical
  have hM_ex : ∀ m : Fin (k + 1), ∃ M : ℝ, 1 ≤ M ∧ ∀ y, ‖f m y‖ ≤ M := by
    intro m
    by_cases hm : m = l
    · subst hm
      rcases hfl_bdd with ⟨C, hC⟩
      exact ⟨max C 1, le_max_right _ _, fun y => by rw [hfl_eq y]; exact le_trans (hC _) (le_max_left _ _)⟩
    · rcases hf_bdd m hm with ⟨C, hC⟩
      exact ⟨max C 1, le_max_right _ _, fun y => le_trans (hC y) (le_max_left _ _)⟩
  choose M hM1 hMbdd using hM_ex
  rcases hfl_bdd with ⟨Cfl, hCfl⟩
  let Mfl : ℝ := max Cfl 1
  have hMfl1 : 1 ≤ Mfl := le_max_right _ _
  let f_l' : X → ℂ := fun x => ((1 / Mfl : ℝ) : ℂ) * f_l x
  have hfl'_meas : Measurable f_l' := measurable_const.mul hfl_meas
  have hfl'_bdd : ∀ x, ‖f_l' x‖ ≤ 1 := fun x => by
    simp only [f_l', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Mfl)]
    rw [one_div_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (le_trans (hCfl x) (le_max_left _ _))
  have hfl'_zero : ∫ x, f_l' x ∂μ = 0 := by
    simp only [f_l', integral_const_mul, hfl_zero, mul_zero]
  let f' : Fin (k + 1) → Y → ℂ := fun m y => ((1 / M m : ℝ) : ℂ) * f m y
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => by
    by_cases hm : m = l
    · subst hm
      have : f' m = fun y => ((1 / M m : ℝ) : ℂ) * f_l (π y) := by ext y; simp [f', hfl_eq]
      rw [this]; exact measurable_const.mul (hfl_meas.comp hπ.measurable)
    · exact measurable_const.mul (hf_meas m hm)
  have hf'_bdd : ∀ m y, ‖f' m y‖ ≤ 1 := fun m y => by
    have hMm : 0 < M m := by linarith [hM1 m]
    simp only [f', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / M m)]
    rw [one_div_mul_eq_div]
    exact (div_le_one hMm).mpr (hMbdd m y)
  let G : (X → ℂ) → Y → ℤ → ℂ := fun h y =>
    prodSeq sys.T (Function.update f' l (fun z => h (π z))) y
  -- Step 1: Every `g ∈ 𝒟` has `U^q → 0` a.e. for all `q ≥ 1`
  have h𝒟_vanish : ∀ g ∈ 𝒟, ∀ᵐ y ∂μY,
      ∀ q : ℕ, 1 ≤ q → Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G g y))) atTop (nhds 0) := by
    intro g hg
    obtain ⟨hg_meas, ⟨Cg, hCg⟩, _⟩ := h𝒟.1 g hg
    let Mg : ℝ := max Cg 1
    have hMg1 : 1 ≤ Mg := le_max_right _ _
    let g' : X → ℂ := fun x => ((1 / Mg : ℝ) : ℂ) * g x
    have hg'_meas : Measurable g' := measurable_const.mul hg_meas
    have hg'_bdd : ∀ x, ‖g' x‖ ≤ 1 := fun x => by
      simp only [g', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Mg)]
      rw [one_div_mul_eq_div]
      exact (div_le_one (by positivity)).mpr (le_trans (hCg x) (le_max_left _ _))
    have hq_each : ∀ q : ℕ, 1 ≤ q →
        ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G g' y))) atTop (nhds 0) := by
      intro q hq
      obtain ⟨s, hqs, hs1, hmix_s⟩ := hmix q
      obtain ⟨C_g, β, hCg_nn, hβ, hmix_g⟩ := hmix_s g hg
      have hmix_g' := quantMixing_scale actX hCg_nn hMg1 hmix_g
      have hvan_s : ∀ᵐ y ∂μY,
          Tendsto (fun N : ℕ => gowersNorm (s + 1) N (truncSeq N (G g' y))) atTop (nhds 0) := by
        refine remark8_lacunary_gowers (by omega : 1 ≤ s + 1)
          (fun n => measurable_prodSeq_at sys.T (fun m => by
            by_cases hm : m = l
            · subst hm; simp only [Function.update_self]; exact hg'_meas.comp hπ.measurable
            · simp only [Function.update_of_ne hm]; exact hf'_meas m) n)
          (fun y n => norm_prodSeq_le sys.T (fun m z => by
            by_cases hm : m = l
            · subst hm; simp only [Function.update_self]; exact hg'_bdd _
            · simp only [Function.update_of_ne hm]; exact hf'_bdd m z) y n)
          (fun η hη0 hη1 => ?_)
        refine summable_lacunary_of_pow_le (k := k)
          (I := fun N => ∫ y, (gowersNorm (s + 1) N (truncSeq N (G g' y))) ^ (2 ^ (s + 1)) ∂μY)
          (fun _ => integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _)) _)
          (K := Dconst (k + 1) s) (C₁ := (2 : ℝ) ^ ((s + 1) + k) * C_g * (2 : ℝ) ^ β)
          (C₂ := (6 : ℝ) ^ (((s + 1) + k) + 1)) (β := β)
          (by unfold Dconst Bconst; split_ifs <;> positivity)
          (by positivity) (by positivity) hβ
          (fun N hN => ?_) η hη0 hη1
        have hre_eq : ∫ y, (gowersNorm (s + 1) N (truncSeq N (G g' y))) ^ (2 ^ (s + 1)) ∂μY =
            ∫ y, (gowersPow (s + 1) N (truncSeq N (G g' y))).re ∂μY := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          exact gowersNorm_pow_eq_re (by omega) (by omega) (IsSupportedOnIcc.truncSeq N _)
        rw [hre_eq]
        have h1a := theorem1a_gowers sys l (Function.update f' l (fun z => g' (π z)))
          (fun m => by
            by_cases hm : m = l
            · subst hm; simp only [Function.update_self]; exact hg'_meas.comp hπ.measurable
            · simp only [Function.update_of_ne hm]; exact hf'_meas m)
          (fun m z => by
            by_cases hm : m = l
            · subst hm; simp only [Function.update_self]; exact hg'_bdd _
            · simp only [Function.update_of_ne hm]; exact hf'_bdd m z)
          (by omega : 1 ≤ N) hs1
        simp only [Function.update_self] at h1a
        have hbox := box_sum_s_le hr actX hv0 hvd hπ sys hlift hg'_meas hg'_bdd hCg_nn
          (lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hβ) hmix_g' hN
        calc (∫ y, (gowersPow (s + 1) N (truncSeq N (G g' y))).re ∂μY) ^ (2 ^ k)
            ≤ (Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
                ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                    ‖∫ y, iterMapMulDiff
                      (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                        (fun m : Fin k => slotDirections sys.T l m.succ))
                      (Fin.append (fun j => (h j).1) (fun m => (u m).1))
                      (fun y => g' (π y)) y ∂μY‖ := h1a
          _ = Dconst (k + 1) s * (((1 : ℝ) / (N : ℝ) ^ (s + (k + 1))) *
                ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                    ‖∫ y, iterMapMulDiff
                      (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                        (fun m : Fin k => slotDirections sys.T l m.succ))
                      (Fin.append (fun j => (h j).1) (fun m => (u m).1))
                      (fun y => g' (π y)) y ∂μY‖) := by ring
          _ ≤ Dconst (k + 1) s *
                (((2 : ℝ) ^ ((s + 1) + k) * C_g * (2 : ℝ) ^ β) * (Real.log (N : ℝ)) ^ (-β) +
                  (6 : ℝ) ^ (((s + 1) + k) + 1) * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hbox (by unfold Dconst Bconst; split_ifs <;> positivity)
      filter_upwards [hvan_s] with y hy
      refine squeeze_zero_norm' ?_ (by
        have hlim := hy.const_mul (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((s + 1) - q))
        rwa [mul_zero] at hlim)
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _))]
      exact gowersNorm_le_of_le (q := q) (r := s + 1) hN hq (by omega)
        (IsSupportedOnIcc.truncSeq N _)
    have hall : ∀ᵐ y ∂μY, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G g' y))) atTop (nhds 0) := by
      have := ae_all_iff.mpr fun q : {q : ℕ // 1 ≤ q} => hq_each q.1 q.2
      filter_upwards [this] with y hy q hq
      exact hy ⟨q, hq⟩
    filter_upwards [hall] with y hy q hq
    have hscale : ∀ N : ℕ, 1 ≤ N →
        gowersNorm q N (truncSeq N (G g y)) =
          Mg * gowersNorm q N (truncSeq N (G g' y)) := by
      intro N hN
      have htrunc : truncSeq N (G g y) = fun n => ((Mg : ℝ) : ℂ) * truncSeq N (G g' y) n := by
        ext n
        unfold truncSeq
        split_ifs
        · dsimp only [G]
          rw [slot_update_prodSeq_eq (h := g), slot_update_prodSeq_eq (h := g')]
          split_ifs
          · have hne : ((Mg : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Mg ≠ 0)
            dsimp only [g']; push_cast; field_simp
          · simp
        · simp
      rw [htrunc, gowersNorm_const_mul hq hN (IsSupportedOnIcc.truncSeq N _),
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine squeeze_zero_norm' ?_ (by simpa using (hy q hq).const_mul Mg)
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _)), hscale N hN]
  -- Step 2: Transfer from `𝒟` to `f_l'` via `L^2`-density + asymmetric `L^1` stability
  have hvan_fl' : ∀ᵐ y ∂μY, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G f_l' y))) atTop (nhds 0) :=
    ae_tendsto_gowers_of_dense_span hπ (sys.mp l) h𝒟 G
      (fun h₁ h₂ y n => by
        dsimp only [G]
        rw [slot_update_prodSeq_eq (h := fun x => h₁ x + h₂ x),
          slot_update_prodSeq_eq (h := h₁), slot_update_prodSeq_eq (h := h₂)]
        split_ifs <;> ring)
      (fun c h y n => by
        dsimp only [G]
        rw [slot_update_prodSeq_eq (h := fun x => c * h x), slot_update_prodSeq_eq (h := h)]
        split_ifs <;> ring)
      (fun y n => by
        dsimp only [G]
        rw [slot_update_prodSeq_eq (π := π) (h := fun _ => 0)]
        split_ifs <;> ring)
      (fun h₁ h₂ y n hn => by
        dsimp only [G]
        rw [slot_update_prodSeq_eq (h := h₁), slot_update_prodSeq_eq (h := h₂)]
        simp only [show (1 : ℤ) ≤ (n : ℤ) by omega, ↓reduceIte]
        rw [← mul_sub, norm_mul, norm_prod]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        calc ∏ m ∈ Finset.univ.erase l, ‖f' m (zpowMap (sys.T m) (n : ℤ) y)‖
            ≤ ∏ _m ∈ Finset.univ.erase l, (1 : ℝ) := by gcongr with m _; exact hf'_bdd m _
          _ = 1 := by simp)
      h𝒟_vanish hfl'_meas hfl'_bdd
      (fun y n => norm_prodSeq_le sys.T (fun m z => by
        by_cases hm : m = l
        · subst hm; simp only [Function.update_self]; exact hfl'_bdd _
        · simp only [Function.update_of_ne hm]; exact hf'_bdd m z) y n)
      hfl'_zero
  -- Step 3: Undo rescaling and deduce polynomial-phase orthogonality on the same conull set
  filter_upwards [hvan_fl'] with y hy
  let Ctot : ℂ := ((Mfl : ℝ) : ℂ) * ∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)
  have hgowers : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (prodSeq sys.T f y))) atTop (nhds 0) := by
    intro q hq
    have hscale : ∀ N : ℕ, 1 ≤ N →
        gowersNorm q N (truncSeq N (prodSeq sys.T f y)) =
          ‖Ctot‖ * gowersNorm q N (truncSeq N (G f_l' y)) := by
      intro N hN
      have htrunc : truncSeq N (prodSeq sys.T f y) =
          fun n => Ctot * truncSeq N (G f_l' y) n := by
        ext n
        unfold truncSeq
        split_ifs with hn
        · have hn1 : 1 ≤ n := hn.1
          have hMfl_eq : ((Mfl : ℝ) : ℂ) * f_l' (π (zpowMap (sys.T l) n y)) =
              f_l (π (zpowMap (sys.T l) n y)) := by
            dsimp only [f_l']
            have hne : ((Mfl : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Mfl ≠ 0)
            push_cast; field_simp
          have hprod_eq : (∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)) *
              (∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) n y)) =
              ∏ m ∈ Finset.univ.erase l, f m (zpowMap (sys.T m) n y) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun m _ => ?_
            dsimp only [f']
            have hne : ((M m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hM1 m] : M m ≠ 0)
            push_cast; field_simp
          have hGl : G f_l' y n =
              (∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) n y)) *
                f_l' (π (zpowMap (sys.T l) n y)) := by
            simp [G, slot_update_prodSeq_eq, hn1]
          have hfl_prod : prodSeq sys.T f y n =
              (∏ m ∈ Finset.univ.erase l, f m (zpowMap (sys.T m) n y)) *
                f_l (π (zpowMap (sys.T l) n y)) := by
            simp only [prodSeq, hn1, ↓reduceIte]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm, hfl_eq]
          rw [hGl, hfl_prod]
          dsimp only [Ctot]
          rw [← hMfl_eq, ← hprod_eq]
          ring
        · simp
      rw [htrunc, gowersNorm_const_mul hq hN (IsSupportedOnIcc.truncSeq N _)]
    refine squeeze_zero_norm' ?_ (by simpa using (hy q hq).const_mul ‖Ctot‖)
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _)), hscale N hN]
  exact ⟨hgowers, fun P => tendsto_multAvg_polyPhase_of_tendsto_gowersNorm hgowers P⟩

/-- **Theorem 6(a) (infinitely many `s ≥ 1`, one-ratio unitary cocycle twisted)**:
under quantitative `2^{s+k+1}`-mixing for infinitely many `s ≥ 1`, for any one-ratio unitary
cocycle `A : Y → U(d)` along `T_i T_j^{-1}` (`i, j, l` distinct), on a single conull set in `Y`
both `‖g̃_y^{(A)}‖_{U^q([1, N])} → 0` for all `q ≥ 1` and `multAvg (e ∘ P) (g_y^{(A)}) N → 0`
for every real polynomial `P : Polynomial ℝ`. -/
theorem theorem6a_mixing_inf_twisted
    {r k d : ℕ} (hr : 1 ≤ r)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    (v : Fin (k + 1) → Fin r → ℤ) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hv0 : v l ≠ 0) (hvd : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (π : Y → X) (hπ : MeasurePreserving π μY μ)
    (sys : CommutingMPS Y μY (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = actX.act (Multiplicative.ofAdd (v m)) (π y))
    (A : Y → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A) (a b : Fin d)
    (𝒟 : Set (X → ℂ)) (h𝒟 : HasDenseMeanZeroSpan μ 𝒟)
    (hmix : ∀ S : ℕ, ∃ s : ℕ, S ≤ s ∧ 1 ≤ s ∧ HasQuantMixing actX k s 𝒟)
    (f : Fin (k + 1) → Y → ℂ) (f_l : X → ℂ)
    (hf_meas : ∀ m : Fin (k + 1), m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m : Fin (k + 1), m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hfl_meas : Measurable f_l) (hfl_bdd : ∃ C : ℝ, ∀ x, ‖f_l x‖ ≤ C)
    (hfl_zero : ∫ x, f_l x ∂μ = 0) (hfl_eq : ∀ y, f l y = f_l (π y)) :
    ∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ =>
          gowersNorm q N (truncSeq N (twistedProdSeq sys.T i j A a b f y))) atTop (nhds 0)) ∧
      (∀ P : Polynomial ℝ,
        Tendsto (fun N : ℕ =>
          multAvg (fun n => ePhase (P.eval (n : ℝ))) (twistedProdSeq sys.T i j A a b f y) N)
          atTop (nhds 0)) := by
  classical
  have hM_ex : ∀ m : Fin (k + 1), ∃ M : ℝ, 1 ≤ M ∧ ∀ y, ‖f m y‖ ≤ M := by
    intro m
    by_cases hm : m = l
    · subst hm
      rcases hfl_bdd with ⟨C, hC⟩
      exact ⟨max C 1, le_max_right _ _, fun y => by rw [hfl_eq y]; exact le_trans (hC _) (le_max_left _ _)⟩
    · rcases hf_bdd m hm with ⟨C, hC⟩
      exact ⟨max C 1, le_max_right _ _, fun y => le_trans (hC y) (le_max_left _ _)⟩
  choose M hM1 hMbdd using hM_ex
  rcases hfl_bdd with ⟨Cfl, hCfl⟩
  let Mfl : ℝ := max Cfl 1
  have hMfl1 : 1 ≤ Mfl := le_max_right _ _
  let f_l' : X → ℂ := fun x => ((1 / Mfl : ℝ) : ℂ) * f_l x
  have hfl'_meas : Measurable f_l' := measurable_const.mul hfl_meas
  have hfl'_bdd : ∀ x, ‖f_l' x‖ ≤ 1 := fun x => by
    simp only [f_l', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Mfl)]
    rw [one_div_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (le_trans (hCfl x) (le_max_left _ _))
  have hfl'_zero : ∫ x, f_l' x ∂μ = 0 := by
    simp only [f_l', integral_const_mul, hfl_zero, mul_zero]
  let f' : Fin (k + 1) → Y → ℂ := fun m y => ((1 / M m : ℝ) : ℂ) * f m y
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => by
    by_cases hm : m = l
    · subst hm
      have : f' m = fun y => ((1 / M m : ℝ) : ℂ) * f_l (π y) := by ext y; simp [f', hfl_eq]
      rw [this]; exact measurable_const.mul (hfl_meas.comp hπ.measurable)
    · exact measurable_const.mul (hf_meas m hm)
  have hf'_bdd : ∀ m y, ‖f' m y‖ ≤ 1 := fun m y => by
    have hMm : 0 < M m := by linarith [hM1 m]
    simp only [f', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / M m)]
    rw [one_div_mul_eq_div]
    exact (div_le_one hMm).mpr (hMbdd m y)
  let G : (X → ℂ) → Y → ℤ → ℂ := fun h y =>
    twistedProdSeq sys.T i j A a b (Function.update f' l (fun z => h (π z))) y
  have h𝒟_vanish : ∀ g ∈ 𝒟, ∀ᵐ y ∂μY,
      ∀ q : ℕ, 1 ≤ q → Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G g y))) atTop (nhds 0) := by
    intro g hg
    obtain ⟨hg_meas, ⟨Cg, hCg⟩, _⟩ := h𝒟.1 g hg
    let Mg : ℝ := max Cg 1
    have hMg1 : 1 ≤ Mg := le_max_right _ _
    let g' : X → ℂ := fun x => ((1 / Mg : ℝ) : ℂ) * g x
    have hg'_meas : Measurable g' := measurable_const.mul hg_meas
    have hg'_bdd : ∀ x, ‖g' x‖ ≤ 1 := fun x => by
      simp only [g', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Mg)]
      rw [one_div_mul_eq_div]
      exact (div_le_one (by positivity)).mpr (le_trans (hCg x) (le_max_left _ _))
    have hq_each : ∀ q : ℕ, 1 ≤ q →
        ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G g' y))) atTop (nhds 0) := by
      intro q hq
      obtain ⟨s, hqs, hs1, hmix_s⟩ := hmix q
      obtain ⟨C_g, β, hCg_nn, hβ, hmix_g⟩ := hmix_s g hg
      have hmix_g' := quantMixing_scale actX hCg_nn hMg1 hmix_g
      have hvan_s : ∀ᵐ y ∂μY,
          Tendsto (fun N : ℕ => gowersNorm (s + 1) N (truncSeq N (G g' y))) atTop (nhds 0) := by
        refine remark8_lacunary_gowers (by omega : 1 ≤ s + 1)
          (fun n => measurable_twistedProdSeq_at sys.T i j hA a b (fun m => by
            by_cases hm : m = l
            · subst hm; simp only [Function.update_self]; exact hg'_meas.comp hπ.measurable
            · simp only [Function.update_of_ne hm]; exact hf'_meas m) n)
          (fun y n => norm_twistedProdSeq_le sys.T i j A a b (fun m z => by
            by_cases hm : m = l
            · subst hm; simp only [Function.update_self]; exact hg'_bdd _
            · simp only [Function.update_of_ne hm]; exact hf'_bdd m z) y n)
          (fun η hη0 hη1 => ?_)
        refine summable_lacunary_of_pow_le (k := k)
          (I := fun N => ∫ y, (gowersNorm (s + 1) N (truncSeq N (G g' y))) ^ (2 ^ (s + 1)) ∂μY)
          (fun _ => integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _)) _)
          (K := (d : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s)
          (C₁ := (2 : ℝ) ^ ((s + 1) + k) * C_g * (2 : ℝ) ^ β)
          (C₂ := (6 : ℝ) ^ (((s + 1) + k) + 1)) (β := β)
          (by unfold Dconst Bconst; split_ifs <;> positivity)
          (by positivity) (by positivity) hβ
          (fun N hN => ?_) η hη0 hη1
        have hre_eq : ∫ y, (gowersNorm (s + 1) N (truncSeq N (G g' y))) ^ (2 ^ (s + 1)) ∂μY =
            ∫ y, (gowersPow (s + 1) N (truncSeq N (G g' y))).re ∂μY := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          exact gowersNorm_pow_eq_re (by omega) (by omega) (IsSupportedOnIcc.truncSeq N _)
        rw [hre_eq]
        have h1b := theorem1b_cocycle_gowers_of_triangle sys l i j hij hil hjl A hA a b
          (Function.update f' l (fun z => g' (π z)))
          (fun m => by
            by_cases hm : m = l
            · subst hm; simp only [Function.update_self]; exact hg'_meas.comp hπ.measurable
            · simp only [Function.update_of_ne hm]; exact hf'_meas m)
          (fun m z => by
            by_cases hm : m = l
            · subst hm; simp only [Function.update_self]; exact hg'_bdd _
            · simp only [Function.update_of_ne hm]; exact hf'_bdd m z)
          (by omega : 1 ≤ N) hs1
          (fun g0 hg0 => lemma7a_re_nonneg (by omega) (by omega) hg0)
          (fun g1 g2 hg1 hg2 => lemma7a_triangle (by omega) (by omega) hg1 hg2)
        simp only [Function.update_self] at h1b
        have hbox := box_sum_s_le hr actX hv0 hvd hπ sys hlift hg'_meas hg'_bdd hCg_nn
          (lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hβ) hmix_g' hN
        calc (∫ y, (gowersPow (s + 1) N (truncSeq N (G g' y))).re ∂μY) ^ (2 ^ k)
            ≤ ((d : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
                ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                    ‖∫ y, iterMapMulDiff
                      (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                        (fun m : Fin k => slotDirections sys.T l m.succ))
                      (Fin.append (fun j => (h j).1) (fun m => (u m).1))
                      (fun y => g' (π y)) y ∂μY‖ := h1b
          _ = ((d : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s) *
                (((1 : ℝ) / (N : ℝ) ^ (s + (k + 1))) *
                  ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                    ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                      ‖∫ y, iterMapMulDiff
                        (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                          (fun m : Fin k => slotDirections sys.T l m.succ))
                        (Fin.append (fun j => (h j).1) (fun m => (u m).1))
                        (fun y => g' (π y)) y ∂μY‖) := by ring
          _ ≤ ((d : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s) *
                (((2 : ℝ) ^ ((s + 1) + k) * C_g * (2 : ℝ) ^ β) * (Real.log (N : ℝ)) ^ (-β) +
                  (6 : ℝ) ^ (((s + 1) + k) + 1) * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hbox (by unfold Dconst Bconst; split_ifs <;> positivity)
      filter_upwards [hvan_s] with y hy
      refine squeeze_zero_norm' ?_ (by
        have hlim := hy.const_mul (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((s + 1) - q))
        rwa [mul_zero] at hlim)
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _))]
      exact gowersNorm_le_of_le (q := q) (r := s + 1) hN hq (by omega)
        (IsSupportedOnIcc.truncSeq N _)
    have hall : ∀ᵐ y ∂μY, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G g' y))) atTop (nhds 0) := by
      have := ae_all_iff.mpr fun q : {q : ℕ // 1 ≤ q} => hq_each q.1 q.2
      filter_upwards [this] with y hy q hq
      exact hy ⟨q, hq⟩
    filter_upwards [hall] with y hy q hq
    have hscale : ∀ N : ℕ, 1 ≤ N →
        gowersNorm q N (truncSeq N (G g y)) =
          Mg * gowersNorm q N (truncSeq N (G g' y)) := by
      intro N hN
      have htrunc : truncSeq N (G g y) = fun n => ((Mg : ℝ) : ℂ) * truncSeq N (G g' y) n := by
        ext n
        unfold truncSeq
        split_ifs
        · dsimp only [G]
          rw [slot_update_twistedProdSeq_eq (h := g), slot_update_twistedProdSeq_eq (h := g')]
          split_ifs
          · have hne : ((Mg : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Mg ≠ 0)
            dsimp only [g']; push_cast; field_simp
          · simp
        · simp
      rw [htrunc, gowersNorm_const_mul hq hN (IsSupportedOnIcc.truncSeq N _),
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine squeeze_zero_norm' ?_ (by simpa using (hy q hq).const_mul Mg)
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _)), hscale N hN]
  have hvan_fl' : ∀ᵐ y ∂μY, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (G f_l' y))) atTop (nhds 0) :=
    ae_tendsto_gowers_of_dense_span hπ (sys.mp l) h𝒟 G
      (fun h₁ h₂ y n => by
        dsimp only [G]
        rw [slot_update_twistedProdSeq_eq (h := fun x => h₁ x + h₂ x),
          slot_update_twistedProdSeq_eq (h := h₁), slot_update_twistedProdSeq_eq (h := h₂)]
        split_ifs <;> ring)
      (fun c h y n => by
        dsimp only [G]
        rw [slot_update_twistedProdSeq_eq (h := fun x => c * h x),
          slot_update_twistedProdSeq_eq (h := h)]
        split_ifs <;> ring)
      (fun y n => by
        dsimp only [G]
        rw [slot_update_twistedProdSeq_eq (π := π) (h := fun _ => 0)]
        split_ifs <;> ring)
      (fun h₁ h₂ y n hn => by
        dsimp only [G]
        rw [slot_update_twistedProdSeq_eq (h := h₁), slot_update_twistedProdSeq_eq (h := h₂)]
        simp only [show (1 : ℤ) ≤ (n : ℤ) by omega, ↓reduceIte]
        rw [← mul_sub, norm_mul, norm_mul, norm_prod]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        refine le_trans (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (norm_unitary_entry_le_one' _ a b)) ?_
        calc ∏ m ∈ Finset.univ.erase l, ‖f' m (zpowMap (sys.T m) (n : ℤ) y)‖
            ≤ ∏ _m ∈ Finset.univ.erase l, (1 : ℝ) := by gcongr with m _; exact hf'_bdd m _
          _ = 1 := by simp)
      h𝒟_vanish hfl'_meas hfl'_bdd
      (fun y n => norm_twistedProdSeq_le sys.T i j A a b (fun m z => by
        by_cases hm : m = l
        · subst hm; simp only [Function.update_self]; exact hfl'_bdd _
        · simp only [Function.update_of_ne hm]; exact hf'_bdd m z) y n)
      hfl'_zero
  filter_upwards [hvan_fl'] with y hy
  let Ctot : ℂ := ((Mfl : ℝ) : ℂ) * ∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)
  have hgowers : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N : ℕ =>
        gowersNorm q N (truncSeq N (twistedProdSeq sys.T i j A a b f y))) atTop (nhds 0) := by
    intro q hq
    have hscale : ∀ N : ℕ, 1 ≤ N →
        gowersNorm q N (truncSeq N (twistedProdSeq sys.T i j A a b f y)) =
          ‖Ctot‖ * gowersNorm q N (truncSeq N (G f_l' y)) := by
      intro N hN
      have htrunc : truncSeq N (twistedProdSeq sys.T i j A a b f y) =
          fun n => Ctot * truncSeq N (G f_l' y) n := by
        ext n
        unfold truncSeq
        split_ifs with hn
        · have hn1 : 1 ≤ n := hn.1
          have hMfl_eq : ((Mfl : ℝ) : ℂ) * f_l' (π (zpowMap (sys.T l) n y)) =
              f_l (π (zpowMap (sys.T l) n y)) := by
            dsimp only [f_l']
            have hne : ((Mfl : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Mfl ≠ 0)
            push_cast; field_simp
          have hprod_eq : (∏ m ∈ Finset.univ.erase l, ((M m : ℝ) : ℂ)) *
              (∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) n y)) =
              ∏ m ∈ Finset.univ.erase l, f m (zpowMap (sys.T m) n y) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun m _ => ?_
            dsimp only [f']
            have hne : ((M m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hM1 m] : M m ≠ 0)
            push_cast; field_simp
          have hGl : G f_l' y n =
              (((cocycleIterate ((sys.T j).symm.trans (sys.T i)) A n.toNat
                  (zpowMap (sys.T j) n y)).1 a b) *
                ∏ m ∈ Finset.univ.erase l, f' m (zpowMap (sys.T m) n y)) *
                f_l' (π (zpowMap (sys.T l) n y)) := by
            simp [G, slot_update_twistedProdSeq_eq, hn1]
          have hfl_prod : twistedProdSeq sys.T i j A a b f y n =
              (((cocycleIterate ((sys.T j).symm.trans (sys.T i)) A n.toNat
                  (zpowMap (sys.T j) n y)).1 a b) *
                ∏ m ∈ Finset.univ.erase l, f m (zpowMap (sys.T m) n y)) *
                f_l (π (zpowMap (sys.T l) n y)) := by
            simp only [twistedProdSeq, hn1, ↓reduceIte]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), hfl_eq]
            ring
          rw [hGl, hfl_prod]
          dsimp only [Ctot]
          rw [← hMfl_eq, ← hprod_eq]
          ring
        · simp
      rw [htrunc, gowersNorm_const_mul hq hN (IsSupportedOnIcc.truncSeq N _)]
    refine squeeze_zero_norm' ?_ (by simpa using (hy q hq).const_mul ‖Ctot‖)
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _)), hscale N hN]
  exact ⟨hgowers, fun P => tendsto_multAvg_polyPhase_of_tendsto_gowersNorm hgowers P⟩

end BoxGowers
