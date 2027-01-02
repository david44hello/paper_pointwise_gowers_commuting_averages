/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Proofs.Theorem1_Box
public import BoxGowers.Proofs.Lemma7_Gowers
public import BoxGowers.Proofs.Remark8_Lacunary
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Martingale.Convergence

/-!
# BoxGowers.Proofs.Theorem2_Halfspace — Half-Space Filtration Cancellation & Tail Reduction

Complete Lean 4 formalization of Theorem 2 (`thm:halfspace`) of
the paper, covering both the untwisted case (`prodSeq`) and the one-ratio unitary-cocycle
twisted case (`twistedProdSeq`):
- Cube cancellation (`martingale_cube_integral_eq_zero`, display (19)).
- Part (a): Quantitative martingale-difference decay (`theorem2a_martingale_decay_untwisted`,
  `theorem2a_martingale_decay_twisted`).
- General reusable `L^1`-approximation transfer (`l1_approx_transfer_gowers_and_nil`).
- Part (b): Pointwise tail reduction (`theorem2b_tail_reduction_untwisted`,
  `theorem2b_tail_reduction_twisted`).
- Essential intersection modulo `μ`-null sets (`nullSigma`, `piHalfEss`) and Part (c):
  Joint half-space tail reduction (`theorem2c_joint_halfspace_untwisted`,
  `theorem2c_joint_halfspace_twisted`).
-/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory Filter Topology

set_option warn.classDefReducibility false

namespace BoxGowers

/-! ### 1. Basic helpers for `GroupHomZ`, `AbelianMPS`, and box directions -/

section AbelianHelpers

variable {G : Type*} [CommGroup G]

lemma GroupHomZ.map_mul (φ : GroupHomZ G) (g h : G) : φ (g * h) = φ g + φ h :=
  φ.map_mul' g h

lemma GroupHomZ.map_one (φ : GroupHomZ G) : φ 1 = 0 := by
  have h := φ.map_mul 1 1
  rw [mul_one] at h
  omega

lemma GroupHomZ.map_inv (φ : GroupHomZ G) (g : G) : φ g⁻¹ = -φ g := by
  have h := φ.map_mul g g⁻¹
  rw [mul_inv_cancel, φ.map_one] at h
  omega

lemma GroupHomZ.map_pow (φ : GroupHomZ G) (g : G) (n : ℕ) : φ (g ^ n) = (n : ℤ) * φ g := by
  induction n with
  | zero => simp [φ.map_one]
  | succ n ih =>
    rw [pow_succ, φ.map_mul, ih]
    push_cast
    ring

lemma GroupHomZ.map_zpow (φ : GroupHomZ G) (g : G) (n : ℤ) : φ (g ^ n) = n * φ g := by
  cases n with
  | ofNat k =>
    simpa using φ.map_pow g k
  | negSucc k =>
    rw [zpow_negSucc, φ.map_inv, φ.map_pow, Int.negSucc_eq]
    push_cast
    ring

lemma GroupHomZ.map_prod {ι : Type*} (φ : GroupHomZ G) (s : Finset ι) (f : ι → G) :
    φ (∏ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [φ.map_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, φ.map_mul, ih]

/-- Convert an abelian group action `α : AbelianMPS G X μ` and `k` group elements into a
`CommutingMPS X μ k`. -/
def AbelianMPS.toCommutingMPS {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : ℕ}
    (α : AbelianMPS G X μ) (T : Fin k → G) : CommutingMPS X μ k where
  T := fun m => α.act (T m)
  mp := fun m => α.mp (T m)
  comm := fun i j => by
    ext x
    change α.act (T i) (α.act (T j) x) = α.act (T j) (α.act (T i) x)
    rw [← α.act_mul, ← α.act_mul, mul_comm]

lemma AbelianMPS.act_inv_eq_symm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS G X μ) (g : G) :
    (α.act g).symm = α.act g⁻¹ := by
  ext x
  apply (α.act g).injective
  rw [MeasurableEquiv.apply_symm_apply, ← α.act_mul, mul_inv_cancel, α.act_one]

lemma AbelianMPS.act_pow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS G X μ) (g : G) (n : ℕ) (x : X) :
    ((α.act g).toEquiv ^ n) x = α.act (g ^ n) x := by
  induction n with
  | zero => simp [α.act_one]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', α.act_mul]
    rfl

lemma AbelianMPS.zpowMap_act {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS G X μ) (g : G) (n : ℤ) (x : X) :
    zpowMap (α.act g) n x = α.act (g ^ n) x := by
  unfold zpowMap
  cases n with
  | ofNat k =>
    simpa using α.act_pow g k x
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow]
    have hinv : (α.act g).toEquiv⁻¹ = (α.act g⁻¹).toEquiv := by
      ext y
      change (α.act g).symm y = α.act g⁻¹ y
      rw [α.act_inv_eq_symm]
    rw [hinv, α.act_pow, inv_pow]

lemma AbelianMPS.composeShifts_act {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {M : ℕ} (α : AbelianMPS G X μ) (R : Fin M → G) (v : Fin M → ℤ) (x : X) :
    composeShifts (fun r => α.act (R r)) v x = α.act (∏ r : Fin M, R r ^ v r) x := by
  induction M with
  | zero =>
    simp [composeShifts, α.act_one]
  | succ M ih =>
    have hR : (fun r : Fin (M + 1) => α.act (R r)) =
        Fin.cons (α.act (R 0)) (fun r : Fin M => α.act (R r.succ)) := by
      ext r y; refine Fin.cases ?_ ?_ r <;> simp
    have hv : v = Fin.cons (v 0) (fun r : Fin M => v r.succ) := by
      ext r; refine Fin.cases ?_ ?_ r <;> simp
    conv_lhs => rw [hR, hv, composeShifts_cons]
    change zpowMap (α.act (R 0)) (v 0)
        (composeShifts (fun r : Fin M => α.act (R r.succ)) (fun r => v r.succ) x) = _
    rw [ih (fun r => R r.succ) (fun r => v r.succ), α.zpowMap_act, ← α.act_mul, Fin.prod_univ_succ]

/-- Group-level box directions `S_0 = T_l` and `S_{m+1} = T_l * T_{l.succAbove m}⁻¹`. -/
def slotGroupElems {k : ℕ} (T : Fin (k + 1) → G) (l : Fin (k + 1)) : Fin (k + 1) → G :=
  Fin.cons (T l) (fun m : Fin k => T l * (T (l.succAbove m))⁻¹)

lemma slotDirections_abelian {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : ℕ}
    (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1)) (r : Fin (k + 1)) :
    slotDirections (α.toCommutingMPS T).T l r = α.act (slotGroupElems T l r) := by
  refine Fin.cases ?_ ?_ r
  · simp [slotDirections, slotGroupElems, AbelianMPS.toCommutingMPS]
  · intro m
    ext x
    simp only [slotDirections, slotGroupElems, AbelianMPS.toCommutingMPS, Fin.cons_succ,
      MeasurableEquiv.trans_apply]
    rw [α.act_inv_eq_symm, ← α.act_mul]

lemma IsLTransverse.phi_slotGroupElems_ne_zero {k : ℕ}
    {T : Fin (k + 1) → G} {l : Fin (k + 1)} {φ : GroupHomZ G}
    (hφ : IsLTransverse T l φ) (r : Fin (k + 1)) :
    φ (slotGroupElems T l r) ≠ 0 := by
  refine Fin.cases ?_ ?_ r
  · simpa [slotGroupElems] using hφ.1
  · intro m
    simp only [slotGroupElems, Fin.cons_succ]
    rw [φ.map_mul, φ.map_inv]
    have hne := hφ.2 (l.succAbove m) (Fin.succAbove_ne l m)
    omega

end AbelianHelpers

/-! ### 2. Conditional expectation covariance and `parityConj` helpers -/

section CondExpComplex

variable {X : Type*} {m mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]

lemma condExp_comp_measurePreserving_complex {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    (hm : m ≤ mX) {f : X → ℂ} (hf : Integrable f μ) :
    μ[f ∘ T | MeasurableSpace.comap T m] =ᵐ[μ] (μ[f | m]) ∘ T := by
  have hTm : MeasurableSpace.comap T m ≤ mX :=
    (MeasurableSpace.comap_mono hm).trans T.measurable.comap_le
  have hfT : Integrable (f ∘ T) μ := (hT.integrable_comp_emb T.measurableEmbedding).mpr hf
  have hceT_int : Integrable ((μ[f | m]) ∘ T) μ :=
    (hT.integrable_comp_emb T.measurableEmbedding).mpr integrable_condExp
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

omit [IsProbabilityMeasure μ] in
lemma condExp_parityConj (n : ℕ) {f : X → ℂ} (hf : Integrable f μ) :
    μ[fun x => parityConj n (f x) | m] =ᵐ[μ] fun x => parityConj n ((μ[f | m]) x) := by
  unfold parityConj
  split_ifs
  · exact EventuallyEq.rfl
  · exact (Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm (m := m) hf).symm

lemma stronglyMeasurable_parityConj_comp {m : MeasurableSpace X} (n : ℕ) {f : X → ℂ}
    (hf : StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun x => parityConj n (f x)) := by
  unfold parityConj
  split_ifs
  · exact hf
  · exact Complex.continuous_conj.comp_stronglyMeasurable hf

end CondExpComplex

/-! ### 3. Cube cancellation lemma (`martingale_cube_integral_eq_zero`, eq. 19) -/

/-- **Cube cancellation lemma (Theorem 2(a), display (19))**:
For a bounded `φ`-martingale difference `d` along a `G`-covariant `φ`-filtration `ℱ`, and any
list of nonzero shifts `v : Fin M → ℤ` along directions `R : Fin M → G` with `φ (R r) ≠ 0`,
`∫ x, iterMapMulDiff (fun r => α.act (R r)) v d x ∂μ = 0`. -/
theorem martingale_cube_integral_eq_zero
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    (α : AbelianMPS G X μ) (φ : GroupHomZ G)
    (ℱ : CovariantFiltration α φ) {m₀ : ℤ} {d : X → ℂ}
    (hd : IsMartingaleDiff ℱ m₀ d)
    {M : ℕ} (R : Fin M → G) (hR : ∀ r, φ (R r) ≠ 0)
    (v : Fin M → ℤ) (hv : ∀ r, v r ≠ 0) :
    ∫ x, iterMapMulDiff (fun r => α.act (R r)) v d x ∂μ = 0 := by
  classical
  rcases hd with ⟨hd_sm, ⟨C, hd_bdd⟩, hd_ce⟩
  let g : (Fin M → Bool) → G := fun ε => ∏ r : Fin M, R r ^ (if ε r then v r else 0)
  let εStar : Fin M → Bool := fun r => decide (0 < v r * φ (R r))
  let pStar : ℤ := m₀ + φ (g εStar)
  have hphi_g : ∀ ε : Fin M → Bool,
      φ (g ε) = ∑ r : Fin M, if ε r then v r * φ (R r) else 0 := by
    intro ε
    simp only [g, φ.map_prod]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [φ.map_zpow]
    cases ε r <;> simp
  have hphi_lt : ∀ ε : Fin M → Bool, ε ≠ εStar → φ (g ε) ≤ φ (g εStar) - 1 := by
    intro ε hne
    have hex : ∃ r₀ : Fin M, ε r₀ ≠ εStar r₀ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex
    rw [hphi_g ε, hphi_g εStar]
    have hterm_le : ∀ r : Fin M,
        (if ε r then v r * φ (R r) else 0) ≤ (if εStar r then v r * φ (R r) else 0) := by
      intro r
      simp only [εStar]
      by_cases hpos : 0 < v r * φ (R r)
      · cases ε r <;> simp [hpos, hpos.le]
      · cases ε r
        · simp [hpos]
        · simp [hpos]; omega
    have hterm_strict :
        (if ε r₀ then v r₀ * φ (R r₀) else 0) + 1 ≤
          (if εStar r₀ then v r₀ * φ (R r₀) else 0) := by
      have hnz : v r₀ * φ (R r₀) ≠ 0 := mul_ne_zero (hv r₀) (hR r₀)
      simp only [εStar] at hr₀ ⊢
      by_cases hpos : 0 < v r₀ * φ (R r₀)
      · have hε : ε r₀ = false := by
          cases h : ε r₀
          · rfl
          · simp [h, hpos] at hr₀
        simp [hε, hpos]; omega
      · have hε : ε r₀ = true := by
          cases h : ε r₀
          · simp [h, hpos] at hr₀
          · rfl
        simp [hε, hpos]; omega
    have hsum_erase :
        ∑ r ∈ Finset.univ.erase r₀, (if ε r then v r * φ (R r) else 0) ≤
        ∑ r ∈ Finset.univ.erase r₀, (if εStar r then v r * φ (R r) else 0) :=
      Finset.sum_le_sum fun r _ => hterm_le r
    have h1 := Finset.add_sum_erase Finset.univ (fun r => if ε r then v r * φ (R r) else 0)
      (Finset.mem_univ r₀)
    have h2 := Finset.add_sum_erase Finset.univ (fun r => if εStar r then v r * φ (R r) else 0)
      (Finset.mem_univ r₀)
    linarith
  have hshift_eq : ∀ (ε : Fin M → Bool) (x : X),
      composeShifts (fun r => α.act (R r)) (fun r => if ε r then v r else 0) x =
        α.act (g ε) x :=
    fun ε x => α.composeShifts_act R (fun r => if ε r then v r else 0) x
  let term : (Fin M → Bool) → X → ℂ := fun ε x =>
    parityConj (cubeWeight ε) (d (α.act (g ε) x))
  let Prest : X → ℂ := fun x => ∏ ε ∈ Finset.univ.erase εStar, term ε x
  let Dstar : X → ℂ := term εStar
  have hiter_eq : ∀ x : X,
      iterMapMulDiff (fun r => α.act (R r)) v d x = Prest x * Dstar x := by
    intro x
    unfold iterMapMulDiff
    simp_rw [hshift_eq]
    rw [mul_comm]
    exact (Finset.mul_prod_erase Finset.univ (fun ε => term ε x) (Finset.mem_univ εStar)).symm
  have hterm_sm_m : ∀ ε : Fin M → Bool,
      StronglyMeasurable[ℱ.F (m₀ + φ (g ε))] (term ε) := by
    intro ε
    have hcomp : StronglyMeasurable[MeasurableSpace.comap (α.act (g ε)) (ℱ.F m₀)]
        (d ∘ α.act (g ε)) :=
      hd_sm.comp_measurable (Measurable.of_comap_le le_rfl)
    rw [ℱ.covariant (g ε) m₀] at hcomp
    exact stronglyMeasurable_parityConj_comp (cubeWeight ε) hcomp
  have hPrest_sm : StronglyMeasurable[ℱ.F (pStar - 1)] Prest := by
    have hPrest_eq : Prest = ∏ ε ∈ Finset.univ.erase εStar, term ε := by
      ext x; simp [Prest]
    rw [hPrest_eq]
    refine Finset.stronglyMeasurable_prod (Finset.univ.erase εStar) fun ε hε => ?_
    have hne : ε ≠ εStar := Finset.ne_of_mem_erase hε
    have hle : m₀ + φ (g ε) ≤ pStar - 1 := by
      have := hphi_lt ε hne
      dsimp only [pStar]
      omega
    exact (hterm_sm_m ε).mono (ℱ.mono hle)
  have hM_bdd : 0 ≤ max C 0 := le_max_right C 0
  have hd_bdd' : ∀ x, ‖d x‖ ≤ max C 0 := fun x => le_trans (hd_bdd x) (le_max_left C 0)
  have hd_int : Integrable d μ :=
    Integrable.of_bound (hd_sm.mono (ℱ.F_le m₀)).aestronglyMeasurable (max C 0)
      (ae_of_all _ hd_bdd')
  have hDstar_int : Integrable Dstar μ :=
    Integrable.of_bound ((hterm_sm_m εStar).mono (ℱ.F_le _)).aestronglyMeasurable (max C 0)
      (ae_of_all _ fun x => by
        simp only [Dstar, term, parityConj_norm]
        exact hd_bdd' _)
  have hprod_int : Integrable (fun x => Prest x * Dstar x) μ := by
    have hsm : StronglyMeasurable (fun x => Prest x * Dstar x) :=
      (hPrest_sm.mono (ℱ.F_le _)).mul ((hterm_sm_m εStar).mono (ℱ.F_le _))
    refine Integrable.of_bound hsm.aestronglyMeasurable ((max C 0) ^ (2 ^ M))
      (ae_of_all _ fun x => ?_)
    rw [← hiter_eq x]
    unfold iterMapMulDiff
    rw [norm_prod]
    calc
      ∏ ε : Fin M → Bool,
          ‖parityConj (cubeWeight ε)
            (d (composeShifts (fun r => α.act (R r)) (fun r => if ε r then v r else 0) x))‖
        ≤ ∏ _ε : Fin M → Bool, max C 0 := by
          gcongr with ε _
          rw [parityConj_norm]
          exact hd_bdd' _
      _ = (max C 0) ^ (2 ^ M) := by
          simp [Fintype.card_fin]
  have hDstar_ce : μ[Dstar | ℱ.F (pStar - 1)] =ᵐ[μ] 0 := by
    have hF_eq : ℱ.F (pStar - 1) = MeasurableSpace.comap (α.act (g εStar)) (ℱ.F (m₀ - 1)) := by
      rw [ℱ.covariant (g εStar) (m₀ - 1)]
      congr 1
      dsimp only [pStar]
      ring
    rw [hF_eq]
    have hcomp_int : Integrable (d ∘ α.act (g εStar)) μ :=
      ((α.mp (g εStar)).integrable_comp_emb (α.act (g εStar)).measurableEmbedding).mpr hd_int
    have h1 := condExp_parityConj (m := MeasurableSpace.comap (α.act (g εStar)) (ℱ.F (m₀ - 1)))
      (cubeWeight εStar) hcomp_int
    have h2 := condExp_comp_measurePreserving_complex (α.mp (g εStar)) (ℱ.F_le (m₀ - 1)) hd_int
    have h3 : (μ[d | ℱ.F (m₀ - 1)]) ∘ α.act (g εStar) =ᵐ[μ] fun _ => (0 : ℂ) := by
      have hqmp := (α.mp (g εStar)).quasiMeasurePreserving
      simpa [Function.comp_def] using hqmp.ae_eq_comp hd_ce
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    change (μ[fun y => parityConj (cubeWeight εStar) ((d ∘ α.act (g εStar)) y) |
      MeasurableSpace.comap (α.act (g εStar)) (ℱ.F (m₀ - 1))]) x = 0
    rw [hx1, hx2, hx3]
    exact parityConj_zero (cubeWeight εStar)
  have hpull : μ[fun x => Prest x * Dstar x | ℱ.F (pStar - 1)] =ᵐ[μ]
      fun x => Prest x * (μ[Dstar | ℱ.F (pStar - 1)]) x :=
    condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hPrest_sm hprod_int hDstar_int
  have hce_zero : μ[fun x => Prest x * Dstar x | ℱ.F (pStar - 1)] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hDstar_ce] with x hx1 hx2
    rw [hx1, hx2]
    simp
  calc
    ∫ x, iterMapMulDiff (fun r => α.act (R r)) v d x ∂μ
        = ∫ x, Prest x * Dstar x ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x => hiter_eq x)
    _ = ∫ x, (μ[fun x => Prest x * Dstar x | ℱ.F (pStar - 1)]) x ∂μ :=
          (integral_condExp (ℱ.F_le (pStar - 1))).symm
    _ = ∫ _x, (0 : ℂ) ∂μ := integral_congr_ae hce_zero
    _ = 0 := integral_zero _ _

/-! ### 4. Combinatorial zero-tuple bound and Theorem 2(a) quantitative decay -/

/-- If `0 ≤ F v ≤ 1` on `(-N, N)^M` and `F v = 0` whenever all entries of `v` are nonzero,
then `∑ v, F v ≤ M * (2 * N)^(M - 1)`. -/
lemma sum_norm_le_of_vanish_nonzero {M N : ℕ} (hN : 1 ≤ N)
    (F : (Fin M → Finset.Ioo (-(N : ℤ)) (N : ℤ)) → ℝ)
    (hF_nn : ∀ v, 0 ≤ F v)
    (hF_le : ∀ v, F v ≤ 1)
    (hF_zero : ∀ v, (∀ r, (v r).1 ≠ 0) → F v = 0) :
    ∑ v : Fin M → Finset.Ioo (-(N : ℤ)) (N : ℤ), F v ≤
      (M : ℝ) * (2 * (N : ℝ)) ^ (M - 1) := by
  classical
  cases M with
  | zero =>
    have h0 : ∀ v : Fin 0 → Finset.Ioo (-(N : ℤ)) (N : ℤ), F v = 0 :=
      fun v => hF_zero v (fun r => Fin.elim0 r)
    simp [h0]
  | succ m =>
    let S : Finset (Fin (m + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) :=
      Finset.univ.filter fun v => ∃ r : Fin (m + 1), (v r).1 = 0
    have hsum_eq :
        ∑ v : Fin (m + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), F v = ∑ v ∈ S, F v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hv
      exact hF_zero v hv
    have hS_sub : S ⊆ Finset.univ.biUnion fun r : Fin (m + 1) =>
        Finset.univ.filter fun v : Fin (m + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ) => (v r).1 = 0 := by
      intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨r, hr⟩
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, by simp [hr]⟩
    have hslice_card : ∀ r : Fin (m + 1),
        (Finset.univ.filter
          fun v : Fin (m + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ) => (v r).1 = 0).card =
        (Finset.Ioo (-(N : ℤ)) (N : ℤ)).card ^ m := by
      intro r
      have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Ioo]; omega
      let e : ({ j : Fin (m + 1) // j ≠ r } → Finset.Ioo (-(N : ℤ)) (N : ℤ)) →
          (Fin (m + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) :=
        fun w j => if hj : j = r then ⟨0, h0mem⟩ else w ⟨j, hj⟩
      have he_inj : Function.Injective e := by
        intro w₁ w₂ heq
        funext ⟨j, hj⟩
        have := congrFun heq j
        simpa [e, hj] using this
      have hEq : (Finset.univ.filter
            fun v : Fin (m + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ) => (v r).1 = 0) =
          Finset.univ.image e := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hvr
          refine ⟨fun j => v j.1, ?_⟩
          funext j
          by_cases hj : j = r
          · subst hj; ext; simp [e, hvr]
          · simp [e, hj]
        · rintro ⟨w, rfl⟩
          simp [e]
      rw [hEq, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_coe]
      have hcard_sub : Fintype.card { j : Fin (m + 1) // j ≠ r } = m := by
        simp [Fintype.card_subtype_compl]
      rw [hcard_sub]
    have hcard_le : (S.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (2 * (N : ℝ)) ^ m := by
      have h1 : S.card ≤ ∑ r : Fin (m + 1),
          (Finset.univ.filter
            fun v : Fin (m + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ) => (v r).1 = 0).card :=
        le_trans (Finset.card_le_card hS_sub) Finset.card_biUnion_le
      simp_rw [hslice_card] at h1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      calc
        (S.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ^ m := by
          exact_mod_cast h1
        _ ≤ ((m + 1 : ℕ) : ℝ) * (2 * (N : ℝ)) ^ m := by
          gcongr
          exact card_Ioo_neg_self_le N
    rw [hsum_eq]
    calc
      ∑ v ∈ S, F v ≤ ∑ _v ∈ S, (1 : ℝ) := Finset.sum_le_sum fun v _ => hF_le v
      _ = (S.card : ℝ) := by simp
      _ ≤ ((m + 1 : ℕ) : ℝ) * (2 * (N : ℝ)) ^ m := hcard_le

/-- Explicit constant `C_{k, d₀}` in Theorem 2(a) (`L^2` bound for `k + 1` maps). -/
noncomputable def thm2L2Const (k d₀ : ℕ) : ℝ :=
  ((d₀ : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) ^
    ((1 : ℝ) / (2 ^ k : ℝ))

/-- Explicit constant `C_{k, s, d₀}` in Theorem 2(a) (`U^{s+1}` bound for `k + 1` maps). -/
noncomputable def thm2GowersConst (k s d₀ : ℕ) : ℝ :=
  ((d₀ : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s * ((s + (k + 1) : ℕ) : ℝ) *
    (2 : ℝ) ^ (s + k)) ^ ((1 : ℝ) / (2 ^ k : ℝ))

lemma le_rpow_of_pow_le_div {k N : ℕ} (hN : 1 ≤ N) {I A : ℝ}
    (hI : 0 ≤ I) (hA : 0 ≤ A) (hbound : I ^ (2 ^ k) ≤ A / (N : ℝ)) :
    I ≤ A ^ ((1 : ℝ) / (2 ^ k : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 : (I ^ (2 ^ k)) ^ ((1 : ℝ) / (2 ^ k : ℝ)) ≤
      (A / (N : ℝ)) ^ ((1 : ℝ) / (2 ^ k : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hI _) hbound (by positivity)
  have hLHS : (I ^ (2 ^ k)) ^ ((1 : ℝ) / (2 ^ k : ℝ)) = I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hI]
    have hexp : ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ k : ℝ)) = 1 := by
      push_cast; field_simp
    rw [hexp, Real.rpow_one]
  have hRHS : (A / (N : ℝ)) ^ ((1 : ℝ) / (2 ^ k : ℝ)) =
      A ^ ((1 : ℝ) / (2 ^ k : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ))) := by
    rw [div_eq_mul_inv, Real.mul_rpow hA (inv_nonneg.mpr hNpos.le),
      Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le]
    congr 2
    rw [zpow_neg, zpow_natCast, one_div]
  rw [hLHS, hRHS] at h1
  exact h1

/-- **Theorem 2(a) — Untwisted quantitative decay for martingale differences**:
for a `1`-bounded `φ`-martingale difference `d` at slot `l` and `1`-bounded `f_m`, both the
uniform `L^2` multiple-average norm and the expected `U^{s+1}` Gowers power decay at rate
`N^{-2^{-k}}` (where `k + 1` is the number of maps). -/
theorem theorem2a_martingale_decay_untwisted
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
    (φ : GroupHomZ G) (hφ : IsLTransverse T l φ)
    (ℱ : CovariantFiltration α φ) {m₀ : ℤ}
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    (hd : IsMartingaleDiff ℱ m₀ (f l))
    {N : ℕ} (hN : 1 ≤ N) :
    (∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
      ∫ x, ‖multAvg w (prodSeq (fun m => α.act (T m)) f x) N‖ ^ 2 ∂μ ≤
        thm2L2Const k 1 * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) ∧
    (∀ s : ℕ, 1 ≤ s →
      ∫ x, (gowersNorm (s + 1) N
          (truncSeq N (prodSeq (fun m => α.act (T m)) f x))) ^ (2 ^ (s + 1)) ∂μ ≤
        thm2GowersConst k s 1 * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) := by
  let sys := α.toCommutingMPS T
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro w hw
    have h1a := theorem1a_l2 sys l f hf_meas hf_bdd hN w hw
    have hsum := sum_norm_le_of_vanish_nonzero hN
      (fun u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ) =>
        ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖)
      (fun _ => norm_nonneg _)
      (fun u => by
        refine le_trans (norm_integral_le_integral_norm _) ?_
        calc
          ∫ x, ‖iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x‖ ∂μ
            ≤ ∫ _x, (1 : ℝ) ∂μ :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const 1)
                (ae_of_all _ fun x => norm_iterMapMulDiff_le _ _ (hf_bdd l) x)
          _ = 1 := by simp)
      (fun u hu => by
        have hS : slotDirections sys.T l = fun r => α.act (slotGroupElems T l r) := by
          ext r x
          exact congrArg (fun e : X ≃ᵐ X => e x) (slotDirections_abelian α T l r)
        rw [hS, martingale_cube_integral_eq_zero α φ ℱ hd (slotGroupElems T l)
          (hφ.phi_slotGroupElems_ne_zero) (fun r => (u r).1) hu, norm_zero])
    have hbound :
        (∫ x, ‖multAvg w (prodSeq sys.T f x) N‖ ^ 2 ∂μ) ^ (2 ^ k) ≤
          (((1 : ℕ) : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) /
            (N : ℝ) := by
      calc
        (∫ x, ‖multAvg w (prodSeq sys.T f x) N‖ ^ 2 ∂μ) ^ (2 ^ k)
          ≤ (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
              (((k + 1 : ℕ) : ℝ) * (2 * (N : ℝ)) ^ k) :=
            le_trans h1a (mul_le_mul_of_nonneg_left hsum (by unfold Bconst; positivity))
        _ = (((1 : ℕ) : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) /
              (N : ℝ) := by
            rw [Nat.cast_one, one_pow, one_mul, mul_pow, pow_succ]
            field_simp [hNpos.ne']
    unfold thm2L2Const
    exact le_rpow_of_pow_le_div hN
      (integral_nonneg fun _ => sq_nonneg _)
      (by unfold Bconst; positivity) hbound
  · intro s hs
    have h1a := theorem1a_gowers sys l f hf_meas hf_bdd hN hs
    have heq_pow :
        ∫ x, (gowersNorm (s + 1) N (truncSeq N (prodSeq (fun m => α.act (T m)) f x))) ^ (2 ^ (s + 1)) ∂μ =
        ∫ x, (gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x))).re ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact gowersNorm_pow_eq_re hN (by omega) (IsSupportedOnIcc.truncSeq N _)
    rw [heq_pow]
    let e : (Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) ×
        (Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ)) ≃
        (Fin ((s + 1) + k) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) :=
      { toFun := fun p => Fin.append p.1 p.2
        invFun := fun v => (fun j => v (Fin.castAdd k j), fun m => v (Fin.natAdd (s + 1) m))
        left_inv := fun ⟨h, u⟩ => by
          refine Prod.ext ?_ ?_ <;> funext i <;> simp [Fin.append_left, Fin.append_right]
        right_inv := fun v => by
          funext i
          refine Fin.addCases ?_ ?_ i <;> simp [Fin.append_left, Fin.append_right] }
    let Rdir : Fin ((s + 1) + k) → G :=
      Fin.append (fun _ : Fin (s + 1) => slotGroupElems T l 0)
        (fun m : Fin k => slotGroupElems T l m.succ)
    have hRdir : ∀ r, φ (Rdir r) ≠ 0 := fun r => by
      refine Fin.addCases ?_ ?_ r
      · intro j; simpa [Rdir, Fin.append_left] using hφ.phi_slotGroupElems_ne_zero 0
      · intro m; simpa [Rdir, Fin.append_right] using hφ.phi_slotGroupElems_ne_zero m.succ
    have hSdir :
        Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
          (fun m : Fin k => slotDirections sys.T l m.succ) =
        fun r => α.act (Rdir r) := by
      funext r
      refine Fin.addCases ?_ ?_ r
      · intro j
        simp only [Rdir, Fin.append_left]
        exact slotDirections_abelian α T l 0
      · intro m
        simp only [Rdir, Fin.append_right]
        exact slotDirections_abelian α T l m.succ
    have hsum_reindex :
        (∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ‖∫ x, iterMapMulDiff
              (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                (fun m : Fin k => slotDirections sys.T l m.succ))
              (Fin.append (fun j => (h j).1) (fun m => (u m).1))
              (f l) x ∂μ‖) =
        ∑ v : Fin ((s + 1) + k) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ x, iterMapMulDiff (fun r => α.act (Rdir r)) (fun r => (v r).1) (f l) x ∂μ‖ := by
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hSdir]
      have hv : (fun r : Fin ((s + 1) + k) => (e p r).1) =
          Fin.append (fun j => (p.1 j).1) (fun m => (p.2 m).1) := by
        funext r
        refine Fin.addCases ?_ ?_ r <;> simp [e, Fin.append_left, Fin.append_right]
      rw [hv]
    have hsum_le :
        (∑ v : Fin ((s + 1) + k) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ x, iterMapMulDiff (fun r => α.act (Rdir r)) (fun r => (v r).1) (f l) x ∂μ‖) ≤
        (((s + 1) + k : ℕ) : ℝ) * (2 * (N : ℝ)) ^ (((s + 1) + k) - 1) :=
      sum_norm_le_of_vanish_nonzero hN _ (fun _ => norm_nonneg _)
        (fun v => by
          refine le_trans (norm_integral_le_integral_norm _) ?_
          calc
            ∫ x, ‖iterMapMulDiff (fun r => α.act (Rdir r)) (fun r => (v r).1) (f l) x‖ ∂μ
              ≤ ∫ _x, (1 : ℝ) ∂μ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const 1)
                  (ae_of_all _ fun x => norm_iterMapMulDiff_le _ _ (hf_bdd l) x)
            _ = 1 := by simp)
        (fun v hv => by
          rw [martingale_cube_integral_eq_zero α φ ℱ hd Rdir hRdir (fun r => (v r).1) hv,
            norm_zero])
    rw [hsum_reindex] at h1a
    have hD_nn : 0 ≤ Dconst (k + 1) s := by
      unfold Dconst Bconst
      split_ifs <;> positivity
    have hbound :
        (∫ x, (gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x))).re ∂μ) ^ (2 ^ k) ≤
          (((1 : ℕ) : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s * ((s + (k + 1) : ℕ) : ℝ) *
            (2 : ℝ) ^ (s + k)) / (N : ℝ) := by
      have hsum_le' :
          (∑ v : Fin ((s + 1) + k) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ‖∫ x, iterMapMulDiff (fun r => α.act (Rdir r)) (fun r => (v r).1) (f l) x ∂μ‖) ≤
          ((s + (k + 1) : ℕ) : ℝ) * (2 * (N : ℝ)) ^ (s + k) := by
        refine le_trans hsum_le (le_of_eq ?_)
        congr 1
        · exact_mod_cast (show (s + 1) + k = s + (k + 1) by omega)
        · congr 1; omega
      calc
        (∫ x, (gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x))).re ∂μ) ^ (2 ^ k)
          ≤ (Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
              (((s + (k + 1) : ℕ) : ℝ) * (2 * (N : ℝ)) ^ (s + k)) :=
            le_trans h1a (mul_le_mul_of_nonneg_left hsum_le' (by positivity))
        _ = (((1 : ℕ) : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s * ((s + (k + 1) : ℕ) : ℝ) *
              (2 : ℝ) ^ (s + k)) / (N : ℝ) := by
            rw [Nat.cast_one, one_pow, one_mul, mul_pow,
              show s + (k + 1) = (s + k) + 1 by omega, pow_succ]
            field_simp [hNpos.ne']
    unfold thm2GowersConst
    exact le_rpow_of_pow_le_div hN
      (integral_nonneg fun x => lemma7a_re_nonneg hN (by omega) (IsSupportedOnIcc.truncSeq N _))
      (by positivity) hbound

/-- **Theorem 2(a) — One-ratio unitary-cocycle twisted quantitative decay for martingale
differences**. -/
theorem theorem2a_martingale_decay_twisted
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k d₀ : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (φ : GroupHomZ G) (hφ : IsLTransverse T l φ)
    (ℱ : CovariantFiltration α φ) {m₀ : ℤ}
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A)
    (a b : Fin d₀)
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    (hd : IsMartingaleDiff ℱ m₀ (f l))
    {N : ℕ} (hN : 1 ≤ N) :
    (∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
      ∫ x, ‖multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N‖ ^ 2 ∂μ ≤
        thm2L2Const k d₀ * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) ∧
    (∀ s : ℕ, 1 ≤ s →
      ∫ x, (gowersNorm (s + 1) N
          (truncSeq N (twistedProdSeq (fun m => α.act (T m)) i j A a b f x))) ^ (2 ^ (s + 1)) ∂μ ≤
        thm2GowersConst k s d₀ * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) := by
  let sys := α.toCommutingMPS T
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro w hw
    have h1b := theorem1b_cocycle_l2 sys l i j hij hil hjl A hA a b f hf_meas hf_bdd hN w hw
    have hsum := sum_norm_le_of_vanish_nonzero hN
      (fun u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ) =>
        ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖)
      (fun _ => norm_nonneg _)
      (fun u => by
        refine le_trans (norm_integral_le_integral_norm _) ?_
        calc
          ∫ x, ‖iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x‖ ∂μ
            ≤ ∫ _x, (1 : ℝ) ∂μ :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const 1)
                (ae_of_all _ fun x => norm_iterMapMulDiff_le _ _ (hf_bdd l) x)
          _ = 1 := by simp)
      (fun u hu => by
        have hS : slotDirections sys.T l = fun r => α.act (slotGroupElems T l r) := by
          ext r x
          exact congrArg (fun e : X ≃ᵐ X => e x) (slotDirections_abelian α T l r)
        rw [hS, martingale_cube_integral_eq_zero α φ ℱ hd (slotGroupElems T l)
          (hφ.phi_slotGroupElems_ne_zero) (fun r => (u r).1) hu, norm_zero])
    have hbound :
        (∫ x, ‖multAvg w (twistedProdSeq sys.T i j A a b f x) N‖ ^ 2 ∂μ) ^ (2 ^ k) ≤
          ((d₀ : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) /
            (N : ℝ) := by
      calc
        (∫ x, ‖multAvg w (twistedProdSeq sys.T i j A a b f x) N‖ ^ 2 ∂μ) ^ (2 ^ k)
          ≤ ((d₀ : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
              (((k + 1 : ℕ) : ℝ) * (2 * (N : ℝ)) ^ k) :=
            le_trans h1b (mul_le_mul_of_nonneg_left hsum (by unfold Bconst; positivity))
        _ = ((d₀ : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) /
              (N : ℝ) := by
            rw [mul_pow, pow_succ]
            field_simp [hNpos.ne']
            ring
    unfold thm2L2Const
    exact le_rpow_of_pow_le_div hN
      (integral_nonneg fun _ => sq_nonneg _)
      (by unfold Bconst; positivity) hbound
  · intro s hs
    have h1b := theorem1b_cocycle_gowers_of_triangle sys l i j hij hil hjl A hA a b f
      hf_meas hf_bdd hN hs
      (fun g hg => lemma7a_re_nonneg hN (by omega) hg)
      (fun g₁ g₂ hg₁ hg₂ => lemma7a_triangle hN (by omega) hg₁ hg₂)
    have heq_pow :
        ∫ x, (gowersNorm (s + 1) N
            (truncSeq N (twistedProdSeq (fun m => α.act (T m)) i j A a b f x))) ^ (2 ^ (s + 1)) ∂μ =
        ∫ x, (gowersPow (s + 1) N
            (truncSeq N (twistedProdSeq sys.T i j A a b f x))).re ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact gowersNorm_pow_eq_re hN (by omega) (IsSupportedOnIcc.truncSeq N _)
    rw [heq_pow]
    let e : (Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) ×
        (Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ)) ≃
        (Fin ((s + 1) + k) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) :=
      { toFun := fun p => Fin.append p.1 p.2
        invFun := fun v => (fun j => v (Fin.castAdd k j), fun m => v (Fin.natAdd (s + 1) m))
        left_inv := fun ⟨h, u⟩ => by
          refine Prod.ext ?_ ?_ <;> funext i <;> simp [Fin.append_left, Fin.append_right]
        right_inv := fun v => by
          funext i
          refine Fin.addCases ?_ ?_ i <;> simp [Fin.append_left, Fin.append_right] }
    let Rdir : Fin ((s + 1) + k) → G :=
      Fin.append (fun _ : Fin (s + 1) => slotGroupElems T l 0)
        (fun m : Fin k => slotGroupElems T l m.succ)
    have hRdir : ∀ r, φ (Rdir r) ≠ 0 := fun r => by
      refine Fin.addCases ?_ ?_ r
      · intro j; simpa [Rdir, Fin.append_left] using hφ.phi_slotGroupElems_ne_zero 0
      · intro m; simpa [Rdir, Fin.append_right] using hφ.phi_slotGroupElems_ne_zero m.succ
    have hSdir :
        Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
          (fun m : Fin k => slotDirections sys.T l m.succ) =
        fun r => α.act (Rdir r) := by
      funext r
      refine Fin.addCases ?_ ?_ r
      · intro j
        simp only [Rdir, Fin.append_left]
        exact slotDirections_abelian α T l 0
      · intro m
        simp only [Rdir, Fin.append_right]
        exact slotDirections_abelian α T l m.succ
    have hsum_reindex :
        (∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ‖∫ x, iterMapMulDiff
              (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                (fun m : Fin k => slotDirections sys.T l m.succ))
              (Fin.append (fun j => (h j).1) (fun m => (u m).1))
              (f l) x ∂μ‖) =
        ∑ v : Fin ((s + 1) + k) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ x, iterMapMulDiff (fun r => α.act (Rdir r)) (fun r => (v r).1) (f l) x ∂μ‖ := by
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hSdir]
      have hv : (fun r : Fin ((s + 1) + k) => (e p r).1) =
          Fin.append (fun j => (p.1 j).1) (fun m => (p.2 m).1) := by
        funext r
        refine Fin.addCases ?_ ?_ r <;> simp [e, Fin.append_left, Fin.append_right]
      rw [hv]
    have hsum_le :
        (∑ v : Fin ((s + 1) + k) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ x, iterMapMulDiff (fun r => α.act (Rdir r)) (fun r => (v r).1) (f l) x ∂μ‖) ≤
        (((s + 1) + k : ℕ) : ℝ) * (2 * (N : ℝ)) ^ (((s + 1) + k) - 1) :=
      sum_norm_le_of_vanish_nonzero hN _ (fun _ => norm_nonneg _)
        (fun v => by
          refine le_trans (norm_integral_le_integral_norm _) ?_
          calc
            ∫ x, ‖iterMapMulDiff (fun r => α.act (Rdir r)) (fun r => (v r).1) (f l) x‖ ∂μ
              ≤ ∫ _x, (1 : ℝ) ∂μ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const 1)
                  (ae_of_all _ fun x => norm_iterMapMulDiff_le _ _ (hf_bdd l) x)
            _ = 1 := by simp)
        (fun v hv => by
          rw [martingale_cube_integral_eq_zero α φ ℱ hd Rdir hRdir (fun r => (v r).1) hv,
            norm_zero])
    rw [hsum_reindex] at h1b
    have hD_nn : 0 ≤ Dconst (k + 1) s := by
      unfold Dconst Bconst
      split_ifs <;> positivity
    have hbound :
        (∫ x, (gowersPow (s + 1) N
            (truncSeq N (twistedProdSeq sys.T i j A a b f x))).re ∂μ) ^ (2 ^ k) ≤
          ((d₀ : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s * ((s + (k + 1) : ℕ) : ℝ) *
            (2 : ℝ) ^ (s + k)) / (N : ℝ) := by
      have hsum_le' :
          (∑ v : Fin ((s + 1) + k) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ‖∫ x, iterMapMulDiff (fun r => α.act (Rdir r)) (fun r => (v r).1) (f l) x ∂μ‖) ≤
          ((s + (k + 1) : ℕ) : ℝ) * (2 * (N : ℝ)) ^ (s + k) := by
        refine le_trans hsum_le (le_of_eq ?_)
        congr 1
        · exact_mod_cast (show (s + 1) + k = s + (k + 1) by omega)
        · congr 1; omega
      calc
        (∫ x, (gowersPow (s + 1) N
            (truncSeq N (twistedProdSeq sys.T i j A a b f x))).re ∂μ) ^ (2 ^ k)
          ≤ ((d₀ : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
              (((s + (k + 1) : ℕ) : ℝ) * (2 * (N : ℝ)) ^ (s + k)) :=
            le_trans h1b (mul_le_mul_of_nonneg_left hsum_le' (by positivity))
        _ = ((d₀ : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s * ((s + (k + 1) : ℕ) : ℝ) *
              (2 : ℝ) ^ (s + k)) / (N : ℝ) := by
            rw [mul_pow, show s + (k + 1) = (s + k) + 1 by omega, pow_succ]
            field_simp [hNpos.ne']
            ring
    unfold thm2GowersConst
    exact le_rpow_of_pow_le_div hN
      (integral_nonneg fun x => lemma7a_re_nonneg hN (by omega) (IsSupportedOnIcc.truncSeq N _))
      (by positivity) hbound

/-! ### 5. Simultaneous Gowers + nilsequence predicate, linearity, and `L^1`-transfer -/

/-- Simultaneous vanishing of all `U^{s+1}` Gowers norms (`s ≥ 1`) and all nilsequence-weighted
averages for a sequence `a : ℤ → ℂ`. -/
def VanishesGowersAndNil (a : ℤ → ℂ) : Prop :=
  (∀ s : ℕ, 1 ≤ s →
    Tendsto (fun N : ℕ => gowersNorm (s + 1) N (truncSeq N a)) atTop (nhds 0)) ∧
  (∀ w : ℤ → ℂ, IsNilsequence w →
    Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) a N) atTop (nhds 0))

/-- Every basic `s`-step nilsequence is uniformly bounded on `ℤ`. -/
lemma IsBasicNilsequence.exists_bound {s : ℕ} {v : ℤ → ℂ} (hv : IsBasicNilsequence s v) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ n : ℤ, ‖v n‖ ≤ W := by
  rcases hv with ⟨_, M, F, hF⟩
  obtain ⟨W, hW⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
  refine ⟨max W 0, le_max_right W 0, fun n => ?_⟩
  rw [hF n]
  exact le_trans (hW _ (Set.mem_univ _)) (le_max_left W 0)

/-- Every nilsequence is uniformly bounded on `ℤ`. -/
lemma IsNilsequence.exists_bound {w : ℤ → ℂ} (hw : IsNilsequence w) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ n : ℤ, ‖w n‖ ≤ W := by
  rcases hw with ⟨s, _, hstep⟩
  obtain ⟨v, hv_basic, hv_close⟩ := hstep 1 zero_lt_one
  obtain ⟨W, hW0, hW⟩ := hv_basic.exists_bound
  refine ⟨W + 1, by linarith, fun n => ?_⟩
  have h1 := hv_close n
  have h2 := hW n
  calc
    ‖w n‖ = ‖(w n - v n) + v n‖ := by ring_nf
    _ ≤ ‖w n - v n‖ + ‖v n‖ := norm_add_le _ _
    _ ≤ 1 + W := add_le_add h1.le h2
    _ = W + 1 := by ring

lemma gowersNorm_const_mul {r N : ℕ} (c : ℂ) {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) :
    gowersNorm r N (fun n => c * a n) = ‖c‖ * gowersNorm r N a := by
  unfold gowersNorm
  split_ifs with h0 h1
  · simp
  · rw [← norm_mul]
    congr 1
    rw [← Finset.mul_sum]
    ring
  · push Not at h0
    have hN : 1 ≤ N := by omega
    have hr : 2 ≤ r := by omega
    have hca : IsSupportedOnIcc N (fun n => c * a n) := fun n hn => by simp [ha n hn]
    have hpow_eq :
        gowersPow r N (fun n => c * a n) = (((‖c‖ ^ (2 ^ r) : ℝ) : ℂ)) * gowersPow r N a := by
      simp only [gowersPow, gowersInner, h0.1, h0.2, h1, or_self, ↓reduceIte]
      have hterm : ∀ (n : ℤ) (h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ)),
          (∏ ε : Fin r → Bool,
            parityConj (cubeWeight ε) (c * a (n + cubeDot ε (fun j => (h j).1)))) =
          ((‖c‖ ^ (2 ^ r) : ℝ) : ℂ) *
            ∏ ε : Fin r → Bool,
              parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1))) := by
        intro n h
        simp_rw [parityConj_mul]
        rw [Finset.prod_mul_distrib]
        congr 1
        let k0 : Fin r := ⟨0, by omega⟩
        let E0 : Finset (Fin r → Bool) := Finset.univ.filter fun ε : Fin r → Bool => ε k0 = false
        let E1 : Finset (Fin r → Bool) := Finset.univ.filter fun ε : Fin r → Bool => ε k0 = true
        have hdisj : Disjoint E0 E1 := by
          rw [Finset.disjoint_left]
          intro ε h0' h1'
          simp only [E0, E1, Finset.mem_filter, Finset.mem_univ, true_and] at h0' h1'
          rw [h0'] at h1'; exact Bool.false_ne_true h1'
        have hunion : E0 ∪ E1 = Finset.univ := by
          ext ε; simp only [E0, E1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; cases ε k0 <;> simp
        rw [← hunion, Finset.prod_union hdisj]
        have hE1 :
            (∏ ε ∈ E1, parityConj (cubeWeight ε) c) =
              ∏ ε ∈ E0, starRingEnd ℂ (parityConj (cubeWeight ε) c) := by
          refine Finset.prod_bij (fun ε _ => Function.update ε k0 false) ?_ ?_ ?_ ?_
          · intro ε _; simp [E0]
          · intro ε₁ h₁ ε₂ h₂ heq
            simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            ext j
            by_cases hjk : j = k0
            · subst hjk; rw [h₁, h₂]
            · simpa [Function.update, hjk] using congrFun heq j
          · intro ε hε
            simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hε
            refine ⟨Function.update ε k0 true, by simp [E1], ?_⟩
            ext j; by_cases hjk : j = k0
            · subst hjk; simp [hε]
            · simp [Function.update, hjk]
          · intro ε hε
            simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and] at hε
            set ε' := Function.update ε k0 false
            have hε'k : ε' k0 = false := by simp [ε']
            have hupd : Function.update ε' k0 true = ε := by
              ext j; by_cases hjk : j = k0
              · subst hjk; simp [hε]
              · simp [ε', Function.update, hjk]
            conv_lhs => rw [← hupd]
            rw [cubeWeight_update_true ε' k0 hε'k, parityConj_succ]
        rw [hE1, ← Finset.prod_mul_distrib]
        have hpair : ∀ ε ∈ E0,
            parityConj (cubeWeight ε) c * starRingEnd ℂ (parityConj (cubeWeight ε) c) =
              ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          intro ε _
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, parityConj_norm]
        rw [Finset.prod_congr rfl hpair, Finset.prod_const]
        have hcardE0 : E0.card = 2 ^ (r - 1) := by
          have hcardE1 : E1.card = E0.card := by
            refine Finset.card_bij (fun ε _ => Function.update ε k0 false) ?_ ?_ ?_
            · intro ε _; simp [E0]
            · intro ε₁ h₁ ε₂ h₂ heq
              simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
              ext j; by_cases hjk : j = k0
              · subst hjk; rw [h₁, h₂]
              · simpa [Function.update, hjk] using congrFun heq j
            · intro ε hε
              simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hε
              refine ⟨Function.update ε k0 true, by simp [E1], ?_⟩
              ext j; by_cases hjk : j = k0
              · subst hjk; simp [hε]
              · simp [Function.update, hjk]
          have htot : E0.card + E1.card = 2 ^ r := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
          omega
        rw [hcardE0, ← Complex.ofReal_pow, ← pow_mul]
        congr 2
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    rw [hpow_eq, Complex.re_ofReal_mul,
      Real.mul_rpow (pow_nonneg (norm_nonneg c) _) (lemma7a_re_nonneg hN hr ha)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c)]
    have hexp : ((2 ^ r : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ r : ℝ)) = 1 := by
      push_cast; field_simp
    rw [hexp, Real.rpow_one]

lemma multAvg_zero (w : ℕ → ℂ) (N : ℕ) : multAvg w (0 : ℤ → ℂ) N = 0 := by
  unfold multAvg; split_ifs <;> simp

lemma multAvg_add (w : ℕ → ℂ) (a b : ℤ → ℂ) (N : ℕ) :
    multAvg w (a + b) N = multAvg w a N + multAvg w b N := by
  unfold multAvg
  split_ifs with hN
  · simp
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma multAvg_const_mul (w : ℕ → ℂ) (c : ℂ) (a : ℤ → ℂ) (N : ℕ) :
    multAvg w (fun n => c * a n) N = c * multAvg w a N := by
  unfold multAvg
  split_ifs with hN
  · simp
  · have hsum :
        ∑ n ∈ Finset.Icc 1 N, w n * (c * a (n : ℤ)) =
        c * ∑ n ∈ Finset.Icc 1 N, w n * a (n : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsum]; ring

lemma multAvg_finset_sum {ι : Type*} (w : ℕ → ℂ) (S : Finset ι) (a : ι → ℤ → ℂ) (N : ℕ) :
    multAvg w (fun n => ∑ t ∈ S, a t n) N = ∑ t ∈ S, multAvg w (a t) N := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using multAvg_zero w N
  | @insert i S hi ih =>
    have hfun : (fun n => ∑ t ∈ insert i S, a t n) = a i + (fun n => ∑ t ∈ S, a t n) := by
      ext n; exact Finset.sum_insert hi
    rw [hfun, multAvg_add, Finset.sum_insert hi, ih]

lemma VanishesGowersAndNil.zero : VanishesGowersAndNil (0 : ℤ → ℂ) := by
  refine ⟨fun s _ => ?_, fun w _ => ?_⟩
  · have h0 : (fun N : ℕ => gowersNorm (s + 1) N (truncSeq N (0 : ℤ → ℂ))) = fun _ => 0 := by
      ext N
      have ht : truncSeq N (0 : ℤ → ℂ) = 0 := by ext n; unfold truncSeq; split_ifs <;> rfl
      rw [ht, gowersNorm_zero]
    rw [h0]; exact tendsto_const_nhds
  · simp_rw [multAvg_zero]; exact tendsto_const_nhds

lemma VanishesGowersAndNil.add {a b : ℤ → ℂ}
    (ha : VanishesGowersAndNil a) (hb : VanishesGowersAndNil b) :
    VanishesGowersAndNil (a + b) := by
  refine ⟨fun s hs => ?_, fun w hw => ?_⟩
  · refine squeeze_zero_norm' ?_ (by simpa using (ha.1 s hs).add (hb.1 s hs))
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _))]
    have ht : truncSeq N (a + b) = truncSeq N a + truncSeq N b := by
      ext n; simp only [truncSeq, Pi.add_apply]; split_ifs <;> simp
    rw [ht]
    exact lemma7a_triangle hN (by omega) (IsSupportedOnIcc.truncSeq N a)
      (IsSupportedOnIcc.truncSeq N b)
  · simp_rw [multAvg_add]
    simpa using (ha.2 w hw).add (hb.2 w hw)

lemma VanishesGowersAndNil.const_mul (c : ℂ) {a : ℤ → ℂ} (ha : VanishesGowersAndNil a) :
    VanishesGowersAndNil (fun n => c * a n) := by
  refine ⟨fun s hs => ?_, fun w hw => ?_⟩
  · have hEq : (fun N : ℕ => gowersNorm (s + 1) N (truncSeq N (fun n => c * a n))) =
        fun N => ‖c‖ * gowersNorm (s + 1) N (truncSeq N a) := by
      ext N
      have ht : truncSeq N (fun n => c * a n) = fun n => c * truncSeq N a n := by
        ext n; unfold truncSeq; split_ifs <;> simp
      rw [ht, gowersNorm_const_mul c (IsSupportedOnIcc.truncSeq N a)]
    rw [hEq]
    simpa using (ha.1 s hs).const_mul ‖c‖
  · simp_rw [multAvg_const_mul]
    simpa using (ha.2 w hw).const_mul c

lemma VanishesGowersAndNil.finset_sum {ι : Type*} (S : Finset ι) {a : ι → ℤ → ℂ}
    (ha : ∀ t ∈ S, VanishesGowersAndNil (a t)) :
    VanishesGowersAndNil (fun n => ∑ t ∈ S, a t n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using VanishesGowersAndNil.zero
  | @insert i S hi ih =>
    have hfun : (fun n => ∑ t ∈ insert i S, a t n) = a i + (fun n => ∑ t ∈ S, a t n) := by
      ext n; exact Finset.sum_insert hi
    rw [hfun]
    exact (ha i (Finset.mem_insert_self i S)).add
      (ih fun t ht => ha t (Finset.mem_insert_of_mem ht))

/-- Helper: `Tendsto` commutes with finite sums in any normed additive commutative group. -/
lemma tendsto_finset_sum_normed {ι E : Type*} [NormedAddCommGroup E] {S : Finset ι}
    {f : ι → ℕ → E} {a : ι → E} (hf : ∀ i ∈ S, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun N => ∑ i ∈ S, f i N) atTop (nhds (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **General `L^1`-approximation transfer lemma** (reusable across Theorem 2(b), Theorem 2(c),
Corollary 3, Theorem 5(a), and Theorem 6(a)):
if `‖g x n‖ ≤ M` for all `x, n`, and `‖g x n - g_seq j x n‖ ≤ e j (T_l^n x)` for all `n ≥ 1`
with `∑_j ∫ e j dμ < ∞`, then:
1. If each `g_seq j` satisfies `VanishesGowersAndNil` a.e., so does `g` (on a single conull set).
2. For every fixed bounded `w : ℕ → ℂ`, if each `g_seq j` has `multAvg w (g_seq j x) N → 0` a.e.,
   so does `g`.
Notice NO `L^∞` bound is assumed on `g_seq j`! -/
theorem l1_approx_transfer_gowers_and_nil
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T_l : X ≃ᵐ X} (hTl : MeasurePreserving T_l μ μ)
    {g : X → ℤ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x n, ‖g x n‖ ≤ M)
    {g_seq : ℕ → X → ℤ → ℂ}
    {e : ℕ → X → ℝ} (he_nonneg : ∀ j x, 0 ≤ e j x) (he_int : ∀ j, Integrable (e j) μ)
    (he_sum : Summable (fun j => ∫ x, e j x ∂μ))
    (hdom : ∀ j x, ∀ n : ℕ, 1 ≤ n →
      ‖g x (n : ℤ) - g_seq j x (n : ℤ)‖ ≤ e j (zpowMap T_l (n : ℤ) x)) :
    ((∀ j, ∀ᵐ x ∂μ, VanishesGowersAndNil (g_seq j x)) →
      ∀ᵐ x ∂μ, VanishesGowersAndNil (g x)) ∧
    (∀ (w : ℕ → ℂ), (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
      (∀ j, ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (g_seq j x) N) atTop (nhds 0)) →
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (g x) N) atTop (nhds 0)) := by
  have hbirk := ae_eventually_birkhoff_le hTl he_nonneg he_int he_sum
  have hl1_dom : ∀ j x (N : ℕ), 1 ≤ N →
      ((1 : ℝ) / (N : ℝ)) *
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖truncSeq N (g x) n - truncSeq N (g_seq j x) n‖ ≤
      ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N, e j (zpowMap T_l (n : ℤ) x) := by
    intro j x N hN
    gcongr
    have hsum_nat :
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖truncSeq N (g x) n - truncSeq N (g_seq j x) n‖ =
        ∑ n ∈ Finset.Icc (1 : ℕ) N, ‖g x (n : ℤ) - g_seq j x (n : ℤ)‖ := by
      refine Finset.sum_nbij' (fun n : ℤ => n.toNat) (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn; omega
      · intro n _; simp
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have hnat : ((n.toNat : ℕ) : ℤ) = n := by omega
        simp [truncSeq, hn.1, hn.2, hnat]
    rw [hsum_nat]
    exact Finset.sum_le_sum fun n hn => hdom j x n (Finset.mem_Icc.mp hn).1
  have havg_diff : ∀ (w : ℕ → ℂ) {W : ℝ} (_ : 0 ≤ W) (hw : ∀ n, ‖w n‖ ≤ W)
      (j : ℕ) (x : X) (N : ℕ), 1 ≤ N →
      ‖multAvg w (g x) N - multAvg w (g_seq j x) N‖ ≤
        W * (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N, e j (zpowMap T_l (n : ℤ) x)) := by
    intro w W hW hw j x N hN
    have hN0 : N ≠ 0 := by omega
    simp only [multAvg, hN0, ↓reduceIte]
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
    have hc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
    rw [hc]
    calc
      ((1 : ℝ) / (N : ℝ)) *
        ‖∑ n ∈ Finset.Icc 1 N, (w n * g x (n : ℤ) - w n * g_seq j x (n : ℤ))‖
        ≤ ((1 : ℝ) / (N : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N, ‖w n * g x (n : ℤ) - w n * g_seq j x (n : ℤ)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, W * e j (zpowMap T_l (n : ℤ) x) := by
          gcongr with n hn
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (hw n) (hdom j x n (Finset.mem_Icc.mp hn).1) (norm_nonneg _) hW
      _ = W * (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, e j (zpowMap T_l (n : ℤ) x)) := by
          rw [← Finset.mul_sum]; ring
  constructor
  · intro hseq
    filter_upwards [hbirk, ae_all_iff.mpr hseq] with x hx_birk hx_seq
    refine ⟨fun s hs => ?_, fun w hw => ?_⟩
    · -- Part (i): Gowers norms via `lemma7b_asym_l1`
      rw [Metric.tendsto_atTop]
      intro ε hε
      let q := s + 1
      let C₁ : ℝ := (2 : ℝ) ^ q * M ^ (2 ^ q - 1)
      let C₂ : ℝ := ((2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ)) * M) ^ (2 ^ q - 1)
      have hC1_nn : 0 ≤ C₁ := by positivity
      have hC2_nn : 0 ≤ C₂ := by positivity
      let δ : ℝ := (ε ^ (2 ^ q) / 2) / (C₁ + 1)
      have hδ : 0 < δ := by positivity
      obtain ⟨J, hJ⟩ := hx_birk δ hδ
      have hlim_J := Metric.tendsto_atTop.mp ((hx_seq J).1 s hs)
        ((ε ^ (2 ^ q) / 2) / (C₂ + 1)) (by positivity)
      obtain ⟨N₀, hN₀⟩ := hlim_J
      refine ⟨max N₀ 1, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
      have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
      have hasym := lemma7b_asym_l1 hN1 (by omega : 1 ≤ q)
        (IsSupportedOnIcc.truncSeq N (g x)) (IsSupportedOnIcc.truncSeq N (g_seq J x)) hM
        (fun n => by unfold truncSeq; split_ifs; exact hg_bdd x n; simp [hM])
      have hbd_a : gowersNorm q N (truncSeq N (g x)) ≤ (2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ)) * M :=
        lemma7b_bound hN1 (by omega) (IsSupportedOnIcc.truncSeq N _) hM
          (fun n => by unfold truncSeq; split_ifs; exact hg_bdd x n; simp [hM])
      have hpow_a : (gowersNorm q N (truncSeq N (g x))) ^ (2 ^ q - 1) ≤ C₂ :=
        pow_le_pow_left₀ (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _)) hbd_a _
      have hb_lt : gowersNorm q N (truncSeq N (g_seq J x)) < (ε ^ (2 ^ q) / 2) / (C₂ + 1) := by
        have := hN₀ N hNN0
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _))] at this
      have hterm1 :
          gowersNorm q N (truncSeq N (g_seq J x)) *
            (gowersNorm q N (truncSeq N (g x))) ^ (2 ^ q - 1) < ε ^ (2 ^ q) / 2 := by
        calc
          gowersNorm q N (truncSeq N (g_seq J x)) *
              (gowersNorm q N (truncSeq N (g x))) ^ (2 ^ q - 1)
            ≤ gowersNorm q N (truncSeq N (g_seq J x)) * C₂ :=
              mul_le_mul_of_nonneg_left hpow_a (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _))
          _ ≤ ((ε ^ (2 ^ q) / 2) / (C₂ + 1)) * C₂ :=
              mul_le_mul_of_nonneg_right hb_lt.le hC2_nn
          _ < ((ε ^ (2 ^ q) / 2) / (C₂ + 1)) * (C₂ + 1) := by
              gcongr; linarith
          _ = ε ^ (2 ^ q) / 2 := div_mul_cancel₀ _ (by linarith)
      have hterm2 :
          C₁ * (((1 : ℝ) / (N : ℝ)) *
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖truncSeq N (g x) n - truncSeq N (g_seq J x) n‖) < ε ^ (2 ^ q) / 2 := by
        have hle := le_trans (hl1_dom J x N hN1) (hJ J le_rfl N hN1)
        calc
          C₁ * (((1 : ℝ) / (N : ℝ)) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ‖truncSeq N (g x) n - truncSeq N (g_seq J x) n‖)
            ≤ C₁ * δ := mul_le_mul_of_nonneg_left hle hC1_nn
          _ < (C₁ + 1) * δ := by gcongr; linarith
          _ = ε ^ (2 ^ q) / 2 := mul_div_cancel₀ _ (by linarith)
      have hpow_lt : (gowersNorm q N (truncSeq N (g x))) ^ (2 ^ q) < ε ^ (2 ^ q) :=
        lt_of_le_of_lt hasym (by linarith)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq N _))]
      exact lt_of_pow_lt_pow_left₀ (2 ^ q) hε.le hpow_lt
    · -- Part (ii): Simultaneous nilsequences
      obtain ⟨W, hW0, hW⟩ := hw.exists_bound
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := (ε / 2) / (W + 1)
      obtain ⟨J, hJ⟩ := hx_birk δ (by positivity)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ((hx_seq J).2 w hw) (ε / 2) (by linarith)
      refine ⟨max N₀ 1, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
      have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
      have h1 := havg_diff (fun n => w (n : ℤ)) hW0 (fun n => hW (n : ℤ)) J x N hN1
      have h2 := hJ J le_rfl N hN1
      have h3 : ‖multAvg (fun n => w (n : ℤ)) (g_seq J x) N‖ < ε / 2 := by
        simpa [dist_zero_right] using hN₀ N hNN0
      have hdiff_lt : ‖multAvg (fun n => w (n : ℤ)) (g x) N -
          multAvg (fun n => w (n : ℤ)) (g_seq J x) N‖ < ε / 2 := by
        calc
          ‖multAvg (fun n => w (n : ℤ)) (g x) N - multAvg (fun n => w (n : ℤ)) (g_seq J x) N‖
            ≤ W * δ := le_trans h1 (mul_le_mul_of_nonneg_left h2 hW0)
          _ < (W + 1) * δ := by gcongr; linarith
          _ = ε / 2 := mul_div_cancel₀ _ (by linarith)
      rw [dist_zero_right]
      calc
        ‖multAvg (fun n => w (n : ℤ)) (g x) N‖
          = ‖(multAvg (fun n => w (n : ℤ)) (g x) N -
                multAvg (fun n => w (n : ℤ)) (g_seq J x) N) +
              multAvg (fun n => w (n : ℤ)) (g_seq J x) N‖ := by ring_nf
        _ ≤ ‖multAvg (fun n => w (n : ℤ)) (g x) N -
                multAvg (fun n => w (n : ℤ)) (g_seq J x) N‖ +
              ‖multAvg (fun n => w (n : ℤ)) (g_seq J x) N‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdiff_lt h3
        _ = ε := by ring
  · -- Fixed bounded weight `w : ℕ → ℂ`
    rintro w ⟨W₀, hW₀⟩ hseq
    set W := max W₀ 0
    have hW0 : 0 ≤ W := le_max_right W₀ 0
    have hW : ∀ n, ‖w n‖ ≤ W := fun n => le_trans (hW₀ n) (le_max_left W₀ 0)
    filter_upwards [hbirk, ae_all_iff.mpr hseq] with x hx_birk hx_seq
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := (ε / 2) / (W + 1)
    obtain ⟨J, hJ⟩ := hx_birk δ (by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hx_seq J) (ε / 2) (by linarith)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have h1 := havg_diff w hW0 hW J x N hN1
    have h2 := hJ J le_rfl N hN1
    have h3 : ‖multAvg w (g_seq J x) N‖ < ε / 2 := by
      simpa [dist_zero_right] using hN₀ N hNN0
    have hdiff_lt : ‖multAvg w (g x) N - multAvg w (g_seq J x) N‖ < ε / 2 := by
      calc
        ‖multAvg w (g x) N - multAvg w (g_seq J x) N‖
          ≤ W * δ := le_trans h1 (mul_le_mul_of_nonneg_left h2 hW0)
        _ < (W + 1) * δ := by gcongr; linarith
        _ = ε / 2 := mul_div_cancel₀ _ (by linarith)
    rw [dist_zero_right]
    calc
      ‖multAvg w (g x) N‖
        = ‖(multAvg w (g x) N - multAvg w (g_seq J x) N) + multAvg w (g_seq J x) N‖ := by ring_nf
      _ ≤ ‖multAvg w (g x) N - multAvg w (g_seq J x) N‖ + ‖multAvg w (g_seq J x) N‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff_lt h3
      _ = ε := by ring

lemma summable_lacunary_rpow_neg {η α : ℝ} (hη : 0 < η) (hα : 0 < α) :
    Summable (fun j : ℕ => ((Nat.floor ((1 + η) ^ j) : ℕ) : ℝ) ^ (-α)) := by
  have hratio_lt : (1 + η) ^ (-α) < 1 := by
    have h1 : (1 : ℝ) < 1 + η := by linarith
    have h2 : (1 : ℝ) < (1 + η) ^ α := Real.one_lt_rpow h1 hα
    rw [Real.rpow_neg (by linarith)]
    exact inv_lt_one_of_one_lt₀ h2
  have hgeom : Summable (fun j : ℕ => (2 : ℝ) ^ α * ((1 + η) ^ (-α)) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left _
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hgeom
  have h1 : (1 : ℝ) ≤ (1 + η) ^ j := one_le_pow₀ (by linarith)
  have hfl_ge1 : (1 : ℝ) ≤ (Nat.floor ((1 + η) ^ j) : ℝ) := by
    exact_mod_cast Nat.le_floor (by simpa using h1)
  have hfl_gt : (1 + η) ^ j / 2 ≤ (Nat.floor ((1 + η) ^ j) : ℝ) := by
    have := Nat.lt_floor_add_one ((1 + η) ^ j)
    linarith
  have hpos : (0 : ℝ) < (1 + η) ^ j / 2 := by positivity
  calc
    ((Nat.floor ((1 + η) ^ j) : ℕ) : ℝ) ^ (-α)
      ≤ ((1 + η) ^ j / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hpos hfl_gt (by linarith)
    _ = (2 : ℝ) ^ α * ((1 + η) ^ (-α)) ^ j := by
        rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv, mul_comm,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
          ← Real.rpow_natCast ((1 + η) ^ (-α)) j, ← Real.rpow_mul (by linarith),
          ← Real.rpow_natCast (1 + η) j, ← Real.rpow_mul (by linarith),
          mul_comm (j : ℝ) (-α), mul_comm]

/-! ### 6. Host–Kra criterion and Part (b) for a single martingale difference -/

/-- Deterministic Host–Kra reduction: if `a : ℤ → ℂ` is `1`-bounded and every positive-shift
`r`-fold correlation average tends to `0`, then `a` is orthogonal to every nilsequence. -/
lemma nilsequence_vanish_of_pos_corr_vanish (hHK : HostKraLocalCriterion)
    {a : ℤ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    (hpos : ∀ (r : ℕ), 2 ≤ r → ∀ h : Fin r → ℕ, (∀ t, 1 ≤ h t) →
      Tendsto (fun N : ℕ =>
        ((1 : ℂ) / (N : ℂ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), iterSeqMulDiff (fun t => (h t : ℤ)) a n)
        atTop (nhds 0)) :
    ∀ w : ℤ → ℂ, IsNilsequence w →
      Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) a N) atTop (nhds 0) := by
  rintro w ⟨s, hs⟩
  have hr : 2 ≤ s + 1 := by have := hs.1; omega
  have hcond : Tendsto (fun H : ℕ => limsup (fun N : ℕ => hkCorrAvg (s + 1) H N a) atTop)
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun H => ?_) ?_
      (show Tendsto (fun H : ℕ => ((s + 1 : ℕ) : ℝ) / (H : ℝ)) atTop (nhds 0) by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    · by_cases hH : 1 ≤ H
      · exact le_limsup_of_le
          ⟨1, eventually_map.mpr (eventually_atTop.mpr ⟨1, fun N hN => hkCorrAvg_le_one hH hN ha⟩)⟩
          (fun b hb => by
            obtain ⟨N, hN⟩ := hb.exists
            exact le_trans (hkCorrAvg_nonneg _ _ _ _) hN)
      · have hH0 : H = 0 := by omega
        subst hH0
        simp [hkCorrAvg]
    · filter_upwards [Filter.eventually_ge_atTop 1] with H hH
      have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
      let Spos : Finset (Fin (s + 1) → Fin H) :=
        Finset.univ.filter fun h => ∀ t, 1 ≤ (h t).1
      let Szero : Finset (Fin (s + 1) → Fin H) :=
        Finset.univ.filter fun h => ¬ ∀ t, 1 ≤ (h t).1
      have hcard_zero : (Szero.card : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * (H : ℝ) ^ s := by
        have hsub : Szero ⊆ Finset.univ.biUnion fun t : Fin (s + 1) =>
            Finset.univ.filter fun h : Fin (s + 1) → Fin H => (h t).1 = 0 := by
          intro h hh
          simp only [Szero, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hh
          rcases hh with ⟨t, ht⟩
          exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, by simp; omega⟩
        have hslice : ∀ t : Fin (s + 1),
            (Finset.univ.filter fun h : Fin (s + 1) → Fin H => (h t).1 = 0).card = H ^ s := by
          intro t
          let e : ({ j : Fin (s + 1) // j ≠ t } → Fin H) → (Fin (s + 1) → Fin H) :=
            fun u j => if hj : j = t then ⟨0, by omega⟩ else u ⟨j, hj⟩
          have he_inj : Function.Injective e := by
            intro u₁ u₂ heq
            funext ⟨j, hj⟩
            simpa [e, hj] using congrFun heq j
          have hEq : (Finset.univ.filter fun h : Fin (s + 1) → Fin H => (h t).1 = 0) =
              Finset.univ.image e := by
            ext h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hht
              refine ⟨fun j => h j.1, ?_⟩
              funext j; by_cases hj : j = t
              · subst hj; ext; simp [e, hht]
              · simp [e, hj]
            · rintro ⟨u, rfl⟩; simp [e]
          rw [hEq, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin]
          have hc : Fintype.card { j : Fin (s + 1) // j ≠ t } = s := by
            simp [Fintype.card_subtype_compl]
          rw [hc]
        have h1 := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        simp_rw [hslice] at h1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        exact_mod_cast h1
      let posPart : ℕ → ℝ := fun N =>
        ((1 : ℝ) / (H : ℝ) ^ (s + 1)) *
          ∑ h ∈ Spos,
            ‖((1 : ℂ) / (N : ℂ)) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                iterSeqMulDiff (fun t => ((h t).1 : ℤ)) a n‖
      have hpos_lim : Tendsto posPart atTop (nhds 0) := by
        have hsum_lim : Tendsto (fun N : ℕ =>
            ∑ h ∈ Spos,
              ‖((1 : ℂ) / (N : ℂ)) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  iterSeqMulDiff (fun t => ((h t).1 : ℤ)) a n‖) atTop (nhds 0) := by
          have : (0 : ℝ) = ∑ _h ∈ Spos, (0 : ℝ) := by simp
          rw [this]
          refine tendsto_finset_sum_normed fun h hh => ?_
          simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hh
          simpa using (hpos (s + 1) hr (fun t => (h t).1) hh).norm
        simpa [posPart] using hsum_lim.const_mul ((1 : ℝ) / (H : ℝ) ^ (s + 1))
      have hle_ev : ∀ᶠ N in atTop,
          hkCorrAvg (s + 1) H N a ≤ posPart N + ((s + 1 : ℕ) : ℝ) / (H : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        unfold hkCorrAvg
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : Fin (s + 1) → Fin H =>
          ∀ t, 1 ≤ (h t).1), mul_add]
        gcongr
        have hterm_le1 : ∀ h : Fin (s + 1) → Fin H,
            ‖((1 : ℂ) / (N : ℂ)) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                iterSeqMulDiff (fun t => ((h t).1 : ℤ)) a n‖ ≤ 1 := by
          intro h
          rw [norm_mul]
          have hc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
          rw [hc]
          calc
            ((1 : ℝ) / (N : ℝ)) *
              ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                iterSeqMulDiff (fun t => ((h t).1 : ℤ)) a n‖
              ≤ ((1 : ℝ) / (N : ℝ)) *
                  ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                    ‖iterSeqMulDiff (fun t => ((h t).1 : ℤ)) a n‖ := by
                gcongr; exact norm_sum_le _ _
            _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
                gcongr with n _
                unfold iterSeqMulDiff
                rw [norm_prod]
                calc
                  ∏ ε : Fin (s + 1) → Bool,
                      ‖parityConj (cubeWeight ε) (a (n + cubeDot ε (fun t => ((h t).1 : ℤ))))‖
                    ≤ ∏ _ε : Fin (s + 1) → Bool, (1 : ℝ) := by
                      gcongr with ε _; rw [parityConj_norm]; exact ha _
                  _ = 1 := by simp
            _ = 1 := by simp [hNpos.ne']
        calc
          ((1 : ℝ) / (H : ℝ) ^ (s + 1)) *
            ∑ h ∈ Szero,
              ‖((1 : ℂ) / (N : ℂ)) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  iterSeqMulDiff (fun t => ((h t).1 : ℤ)) a n‖
            ≤ ((1 : ℝ) / (H : ℝ) ^ (s + 1)) * ∑ _h ∈ Szero, (1 : ℝ) := by
              gcongr with h _; exact hterm_le1 h
          _ = ((1 : ℝ) / (H : ℝ) ^ (s + 1)) * (Szero.card : ℝ) := by simp
          _ ≤ ((1 : ℝ) / (H : ℝ) ^ (s + 1)) * (((s + 1 : ℕ) : ℝ) * (H : ℝ) ^ s) := by
              gcongr
          _ = ((s + 1 : ℕ) : ℝ) / (H : ℝ) := by
              rw [pow_succ]; field_simp [hHpos.ne']
      have hlimsup_le :
          limsup (fun N : ℕ => hkCorrAvg (s + 1) H N a) atTop ≤
            limsup (fun N : ℕ => posPart N + ((s + 1 : ℕ) : ℝ) / (H : ℝ)) atTop :=
        limsup_le_limsup hle_ev
          (isCoboundedUnder_le_of_le atTop fun N => hkCorrAvg_nonneg _ _ _ _)
          (by
            have hlim := hpos_lim.add_const (((s + 1 : ℕ) : ℝ) / (H : ℝ))
            exact hlim.isBoundedUnder_le)
      have hlim_rhs :
          limsup (fun N : ℕ => posPart N + ((s + 1 : ℕ) : ℝ) / (H : ℝ)) atTop =
            ((s + 1 : ℕ) : ℝ) / (H : ℝ) := by
        simpa using (hpos_lim.add_const (((s + 1 : ℕ) : ℝ) / (H : ℝ))).limsup_eq
      rwa [hlim_rhs] at hlimsup_le
  have hnil := lemma7c_nilsequence hHK hr ha hcond (by simpa using hs)
  refine hnil.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : N ≠ 0 := by omega
  simp only [multAvg, hN0, ↓reduceIte]
  congr 1
  refine Finset.sum_nbij' (fun n : ℤ => n.toNat) (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro n hn; simp only [Finset.mem_Icc] at hn; omega
  · intro n _; simp
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    have hnat : ((n.toNat : ℕ) : ℤ) = n := by omega
    rw [hnat]

/-- Helper: `multAvg (fun _ => 1) b N = (1 / N) * ∑ n ∈ Icc (1 : ℤ) N, b n` for `N ≥ 1`. -/
lemma multAvg_one_eq_int_sum (b : ℤ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    multAvg (fun _ => (1 : ℂ)) b N =
      ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b n := by
  have hN0 : N ≠ 0 := by omega
  simp only [multAvg, hN0, ↓reduceIte, one_mul]
  congr 1
  refine Finset.sum_nbij' (fun n : ℕ => (n : ℤ)) (fun n : ℤ => n.toNat) ?_ ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro n _; simp
  · intro n hn; simp only [Finset.mem_Icc] at hn; omega
  · intro n _; rfl

/-- Single martingale difference satisfies conclusions (i), (ii), and fixed-weight vanishing
in the **untwisted** case. -/
lemma martingale_diff_conclusions_untwisted
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
    (φ : GroupHomZ G) (hφ : IsLTransverse T l φ)
    (ℱ : CovariantFiltration α φ) {m₀ : ℤ}
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    (hd : IsMartingaleDiff ℱ m₀ (f l))
    (hHK : HostKraLocalCriterion) :
    (∀ᵐ x ∂μ, VanishesGowersAndNil (prodSeq (fun m => α.act (T m)) f x)) ∧
    (∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (prodSeq (fun m => α.act (T m)) f x) N)
        atTop (nhds 0)) := by
  let sys := α.toCommutingMPS T
  have hdec := fun (N : ℕ) (hN : 1 ≤ N) =>
    theorem2a_martingale_decay_untwisted α T l φ hφ ℱ f hf_meas hf_bdd hd hN
  have hα_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  -- Fixed bounded weight
  have hfixed : ∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f x) N) atTop (nhds 0) := by
    intro w hw
    refine remark8_lacunary_avg hw
      (fun n => measurable_prodSeq_at sys.T hf_meas n)
      (fun x n => norm_prodSeq_le sys.T hf_bdd x n)
      (fun η hη0 _ => ?_)
    have hsum_lac := (summable_lacunary_rpow_neg hη0 hα_pos).mul_left (thm2L2Const k 1)
    refine Summable.of_nonneg_of_le
      (fun j => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) hsum_lac
    exact (hdec (Nat.floor ((1 + (η : ℝ)) ^ j)) (lacunarySeq_ge_one hη0 j)).1 w hw
  -- Part (i): all Gowers norms `s ≥ 1`
  have hgowers : ∀ᵐ x ∂μ, ∀ s : ℕ, 1 ≤ s →
      Tendsto (fun N : ℕ => gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T f x)))
        atTop (nhds 0) := by
    rw [ae_all_iff]
    intro s
    by_cases hs : 1 ≤ s
    · have hg_s : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
          gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T f x))) atTop (nhds 0) := by
        refine remark8_lacunary_gowers (q := s + 1) (by omega)
          (fun n => measurable_prodSeq_at sys.T hf_meas n)
          (fun x n => norm_prodSeq_le sys.T hf_bdd x n)
          (fun η hη0 _ => ?_)
        have hsum_lac := (summable_lacunary_rpow_neg hη0 hα_pos).mul_left (thm2GowersConst k s 1)
        refine Summable.of_nonneg_of_le
          (fun j => integral_nonneg fun x =>
            pow_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _)) _)
          (fun j => ?_) hsum_lac
        exact (hdec (Nat.floor ((1 + (η : ℝ)) ^ j)) (lacunarySeq_ge_one hη0 j)).2 s hs
      filter_upwards [hg_s] with x hx _
      exact hx
    · exact ae_of_all _ fun _ h => (hs h).elim
  -- Part (ii): Host–Kra criterion via positive shifts `(r, h)`
  have hpos_each : ∀ (p : Σ r : ℕ, { h : Fin r → ℕ // ∀ t, 1 ≤ h t }),
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
        ((1 : ℂ) / (N : ℂ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iterSeqMulDiff (fun t => (p.2.1 t : ℤ)) (prodSeq sys.T f x) n)
        atTop (nhds 0) := by
    rintro ⟨r, ⟨h, hh⟩⟩
    let Fh : Fin (k + 1) → X → ℂ := fun m =>
      iterMapMulDiff (fun _ : Fin r => sys.T m) (fun t => (h t : ℤ)) (f m)
    have hFh_meas : ∀ m, Measurable (Fh m) := fun m =>
      measurable_iterMapMulDiff _ _ (hf_meas m)
    have hFh_bdd : ∀ m x, ‖Fh m x‖ ≤ 1 := fun m x =>
      norm_iterMapMulDiff_le _ _ (hf_bdd m) x
    have hprod_eq : ∀ (x : X) {n : ℤ}, 1 ≤ n →
        iterSeqMulDiff (fun t => (h t : ℤ)) (prodSeq sys.T f x) n =
          prodSeq sys.T Fh x n := by
      intro x n hn
      unfold iterSeqMulDiff prodSeq
      simp only [hn, ↓reduceIte]
      have hge1 : ∀ ε : Fin r → Bool, 1 ≤ n + cubeDot ε (fun t => (h t : ℤ)) := by
        intro ε
        have hdot_nn : 0 ≤ cubeDot ε (fun t => (h t : ℤ)) :=
          Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
        linarith
      have hterm : ∀ ε : Fin r → Bool,
          parityConj (cubeWeight ε)
            (if 1 ≤ n + cubeDot ε (fun t => (h t : ℤ)) then
              ∏ m : Fin (k + 1), f m (zpowMap (sys.T m) (n + cubeDot ε (fun t => (h t : ℤ))) x)
            else 0) =
          ∏ m : Fin (k + 1),
            parityConj (cubeWeight ε)
              (f m (composeShifts (fun _ : Fin r => sys.T m)
                (fun t => if ε t then (h t : ℤ) else 0) (zpowMap (sys.T m) n x))) := by
        intro ε
        simp only [hge1 ε, ↓reduceIte, parityConj_prod]
        refine Finset.prod_congr rfl fun m _ => ?_
        congr 2
        rw [composeShifts_const, add_comm n, zpowMap_add]
        rfl
      simp_rw [hterm]
      rw [Finset.prod_comm]
      rfl
    have hae_avg : ∀ᵐ x ∂μ,
        Tendsto (fun N : ℕ => multAvg (fun _ => (1 : ℂ)) (prodSeq sys.T Fh x) N)
          atTop (nhds 0) := by
      refine remark8_lacunary_avg (fun _ => by simp)
        (fun n => measurable_prodSeq_at sys.T hFh_meas n)
        (fun x n => norm_prodSeq_le sys.T hFh_bdd x n)
        (fun η hη0 _ => ?_)
      have hsum_lac := (summable_lacunary_rpow_neg hη0 hα_pos).mul_left (thm2L2Const k 1)
      refine Summable.of_nonneg_of_le
        (fun j => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) hsum_lac
      let N := Nat.floor ((1 + (η : ℝ)) ^ j)
      have hN : 1 ≤ N := lacunarySeq_ge_one hη0 j
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have h1a := theorem1a_l2 sys l Fh hFh_meas hFh_bdd hN (fun _ => 1) (fun _ => by simp)
      have hsum := sum_norm_le_of_vanish_nonzero hN
        (fun u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ) =>
          ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun q => (u q).1) (Fh l) x ∂μ‖)
        (fun _ => norm_nonneg _)
        (fun u => by
          refine le_trans (norm_integral_le_integral_norm _) ?_
          calc
            ∫ x, ‖iterMapMulDiff (slotDirections sys.T l) (fun q => (u q).1) (Fh l) x‖ ∂μ
              ≤ ∫ _x, (1 : ℝ) ∂μ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const 1)
                  (ae_of_all _ fun x => norm_iterMapMulDiff_le _ _ (hFh_bdd l) x)
            _ = 1 := by simp)
        (fun u hu => by
          have happ : ∀ x : X,
              iterMapMulDiff (slotDirections sys.T l) (fun q => (u q).1) (Fh l) x =
              iterMapMulDiff
                (fun i => α.act (Fin.append (fun _ : Fin r => T l) (slotGroupElems T l) i))
                (Fin.append (fun t => (h t : ℤ)) (fun q => (u q).1)) (f l) x := by
            intro x
            rw [← iterMapMulDiff_append]
            congr 1
            funext i
            refine Fin.addCases ?_ ?_ i
            · intro t; simp [Fin.append_left, sys, AbelianMPS.toCommutingMPS]
            · intro q
              simp only [Fin.append_right]
              exact slotDirections_abelian α T l q
          simp_rw [happ]
          rw [martingale_cube_integral_eq_zero α φ ℱ hd
            (Fin.append (fun _ : Fin r => T l) (slotGroupElems T l))
            (fun i => Fin.addCases (fun _ => by simpa [Fin.append_left] using hφ.1)
              (fun q => by simpa [Fin.append_right] using hφ.phi_slotGroupElems_ne_zero q) i)
            (Fin.append (fun t => (h t : ℤ)) (fun q => (u q).1))
            (fun i => Fin.addCases (fun t => by simp [Fin.append_left]; have := hh t; omega)
              (fun q => by simpa [Fin.append_right] using hu q) i), norm_zero])
      have hbound :
          (∫ x, ‖multAvg (fun _ => (1 : ℂ)) (prodSeq sys.T Fh x) N‖ ^ 2 ∂μ) ^ (2 ^ k) ≤
            (((1 : ℕ) : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) /
              (N : ℝ) := by
        calc
          (∫ x, ‖multAvg (fun _ => (1 : ℂ)) (prodSeq sys.T Fh x) N‖ ^ 2 ∂μ) ^ (2 ^ k)
            ≤ (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
                (((k + 1 : ℕ) : ℝ) * (2 * (N : ℝ)) ^ k) :=
              le_trans h1a (mul_le_mul_of_nonneg_left hsum (by unfold Bconst; positivity))
          _ = (((1 : ℕ) : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) /
                (N : ℝ) := by
              rw [Nat.cast_one, one_pow, one_mul, mul_pow, pow_succ]
              field_simp [hNpos.ne']
      unfold thm2L2Const
      exact le_rpow_of_pow_le_div hN
        (integral_nonneg fun _ => sq_nonneg _)
        (by unfold Bconst; positivity) hbound
    filter_upwards [hae_avg] with x hx
    refine hx.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [multAvg_one_eq_int_sum _ hN]
    congr 1
    refine Finset.sum_congr rfl fun n hn => (hprod_eq x (Finset.mem_Icc.mp hn).1).symm
  refine ⟨?_, hfixed⟩
  filter_upwards [hgowers, ae_all_iff.mpr hpos_each] with x hx_gow hx_pos
  refine ⟨hx_gow, ?_⟩
  exact nilsequence_vanish_of_pos_corr_vanish hHK (fun n => norm_prodSeq_le sys.T hf_bdd x n)
    (fun r _ h hh => hx_pos ⟨r, ⟨h, hh⟩⟩)

/-- Helper: measurability of `twistedProdSeq` at a fixed integer time `n`. -/
lemma measurable_twistedProdSeq_at {X : Type*} [MeasurableSpace X] {k d₀ : ℕ}
    (T : Fin k → X ≃ᵐ X) (i j : Fin k)
    {A : X → Matrix.unitaryGroup (Fin d₀) ℂ} (hA : Measurable A)
    (a b : Fin d₀) {f : Fin k → X → ℂ} (hf_meas : ∀ m, Measurable (f m)) (n : ℤ) :
    Measurable (fun x : X => twistedProdSeq T i j A a b f x n) := by
  unfold twistedProdSeq
  split_ifs
  · have hcoc : ∀ m : ℕ, Measurable (fun x : X => cocycleIterate ((T j).symm.trans (T i)) A m x) := by
      intro m
      induction m with
      | zero => exact measurable_const
      | succ m ih =>
        exact (hA.comp (measurable_zpowMap _ _)).mul ih
    have hentry : Measurable (fun x : X =>
        (cocycleIterate ((T j).symm.trans (T i)) A n.toNat (zpowMap (T j) n x)).1 a b) :=
      Matrix.measurable_apply.comp
        (measurable_subtypeVal.comp ((hcoc n.toNat).comp (measurable_zpowMap (T j) n)))
    exact hentry.mul (Finset.measurable_prod _ fun m _ =>
      (hf_meas m).comp (measurable_zpowMap (T m) n))
  · exact measurable_const

/-- Helper: `1`-boundedness of `twistedProdSeq` when `‖f m x‖ ≤ 1`. -/
lemma norm_twistedProdSeq_le {X : Type*} [MeasurableSpace X] {k d₀ : ℕ}
    (T : Fin k → X ≃ᵐ X) (i j : Fin k)
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (a b : Fin d₀)
    {f : Fin k → X → ℂ} (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1) (x : X) (n : ℤ) :
    ‖twistedProdSeq T i j A a b f x n‖ ≤ 1 := by
  unfold twistedProdSeq
  split_ifs
  · rw [norm_mul, norm_prod]
    have h1 := norm_unitary_entry_le_one
      (cocycleIterate ((T j).symm.trans (T i)) A n.toNat (zpowMap (T j) n x)) a b
    have h2 : ∏ m : Fin k, ‖f m (zpowMap (T m) n x)‖ ≤ 1 := by
      calc
        ∏ m : Fin k, ‖f m (zpowMap (T m) n x)‖ ≤ ∏ _m : Fin k, (1 : ℝ) := by
          gcongr with m _; exact hf_bdd m _
        _ = 1 := by simp
    nlinarith [norm_nonneg ((cocycleIterate ((T j).symm.trans (T i)) A n.toNat
      (zpowMap (T j) n x)).1 a b), Finset.prod_nonneg (s := (Finset.univ : Finset (Fin k)))
      (f := fun m => ‖f m (zpowMap (T m) n x)‖) (fun _ _ => norm_nonneg _)]
  · simp

/-- Single martingale difference satisfies conclusions (i), (ii), and fixed-weight vanishing
in the **one-ratio unitary-cocycle twisted** case. -/
lemma martingale_diff_conclusions_twisted
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k d₀ : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (φ : GroupHomZ G) (hφ : IsLTransverse T l φ)
    (ℱ : CovariantFiltration α φ) {m₀ : ℤ}
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A)
    (a b : Fin d₀)
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    (hd : IsMartingaleDiff ℱ m₀ (f l))
    (hHK : HostKraLocalCriterion) :
    (∀ᵐ x ∂μ, VanishesGowersAndNil (twistedProdSeq (fun m => α.act (T m)) i j A a b f x)) ∧
    (∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
      ∀ᵐ x ∂μ, Tendsto
        (fun N : ℕ => multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N)
        atTop (nhds 0)) := by
  let sys := α.toCommutingMPS T
  have hdec := fun (N : ℕ) (hN : 1 ≤ N) =>
    theorem2a_martingale_decay_twisted α T l i j hij hil hjl φ hφ ℱ A hA a b f
      hf_meas hf_bdd hd hN
  have hα_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  -- Fixed bounded weight
  have hfixed : ∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (twistedProdSeq sys.T i j A a b f x) N)
        atTop (nhds 0) := by
    intro w hw
    refine remark8_lacunary_avg hw
      (fun n => measurable_twistedProdSeq_at sys.T i j hA a b hf_meas n)
      (fun x n => norm_twistedProdSeq_le sys.T i j A a b hf_bdd x n)
      (fun η hη0 _ => ?_)
    have hsum_lac := (summable_lacunary_rpow_neg hη0 hα_pos).mul_left (thm2L2Const k d₀)
    refine Summable.of_nonneg_of_le
      (fun t => integral_nonneg fun _ => sq_nonneg _) (fun t => ?_) hsum_lac
    exact (hdec (Nat.floor ((1 + (η : ℝ)) ^ t)) (lacunarySeq_ge_one hη0 t)).1 w hw
  -- Part (i): all Gowers norms `s ≥ 1`
  have hgowers : ∀ᵐ x ∂μ, ∀ s : ℕ, 1 ≤ s →
      Tendsto (fun N : ℕ =>
        gowersNorm (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f x)))
        atTop (nhds 0) := by
    rw [ae_all_iff]
    intro s
    by_cases hs : 1 ≤ s
    · have hg_s : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
          gowersNorm (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f x)))
          atTop (nhds 0) := by
        refine remark8_lacunary_gowers (q := s + 1) (by omega)
          (fun n => measurable_twistedProdSeq_at sys.T i j hA a b hf_meas n)
          (fun x n => norm_twistedProdSeq_le sys.T i j A a b hf_bdd x n)
          (fun η hη0 _ => ?_)
        have hsum_lac := (summable_lacunary_rpow_neg hη0 hα_pos).mul_left (thm2GowersConst k s d₀)
        refine Summable.of_nonneg_of_le
          (fun t => integral_nonneg fun x =>
            pow_nonneg (gowersNorm_nonneg (IsSupportedOnIcc.truncSeq _ _)) _)
          (fun t => ?_) hsum_lac
        exact (hdec (Nat.floor ((1 + (η : ℝ)) ^ t)) (lacunarySeq_ge_one hη0 t)).2 s hs
      filter_upwards [hg_s] with x hx _
      exact hx
    · exact ae_of_all _ fun _ h => (hs h).elim
  -- Part (ii): Host–Kra criterion via Haar lift on `(X × HaarFiber k d₀, haarLiftMeasure μ k d₀)`
  let sysLift := haarLiftMPS sys i j hij A hA
  let F := haarLiftFun i j f a b
  have hF_meas : ∀ c m, Measurable (F c m) := fun c m =>
    measurable_haarLiftFun i j hf_meas a b c m
  have hF_bdd : ∀ c m p, ‖F c m p‖ ≤ 1 := fun c m p =>
    norm_haarLiftFun_le i j hf_bdd a b c m p
  have hpos_each : ∀ (p : Σ r : ℕ, { h : Fin r → ℕ // ∀ t, 1 ≤ h t }),
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
        ((1 : ℂ) / (N : ℂ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iterSeqMulDiff (fun t => (p.2.1 t : ℤ))
              (twistedProdSeq sys.T i j A a b f x) n)
        atTop (nhds 0) := by
    rintro ⟨r, ⟨h, hh⟩⟩
    let Gvec : ((Fin r → Bool) → Fin d₀) → Fin (k + 1) → X × HaarFiber k d₀ → ℂ :=
      fun cvec m q =>
        ∏ ε : Fin r → Bool,
          parityConj (cubeWeight ε)
            (F (cvec ε) m (composeShifts (fun _ : Fin r => sysLift.T m)
              (fun t => if ε t then (h t : ℤ) else 0) q))
    have hG_meas : ∀ cvec m, Measurable (Gvec cvec m) := fun cvec m =>
      Finset.measurable_prod _ fun ε _ =>
        (measurable_parityConj _).comp ((hF_meas (cvec ε) m).comp (measurable_composeShifts _ _))
    have hG_bdd : ∀ cvec m q, ‖Gvec cvec m q‖ ≤ 1 := fun cvec m q => by
      unfold Gvec
      rw [norm_prod]
      calc
        ∏ ε : Fin r → Bool,
            ‖parityConj (cubeWeight ε)
              (F (cvec ε) m (composeShifts (fun _ : Fin r => sysLift.T m)
                (fun t => if ε t then (h t : ℤ) else 0) q))‖
          ≤ ∏ _ε : Fin r → Bool, (1 : ℝ) := by
            gcongr with ε _; rw [parityConj_norm]; exact hF_bdd _ _ _
        _ = 1 := by simp
    have hGl_eq : ∀ cvec : (Fin r → Bool) → Fin d₀,
        Gvec cvec l = iterMapMulDiff (fun _ : Fin r => sysLift.T l) (fun t => (h t : ℤ)) (F a l) := by
      intro cvec
      funext q
      unfold Gvec iterMapMulDiff
      refine Finset.prod_congr rfl fun ε _ => ?_
      have hFl : ∀ c q', F c l q' = f l q'.1 := fun c q' => by
        simp [F, haarLiftFun, hil.symm, hjl.symm]
      rw [hFl (cvec ε), hFl a]
    have hsplit_iter : ∀ (q : X × HaarFiber k d₀) {n : ℤ}, 1 ≤ n →
        iterSeqMulDiff (fun t => (h t : ℤ)) (twistedProdSeq sys.T i j A a b f q.1) n =
          ∑ cvec : (Fin r → Bool) → Fin d₀, prodSeq sysLift.T (Gvec cvec) q n := by
      intro q n hn
      have hge1 : ∀ ε : Fin r → Bool, 1 ≤ n + cubeDot ε (fun t => (h t : ℤ)) := by
        intro ε
        have hdot_nn : 0 ≤ cubeDot ε (fun t => (h t : ℤ)) :=
          Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
        linarith
      unfold iterSeqMulDiff
      have hpar_sum : ∀ (m : ℕ) (S : Finset (Fin d₀)) (u : Fin d₀ → ℂ),
          parityConj m (∑ c ∈ S, u c) = ∑ c ∈ S, parityConj m (u c) := by
        intro m S u
        unfold parityConj
        split_ifs <;> simp [map_sum]
      have h1 :
          (∏ ε : Fin r → Bool,
            parityConj (cubeWeight ε)
              (twistedProdSeq sys.T i j A a b f q.1 (n + cubeDot ε (fun t => (h t : ℤ))))) =
          ∏ ε : Fin r → Bool,
            ∑ c : Fin d₀,
              parityConj (cubeWeight ε)
                (prodSeq sysLift.T (F c) q (n + cubeDot ε (fun t => (h t : ℤ)))) := by
        refine Finset.prod_congr rfl fun ε _ => ?_
        rw [haarLift_pointwise_split sys i j hij A hA a b f q, hpar_sum]
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun cvec _ => ?_
      unfold prodSeq
      simp only [hn, ↓reduceIte]
      have hterm : ∀ ε : Fin r → Bool,
          parityConj (cubeWeight ε)
            (if 1 ≤ n + cubeDot ε (fun t => (h t : ℤ)) then
              ∏ m : Fin (k + 1),
                F (cvec ε) m (zpowMap (sysLift.T m) (n + cubeDot ε (fun t => (h t : ℤ))) q)
            else 0) =
          ∏ m : Fin (k + 1),
            parityConj (cubeWeight ε)
              (F (cvec ε) m (composeShifts (fun _ : Fin r => sysLift.T m)
                (fun t => if ε t then (h t : ℤ) else 0) (zpowMap (sysLift.T m) n q))) := by
        intro ε
        simp only [hge1 ε, ↓reduceIte, parityConj_prod]
        refine Finset.prod_congr rfl fun m _ => ?_
        congr 2
        rw [composeShifts_const, add_comm n, zpowMap_add]
        rfl
      simp_rw [hterm]
      rw [Finset.prod_comm]
    let seqX : X → ℤ → ℂ := fun x n =>
      if 1 ≤ n then iterSeqMulDiff (fun t => (h t : ℤ)) (twistedProdSeq sys.T i j A a b f x) n
      else 0
    have hseqX_meas : ∀ n : ℤ, Measurable (fun x => seqX x n) := by
      intro n
      unfold seqX
      split_ifs
      · refine Finset.measurable_prod _ fun ε _ => ?_
        exact (measurable_parityConj _).comp
          (measurable_twistedProdSeq_at sys.T i j hA a b hf_meas _)
      · exact measurable_const
    have hseqX_bdd : ∀ x n, ‖seqX x n‖ ≤ 1 := by
      intro x n
      unfold seqX
      split_ifs
      · unfold iterSeqMulDiff
        rw [norm_prod]
        calc
          ∏ ε : Fin r → Bool,
              ‖parityConj (cubeWeight ε)
                (twistedProdSeq sys.T i j A a b f x (n + cubeDot ε (fun t => (h t : ℤ))))‖
            ≤ ∏ _ε : Fin r → Bool, (1 : ℝ) := by
              gcongr with ε _; rw [parityConj_norm]; exact norm_twistedProdSeq_le sys.T i j A a b hf_bdd x _
          _ = 1 := by simp
      · simp
    have hae_avg : ∀ᵐ x ∂μ,
        Tendsto (fun N : ℕ => multAvg (fun _ => (1 : ℂ)) (seqX x) N) atTop (nhds 0) := by
      refine remark8_lacunary_avg (fun _ => by simp) hseqX_meas hseqX_bdd (fun η hη0 _ => ?_)
      let Ctot : ℝ := (((d₀ : ℝ) ^ (2 ^ r)) ^ 2) * thm2L2Const k 1
      have hsum_lac := (summable_lacunary_rpow_neg hη0 hα_pos).mul_left Ctot
      refine Summable.of_nonneg_of_le
        (fun t => integral_nonneg fun _ => sq_nonneg _) (fun t => ?_) hsum_lac
      let N := Nat.floor ((1 + (η : ℝ)) ^ t)
      have hN : 1 ≤ N := lacunarySeq_ge_one hη0 t
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hsplit_avg : ∀ q : X × HaarFiber k d₀,
          multAvg (fun _ => (1 : ℂ)) (seqX q.1) N =
            ∑ cvec : (Fin r → Bool) → Fin d₀,
              multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N := by
        intro q
        have hN0 : N ≠ 0 := by omega
        simp only [multAvg, hN0, ↓reduceIte, one_mul]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : (1 : ℤ) ≤ (n : ℤ) := by
          have := (Finset.mem_Icc.mp hn).1; omega
        simp only [seqX, hn1, ↓reduceIte]
        exact hsplit_iter q hn1
      have hlift_eq :
          ∫ x, ‖multAvg (fun _ => (1 : ℂ)) (seqX x) N‖ ^ 2 ∂μ =
          ∫ q, ‖multAvg (fun _ => (1 : ℂ)) (seqX q.1) N‖ ^ 2 ∂(haarLiftMeasure μ k d₀) := by
        have hint : Integrable
            (fun q : X × HaarFiber k d₀ => ‖multAvg (fun _ => (1 : ℂ)) (seqX q.1) N‖ ^ 2)
            (haarLiftMeasure μ k d₀) := by
          refine Integrable.of_bound
            (((measurable_multAvg (fun _ => (1 : ℂ)) hseqX_meas N).comp measurable_fst).norm.pow_const 2).aestronglyMeasurable
            1 (ae_of_all _ fun q => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle1 : ‖multAvg (fun _ => (1 : ℂ)) (seqX q.1) N‖ ≤ 1 := by
            have hN0 : N ≠ 0 := by omega
            simp only [multAvg, hN0, ↓reduceIte, one_mul, norm_mul]
            have hc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
            rw [hc]
            calc
              ((1 : ℝ) / (N : ℝ)) * ‖∑ n ∈ Finset.Icc 1 N, seqX q.1 (n : ℤ)‖
                ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖seqX q.1 (n : ℤ)‖ := by
                  gcongr; exact norm_sum_le _ _
              _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
                  gcongr with n _; exact hseqX_bdd q.1 _
              _ = 1 := by
                  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
                  have : N + 1 - 1 = N := by omega
                  rw [this]; field_simp [hNpos.ne']
          nlinarith [norm_nonneg (multAvg (fun _ => (1 : ℂ)) (seqX q.1) N)]
        unfold haarLiftMeasure at hint ⊢
        rw [integral_prod _ hint]
        simp
      have hc_bound : ∀ cvec : (Fin r → Bool) → Fin d₀,
          ∫ q, ‖multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N‖ ^ 2
              ∂(haarLiftMeasure μ k d₀) ≤
            thm2L2Const k 1 * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ))) := by
        intro cvec
        have h1a := theorem1a_l2 sysLift l (Gvec cvec) (hG_meas cvec) (hG_bdd cvec) hN
          (fun _ => 1) (fun _ => by simp)
        have hsum := sum_norm_le_of_vanish_nonzero hN
          (fun u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ) =>
            ‖∫ q, iterMapMulDiff (slotDirections sysLift.T l) (fun q' => (u q').1)
              (Gvec cvec l) q ∂(haarLiftMeasure μ k d₀)‖)
          (fun _ => norm_nonneg _)
          (fun u => by
            refine le_trans (norm_integral_le_integral_norm _) ?_
            calc
              ∫ q, ‖iterMapMulDiff (slotDirections sysLift.T l) (fun q' => (u q').1)
                  (Gvec cvec l) q‖ ∂(haarLiftMeasure μ k d₀)
                ≤ ∫ _q, (1 : ℝ) ∂(haarLiftMeasure μ k d₀) :=
                  integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const 1)
                    (ae_of_all _ fun q => norm_iterMapMulDiff_le _ _ (hG_bdd cvec l) q)
              _ = 1 := by simp)
          (fun u hu => by
            rw [hGl_eq cvec]
            have happ : ∀ q,
                iterMapMulDiff (slotDirections sysLift.T l) (fun q' => (u q').1)
                  (iterMapMulDiff (fun _ : Fin r => sysLift.T l) (fun t => (h t : ℤ)) (F a l)) q =
                iterMapMulDiff
                  (fun idx => slotDirections sysLift.T l
                    (Fin.append (fun _ : Fin r => (0 : Fin (k + 1))) id idx))
                  (Fin.append (fun t => (h t : ℤ)) (fun q' => (u q').1)) (F a l) q := by
              intro q
              rw [← iterMapMulDiff_append]
              congr 1
              funext idx
              refine Fin.addCases ?_ ?_ idx
              · intro t; simp [Fin.append_left, slotDirections]
              · intro q'; simp [Fin.append_right]
            simp_rw [happ]
            rw [haarLift_box_integral_eq sys l i j hij hil hjl A hA a b a f hf_meas hf_bdd
              (Fin.append (fun _ : Fin r => (0 : Fin (k + 1))) id)
              (Fin.append (fun t => (h t : ℤ)) (fun q' => (u q').1))]
            have hS : (fun idx => slotDirections sys.T l
                (Fin.append (fun _ : Fin r => (0 : Fin (k + 1))) id idx)) =
                fun idx => α.act (Fin.append (fun _ : Fin r => T l) (slotGroupElems T l) idx) := by
              funext idx
              refine Fin.addCases ?_ ?_ idx
              · intro t
                simp only [Fin.append_left]
                exact slotDirections_abelian α T l 0
              · intro q'
                simp only [Fin.append_right, id_eq]
                exact slotDirections_abelian α T l q'
            rw [hS, martingale_cube_integral_eq_zero α φ ℱ hd
              (Fin.append (fun _ : Fin r => T l) (slotGroupElems T l))
              (fun idx => Fin.addCases (fun _ => by simpa [Fin.append_left] using hφ.1)
                (fun q' => by simpa [Fin.append_right] using hφ.phi_slotGroupElems_ne_zero q') idx)
              (Fin.append (fun t => (h t : ℤ)) (fun q' => (u q').1))
              (fun idx => Fin.addCases (fun t => by simp [Fin.append_left]; have := hh t; omega)
                (fun q' => by simpa [Fin.append_right] using hu q') idx), norm_zero])
        have hbound :
            (∫ q, ‖multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N‖ ^ 2
                ∂(haarLiftMeasure μ k d₀)) ^ (2 ^ k) ≤
              (((1 : ℕ) : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) /
                (N : ℝ) := by
          calc
            (∫ q, ‖multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N‖ ^ 2
                ∂(haarLiftMeasure μ k d₀)) ^ (2 ^ k)
              ≤ (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
                  (((k + 1 : ℕ) : ℝ) * (2 * (N : ℝ)) ^ k) :=
                le_trans h1a (mul_le_mul_of_nonneg_left hsum (by unfold Bconst; positivity))
            _ = (((1 : ℕ) : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) /
                  (N : ℝ) := by
                rw [Nat.cast_one, one_pow, one_mul, mul_pow, pow_succ]
                field_simp [hNpos.ne']
        unfold thm2L2Const
        exact le_rpow_of_pow_le_div hN
          (integral_nonneg fun _ => sq_nonneg _)
          (by unfold Bconst; positivity) hbound
      have hc_int : ∀ cvec : (Fin r → Bool) → Fin d₀,
          Integrable (fun q => ‖multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N‖ ^ 2)
            (haarLiftMeasure μ k d₀) := fun cvec =>
        Integrable.of_bound
          ((measurable_multAvg (fun _ => (1 : ℂ))
            (fun n => measurable_prodSeq_at sysLift.T (hG_meas cvec) n) N).norm.pow_const 2).aestronglyMeasurable
          1 (ae_of_all _ fun q => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hle1 : ‖multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N‖ ≤ 1 := by
              rw [multAvg_eq_multAvgZ]
              exact norm_multAvgZ_prodSeq_le sysLift.T (hG_bdd cvec)
                (fun _ => by split_ifs <;> simp) N q
            nlinarith [norm_nonneg (multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N)])
      rw [hlift_eq]
      simp_rw [hsplit_avg]
      have hcard_cvec :
          ((Finset.univ : Finset ((Fin r → Bool) → Fin d₀)).card : ℝ) = (d₀ : ℝ) ^ (2 ^ r) := by
        simp [Fintype.card_fin]
      calc
        ∫ q, ‖∑ cvec : (Fin r → Bool) → Fin d₀,
            multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N‖ ^ 2
            ∂(haarLiftMeasure μ k d₀)
          ≤ ∫ q, ((d₀ : ℝ) ^ (2 ^ r)) *
              ∑ cvec : (Fin r → Bool) → Fin d₀,
                ‖multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N‖ ^ 2
              ∂(haarLiftMeasure μ k d₀) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
              ((integrable_finsetSum _ fun c _ => hc_int c).const_mul _)
              (ae_of_all _ fun q => ?_)
            have h1 := norm_sum_le (Finset.univ : Finset ((Fin r → Bool) → Fin d₀))
              (fun cvec => multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N)
            have h2 := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset ((Fin r → Bool) → Fin d₀))
              (fun cvec => ‖multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N‖)
            rw [hcard_cvec] at h2
            exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
        _ = ((d₀ : ℝ) ^ (2 ^ r)) *
              ∑ cvec : (Fin r → Bool) → Fin d₀,
                ∫ q, ‖multAvg (fun _ => (1 : ℂ)) (prodSeq sysLift.T (Gvec cvec) q) N‖ ^ 2
                  ∂(haarLiftMeasure μ k d₀) := by
            rw [integral_const_mul, integral_finsetSum _ fun c _ => hc_int c]
        _ ≤ ((d₀ : ℝ) ^ (2 ^ r)) *
              ∑ _cvec : (Fin r → Bool) → Fin d₀,
                (thm2L2Const k 1 * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) := by
            gcongr with cvec _
            exact hc_bound cvec
        _ = Ctot * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard_cvec, Ctot]
            ring
    filter_upwards [hae_avg] with x hx
    refine hx.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [multAvg_one_eq_int_sum _ hN]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : (1 : ℤ) ≤ n := (Finset.mem_Icc.mp hn).1
    simp [seqX, hn1]
  refine ⟨?_, hfixed⟩
  filter_upwards [hgowers, ae_all_iff.mpr hpos_each] with x hx_gow hx_pos
  refine ⟨hx_gow, ?_⟩
  exact nilsequence_vanish_of_pos_corr_vanish hHK
    (fun n => norm_twistedProdSeq_le sys.T i j A a b hf_bdd x n)
    (fun r _ h hh => hx_pos ⟨r, ⟨h, hh⟩⟩)

/-! ### 7. Forward and backward `L^1`/`L^2` martingale convergence and Theorem 2(b) -/

section MartingaleConvergence

variable {G : Type*} [CommGroup G]
  {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Forward `L^1` martingale convergence for complex-valued bounded `ℱ.join`-measurable functions:
`∫ ‖μ[f | ℱ.F M] - f‖ dμ → 0` as `M : ℕ → ∞`. -/
lemma tendsto_integral_norm_condExp_forward
    {α : AbelianMPS G X μ} {φ : GroupHomZ G} (ℱ : CovariantFiltration α φ)
    {f : X → ℂ} (hf_sm : StronglyMeasurable[ℱ.join] f)
    (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun M : ℕ => ∫ x, ‖(μ[f | ℱ.F (M : ℤ)]) x - f x‖ ∂μ) atTop (nhds 0) := by
  let ℱpos : Filtration ℕ mX :=
    { seq := fun n => ℱ.F (n : ℤ)
      mono' := fun _ _ h => ℱ.mono (Int.ofNat_le.mpr h)
      le' := fun n => ℱ.F_le (n : ℤ) }
  have hjoin_eq : ⨆ n : ℕ, ℱpos n = ℱ.join := by
    unfold CovariantFiltration.join
    apply le_antisymm
    · exact iSup_le fun n => le_iSup ℱ.F (n : ℤ)
    · refine iSup_le fun m => ?_
      have hm : m ≤ (m.toNat : ℤ) := by omega
      exact (ℱ.mono hm).trans (le_iSup (fun n : ℕ => ℱ.F (n : ℤ)) m.toNat)
  rcases hf_bdd with ⟨C, hC⟩
  have hf_int : Integrable f μ :=
    Integrable.of_bound (hf_sm.mono (iSup_le ℱ.F_le)).aestronglyMeasurable (max C 0)
      (ae_of_all _ fun x => le_trans (hC x) (le_max_left C 0))
  have hre_sm : StronglyMeasurable[⨆ n : ℕ, ℱpos n] (fun x => (f x).re) := by
    rw [hjoin_eq]; exact Complex.continuous_re.comp_stronglyMeasurable hf_sm
  have him_sm : StronglyMeasurable[⨆ n : ℕ, ℱpos n] (fun x => (f x).im) := by
    rw [hjoin_eq]; exact Complex.continuous_im.comp_stronglyMeasurable hf_sm
  have hre_tend := (hf_int.re).tendsto_eLpNorm_condExp hre_sm
  have him_tend := (hf_int.im).tendsto_eLpNorm_condExp him_sm
  have hre_int_tend : Tendsto (fun M : ℕ => ∫ x, ‖(μ[fun y => (f y).re | ℱ.F (M : ℤ)]) x - (f x).re‖ ∂μ)
      atTop (nhds 0) := by
    have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hre_tend
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h1.congr fun M => by
      have hint : Integrable (μ[fun y => (f y).re | ℱpos M] - fun y => (f y).re) μ :=
        integrable_condExp.sub hf_int.re
      change (eLpNorm (μ[fun y => (f y).re | ℱpos M] - fun y => (f y).re) 1 μ).toReal = _
      rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint,
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      rfl
  have him_int_tend : Tendsto (fun M : ℕ => ∫ x, ‖(μ[fun y => (f y).im | ℱ.F (M : ℤ)]) x - (f x).im‖ ∂μ)
      atTop (nhds 0) := by
    have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp him_tend
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h1.congr fun M => by
      have hint : Integrable (μ[fun y => (f y).im | ℱpos M] - fun y => (f y).im) μ :=
        integrable_condExp.sub hf_int.im
      change (eLpNorm (μ[fun y => (f y).im | ℱpos M] - fun y => (f y).im) 1 μ).toReal = _
      rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint,
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      rfl
  refine squeeze_zero (fun M => integral_nonneg fun _ => norm_nonneg _) (fun M => ?_)
    (by simpa using hre_int_tend.add him_int_tend)
  have hre_ce : (fun x => ((μ[f | ℱ.F (M : ℤ)]) x).re) =ᵐ[μ] μ[fun y => (f y).re | ℱ.F (M : ℤ)] :=
    Complex.reCLM.comp_condExp_comm (m := ℱ.F (M : ℤ)) hf_int
  have him_ce : (fun x => ((μ[f | ℱ.F (M : ℤ)]) x).im) =ᵐ[μ] μ[fun y => (f y).im | ℱ.F (M : ℤ)] :=
    Complex.imCLM.comp_condExp_comm (m := ℱ.F (M : ℤ)) hf_int
  have hint_lhs : Integrable (fun x => ‖(μ[f | ℱ.F (M : ℤ)]) x - f x‖) μ :=
    (integrable_condExp.sub hf_int).norm
  have hint_re : Integrable (fun x => ‖(μ[fun y => (f y).re | ℱ.F (M : ℤ)]) x - (f x).re‖) μ :=
    (integrable_condExp.sub hf_int.re).norm
  have hint_im : Integrable (fun x => ‖(μ[fun y => (f y).im | ℱ.F (M : ℤ)]) x - (f x).im‖) μ :=
    (integrable_condExp.sub hf_int.im).norm
  change ∫ x, ‖(μ[f | ℱ.F (M : ℤ)]) x - f x‖ ∂μ ≤
    (∫ x, ‖(μ[fun y => (f y).re | ℱ.F (M : ℤ)]) x - (f x).re‖ ∂μ) +
    (∫ x, ‖(μ[fun y => (f y).im | ℱ.F (M : ℤ)]) x - (f x).im‖ ∂μ)
  rw [← integral_add hint_re hint_im]
  refine integral_mono_ae hint_lhs (hint_re.add hint_im) ?_
  filter_upwards [hre_ce, him_ce] with x hrx hix
  have hdecomp : (μ[f | ℱ.F (M : ℤ)]) x - f x =
      (((μ[f | ℱ.F (M : ℤ)]) x).re - (f x).re : ℂ) +
      Complex.I * (((μ[f | ℱ.F (M : ℤ)]) x).im - (f x).im : ℂ) := by
    apply Complex.ext <;> simp
  calc
    ‖(μ[f | ℱ.F (M : ℤ)]) x - f x‖
      ≤ ‖(((μ[f | ℱ.F (M : ℤ)]) x).re - (f x).re : ℂ)‖ +
          ‖Complex.I * (((μ[f | ℱ.F (M : ℤ)]) x).im - (f x).im : ℂ)‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ = ‖((μ[f | ℱ.F (M : ℤ)]) x).re - (f x).re‖ +
          ‖((μ[f | ℱ.F (M : ℤ)]) x).im - (f x).im‖ := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real]
    _ = ‖(μ[fun y => (f y).re | ℱ.F (M : ℤ)]) x - (f x).re‖ +
          ‖(μ[fun y => (f y).im | ℱ.F (M : ℤ)]) x - (f x).im‖ := by
        rw [hrx, hix]

/-- Backward `L^2` (and hence `L^1`) martingale convergence via Hilbert-space orthogonal
projections `condExpL2` on `lpMeas ℂ ℂ (ℱ.F (-M)) 2 μ`. -/
lemma tendsto_integral_norm_condExp_backward
    {α : AbelianMPS G X μ} {φ : GroupHomZ G} (ℱ : CovariantFiltration α φ)
    {f : X → ℂ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun M : ℕ => ∫ x, ‖(μ[f | ℱ.F (-(M : ℤ))]) x - (μ[f | ℱ.tail]) x‖ ∂μ)
      atTop (nhds 0) := by
  rcases hf_bdd with ⟨C, hC⟩
  have hf_mem2 : MemLp f 2 μ :=
    MemLp.of_bound hf_meas.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun x => le_trans (hC x) (le_max_left C 0))
  let f2 : Lp ℂ 2 μ := hf_mem2.toLp f
  have htail_le : ℱ.tail ≤ mX := (iInf_le ℱ.F 0).trans (ℱ.F_le 0)
  let u : ℕ → Lp ℂ 2 μ := fun M => (condExpL2 ℂ ℂ (ℱ.F_le (-(M : ℤ))) f2 : Lp ℂ 2 μ)
  -- Orthogonal projection property: for `M ≤ N`, `u N ∈ lpMeas (F (-M))` and `u M - u N ⊥ u N`
  have hu_mem : ∀ {M N : ℕ}, M ≤ N → u N ∈ lpMeas ℂ ℂ (ℱ.F (-(M : ℤ))) 2 μ := by
    intro M N hMN
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact (lpMeas.aestronglyMeasurable (condExpL2 ℂ ℂ (ℱ.F_le (-(N : ℤ))) f2)).mono
      (ℱ.mono (by omega : -(N : ℤ) ≤ -(M : ℤ)))
  have hinner_eq : ∀ {M : ℕ} (h : Lp ℂ 2 μ),
      h ∈ lpMeas ℂ ℂ (ℱ.F (-(M : ℤ))) 2 μ → ⟪f2 - u M, h⟫_ℂ = 0 := by
    intro M h hh
    have h1 : ⟪f2, h⟫_ℂ = ⟪u M, h⟫_ℂ := by
      simpa [u] using (inner_condExpL2_eq_inner_fun (ℱ.F_le (-(M : ℤ))) f2 h
        (mem_lpMeas_iff_aestronglyMeasurable.mp hh)).symm
    rw [inner_sub_left, h1, sub_self]
  have hpyth : ∀ {M N : ℕ}, M ≤ N → ‖u M - u N‖ ^ 2 = ‖u M‖ ^ 2 - ‖u N‖ ^ 2 := by
    intro M N hMN
    have horth : ⟪u M - u N, u N⟫_ℂ = 0 := by
      have h1 := hinner_eq (M := M) (u N) (hu_mem hMN)
      have h2 := hinner_eq (M := N) (u N) (hu_mem le_rfl)
      have hsub : u M - u N = (f2 - u N) - (f2 - u M) := by abel
      rw [hsub, inner_sub_left, h2, h1, sub_self]
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u M - u N) (u N) horth
    have hsimp : u M - u N + u N = u M := sub_add_cancel _ _
    rw [hsimp] at hadd
    linarith
  have hnorm_anti : Antitone (fun M : ℕ => ‖u M‖ ^ 2) := by
    intro M N hMN
    have := hpyth hMN
    linarith [sq_nonneg ‖u M - u N‖]
  have hnorm_bdd : BddBelow (Set.range (fun M : ℕ => ‖u M‖ ^ 2)) :=
    ⟨0, by rintro _ ⟨M, rfl⟩; exact sq_nonneg _⟩
  have hnorm_tend : Tendsto (fun M : ℕ => ‖u M‖ ^ 2) atTop (nhds (⨅ M : ℕ, ‖u M‖ ^ 2)) :=
    tendsto_atTop_ciInf hnorm_anti hnorm_bdd
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc := Metric.cauchySeq_iff.mp hnorm_tend.cauchySeq (ε ^ 2) (pow_pos hε 2)
    obtain ⟨N₀, hN₀⟩ := hc
    refine ⟨N₀, fun M hM N hN => ?_⟩
    rw [dist_eq_norm]
    have hcase : ∀ a b, N₀ ≤ a → N₀ ≤ b → a ≤ b → ‖u a - u b‖ < ε := by
      intro a b ha hb hab
      have h1 := hpyth hab
      have h2 := hN₀ a ha b hb
      rw [Real.dist_eq, abs_of_nonneg (by linarith [sq_nonneg ‖u a - u b‖])] at h2
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
    rcases le_total M N with hMN | hNM
    · exact hcase M N hM hN hMN
    · rw [norm_sub_rev]; exact hcase N M hN hM hNM
  obtain ⟨v, hv_tend⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hL1_le_L2 : ∀ (w : Lp ℂ 2 μ), ∫ x, ‖(w : X → ℂ) x‖ ∂μ ≤ ‖w‖ := by
    intro w
    have hmem := Lp.memLp w
    have h12 : eLpNorm (w : X → ℂ) 1 μ ≤ eLpNorm (w : X → ℂ) 2 μ :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [Lp.norm_def w]
    have h1eq : ENNReal.ofReal (∫ x, ‖(w : X → ℂ) x‖ ∂μ) = eLpNorm (w : X → ℂ) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable,
        ofReal_integral_norm_eq_lintegral_eNorm
          (memLp_one_iff_integrable.mp (hmem.mono_exponent one_le_two))]
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), h1eq]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top w) h12
  have hv_in_tail : v ∈ lpMeas ℂ ℂ ℱ.tail 2 μ := by
    have hex : ∀ k : ℕ, ∃ M : ℕ, k ≤ M ∧ ‖u M - v‖ ≤ (1 / 2 : ℝ) ^ k := by
      intro k
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hv_tend ((1 / 2 : ℝ) ^ k) (by positivity)
      exact ⟨max N₀ k, le_max_right _ _, by simpa [dist_eq_norm] using (hN₀ (max N₀ k) (le_max_left _ _)).le⟩
    choose Mseq hMseq_ge hMseq_norm using hex
    let g : ℕ → X → ℂ := fun k => μ[f | ℱ.F (-(Mseq k : ℤ))]
    have hg_ae_u : ∀ k, (g k : X → ℂ) =ᵐ[μ] (u (Mseq k) : X → ℂ) := fun k =>
      (hf_mem2.condExpL2_ae_eq_condExp (ℱ.F_le (-(Mseq k : ℤ)))).symm
    have hg_sum : Summable (fun k : ℕ => ∫ x, ‖g k x - (v : X → ℂ) x‖ ∂μ) := by
      have hgeom : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
        (fun k => ?_) hgeom
      have h1 : ∫ x, ‖g k x - (v : X → ℂ) x‖ ∂μ =
          ∫ x, ‖(u (Mseq k) - v : Lp ℂ 2 μ) x‖ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hg_ae_u k, Lp.coeFn_sub (u (Mseq k)) v] with x hx1 hx2
        rw [hx1, hx2, Pi.sub_apply]
      rw [h1]
      exact le_trans (hL1_le_L2 (u (Mseq k) - v)) (hMseq_norm k)
    have hg_ae_tend : ∀ᵐ x ∂μ, Tendsto (fun k : ℕ => g k x) atTop (nhds ((v : X → ℂ) x)) := by
      have h0 := ae_tendsto_zero_of_summable_integral
        (fun k => ((stronglyMeasurable_condExp.mono (ℱ.F_le _)).sub (Lp.stronglyMeasurable v)).norm.measurable)
        (fun k x => norm_nonneg _)
        (fun k => (integrable_condExp.sub (memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent one_le_two))).norm)
        hg_sum
      filter_upwards [h0] with x hx
      rwa [tendsto_iff_norm_sub_tendsto_zero]
    let wRe : X → ℝ := fun x => EReal.toReal (limsup (fun k : ℕ => ((g k x).re : EReal)) atTop)
    let wIm : X → ℝ := fun x => EReal.toReal (limsup (fun k : ℕ => ((g k x).im : EReal)) atTop)
    let w : X → ℂ := fun x => (wRe x : ℂ) + Complex.I * (wIm x : ℂ)
    have hlimsup_shift : ∀ (seq : ℕ → EReal) (K : ℕ),
        limsup seq atTop = limsup (fun k => seq (k + K)) atTop := by
      intro seq K
      simp only [Filter.limsup_eq, Filter.eventually_atTop]
      congr 1; ext a; constructor
      · rintro ⟨N, hN⟩; exact ⟨N, fun k hk => hN (k + K) (by omega)⟩
      · rintro ⟨N, hN⟩
        refine ⟨N + K, fun k hk => ?_⟩
        have h1 := hN (k - K) (by omega)
        rwa [Nat.sub_add_cancel (by omega : K ≤ k)] at h1
    have hw_meas_m : ∀ m : ℤ, Measurable[ℱ.F m] w := by
      intro m
      let K : ℕ := (-m).toNat
      have hgk_meas : ∀ k : ℕ, Measurable[ℱ.F m] (g (k + K)) := fun k => by
        have hle : -(Mseq (k + K) : ℤ) ≤ m := by
          have := hMseq_ge (k + K)
          omega
        exact (stronglyMeasurable_condExp.mono (ℱ.mono hle)).measurable
      have hwRe_meas : Measurable[ℱ.F m] wRe := by
        have heq : wRe = fun x => EReal.toReal (limsup (fun k : ℕ => ((g (k + K) x).re : EReal)) atTop) := by
          ext x; exact congrArg EReal.toReal (hlimsup_shift _ K)
        rw [heq]
        exact measurable_ereal_toReal.comp
          (Measurable.limsup fun k =>
            continuous_coe_real_ereal.measurable.comp (Complex.continuous_re.measurable.comp (hgk_meas k)))
      have hwIm_meas : Measurable[ℱ.F m] wIm := by
        have heq : wIm = fun x => EReal.toReal (limsup (fun k : ℕ => ((g (k + K) x).im : EReal)) atTop) := by
          ext x; exact congrArg EReal.toReal (hlimsup_shift _ K)
        rw [heq]
        exact measurable_ereal_toReal.comp
          (Measurable.limsup fun k =>
            continuous_coe_real_ereal.measurable.comp (Complex.continuous_im.measurable.comp (hgk_meas k)))
      exact (Complex.continuous_ofReal.measurable.comp hwRe_meas).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hwIm_meas))
    have hw_meas_tail : Measurable[ℱ.tail] w := by
      intro s hs
      change MeasurableSet[⨅ m : ℤ, ℱ.F m] (w ⁻¹' s)
      rw [MeasurableSpace.measurableSet_iInf]
      exact fun m => hw_meas_m m hs
    have hw_ae_v : (v : X → ℂ) =ᵐ[μ] w := by
      filter_upwards [hg_ae_tend] with x hx
      have hre_t : Tendsto (fun k : ℕ => ((g k x).re : EReal)) atTop (nhds (((v : X → ℂ) x).re : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp ((Complex.continuous_re.tendsto _).comp hx)
      have him_t : Tendsto (fun k : ℕ => ((g k x).im : EReal)) atTop (nhds (((v : X → ℂ) x).im : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp ((Complex.continuous_im.tendsto _).comp hx)
      have hwRe_x : wRe x = ((v : X → ℂ) x).re := by
        simp [wRe, hre_t.limsup_eq]
      have hwIm_x : wIm x = ((v : X → ℂ) x).im := by
        simp [wIm, him_t.limsup_eq]
      apply Complex.ext <;> simp [w, hwRe_x, hwIm_x]
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact ⟨w, hw_meas_tail.stronglyMeasurable, hw_ae_v⟩
  have hv_eq : v = (condExpL2 ℂ ℂ htail_le f2 : Lp ℂ 2 μ) := by
    let Pf2 : Lp ℂ 2 μ := (condExpL2 ℂ ℂ htail_le f2 : Lp ℂ 2 μ)
    change v = Pf2
    have hdiff_mem : v - Pf2 ∈ lpMeas ℂ ℂ ℱ.tail 2 μ :=
      Submodule.sub_mem _ hv_in_tail (condExpL2 ℂ ℂ htail_le f2).2
    have horth : ∀ h ∈ lpMeas ℂ ℂ ℱ.tail 2 μ, ⟪f2 - v, h⟫_ℂ = 0 := by
      intro h hh
      have hseq0 : ∀ M : ℕ, ⟪f2 - u M, h⟫_ℂ = 0 := fun M =>
        hinner_eq h (by
          rw [mem_lpMeas_iff_aestronglyMeasurable] at hh ⊢
          exact hh.mono (iInf_le ℱ.F (-(M : ℤ))))
      have htend : Tendsto (fun M : ℕ => ⟪f2 - u M, h⟫_ℂ) atTop (nhds ⟪f2 - v, h⟫_ℂ) :=
        ((tendsto_const_nhds.sub hv_tend).inner tendsto_const_nhds)
      simp_rw [hseq0] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    have horth_ce : ∀ h ∈ lpMeas ℂ ℂ ℱ.tail 2 μ, ⟪f2 - Pf2, h⟫_ℂ = 0 := by
      intro h hh
      have h1 : ⟪f2, h⟫_ℂ = ⟪Pf2, h⟫_ℂ :=
        (inner_condExpL2_eq_inner_fun htail_le f2 h
          (mem_lpMeas_iff_aestronglyMeasurable.mp hh)).symm
      rw [inner_sub_left, h1, sub_self]
    have h0 : ⟪v - Pf2, v - Pf2⟫_ℂ = 0 := by
      have heq : v - Pf2 = (f2 - Pf2) - (f2 - v) := by abel
      calc
        ⟪v - Pf2, v - Pf2⟫_ℂ = ⟪(f2 - Pf2) - (f2 - v), v - Pf2⟫_ℂ := by rw [heq]
        _ = ⟪f2 - Pf2, v - Pf2⟫_ℂ - ⟪f2 - v, v - Pf2⟫_ℂ := inner_sub_left _ _ _
        _ = 0 := by rw [horth_ce _ hdiff_mem, horth _ hdiff_mem, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  refine squeeze_zero (fun M => integral_nonneg fun _ => norm_nonneg _) (fun M => ?_)
    (by simpa [hv_eq] using (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend))
  have h1 : ∫ x, ‖(μ[f | ℱ.F (-(M : ℤ))]) x - (μ[f | ℱ.tail]) x‖ ∂μ =
      ∫ x, ‖(u M - (condExpL2 ℂ ℂ htail_le f2 : Lp ℂ 2 μ) : Lp ℂ 2 μ) x‖ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(hf_mem2.condExpL2_ae_eq_condExp (ℱ.F_le (-(M : ℤ))) (𝕜 := ℂ)).symm,
      (hf_mem2.condExpL2_ae_eq_condExp htail_le (𝕜 := ℂ)).symm,
      Lp.coeFn_sub (u M) (condExpL2 ℂ ℂ htail_le f2 : Lp ℂ 2 μ)] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, Pi.sub_apply]
  rw [h1]
  exact hL1_le_L2 (u M - (condExpL2 ℂ ℂ htail_le f2 : Lp ℂ 2 μ))

end MartingaleConvergence

/-- Pointwise-bounded `m`-strongly-measurable modification of `μ[f | m]`, clamped outside `‖z‖ ≤ C`. -/
noncomputable def clampCondExp {X : Type*} (m : MeasurableSpace X) [mX : MeasurableSpace X]
    (μ : Measure X) (C : ℝ) (f : X → ℂ) : X → ℂ :=
  fun x => if ‖(μ[f | m]) x‖ ≤ C then (μ[f | m]) x else 0

lemma clampCondExp_stronglyMeasurable {X : Type*} (m : MeasurableSpace X) [mX : MeasurableSpace X]
    (μ : Measure X) (C : ℝ) (f : X → ℂ) :
    StronglyMeasurable[m] (clampCondExp m μ C f) := by
  unfold clampCondExp
  refine StronglyMeasurable.ite ?_ stronglyMeasurable_condExp stronglyMeasurable_const
  exact stronglyMeasurable_condExp.norm.measurable measurableSet_Iic

lemma clampCondExp_norm_le {X : Type*} (m : MeasurableSpace X) [mX : MeasurableSpace X]
    (μ : Measure X) {C : ℝ} (hC : 0 ≤ C) (f : X → ℂ) (x : X) :
    ‖clampCondExp m μ C f x‖ ≤ C := by
  unfold clampCondExp
  split_ifs with h
  · exact h
  · simpa using hC

lemma clampCondExp_ae_eq {X : Type*} (m : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} {C : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ C) :
    clampCondExp m μ C f =ᵐ[μ] μ[f | m] := by
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := m) (ae_of_all _ hf_bdd)] with x hx
  simp [clampCondExp, hx]

section MartingaleConvergence2

variable {G : Type*} [CommGroup G]
  {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Helper: replacing slot `l` by a sum `∑ t ∈ S, g t` splits `prodSeq` linearly. -/
lemma prodSeq_update_sum {k : ℕ} (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℂ) (l : Fin k)
    {ι : Type*} (S : Finset ι) (h : ι → X → ℂ) (x : X) (n : ℤ) :
    prodSeq T (Function.update f l (fun y => ∑ t ∈ S, h t y)) x n =
      ∑ t ∈ S, prodSeq T (Function.update f l (h t)) x n := by
  unfold prodSeq
  split_ifs with hn
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    simp [Finset.ne_of_mem_erase hm]
  · simp

/-- Helper: replacing slot `l` by a sum `∑ t ∈ S, g t` splits `twistedProdSeq` linearly. -/
lemma twistedProdSeq_update_sum {k d₀ : ℕ} (T : Fin k → X ≃ᵐ X) (i j : Fin k)
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (a b : Fin d₀)
    (f : Fin k → X → ℂ) (l : Fin k)
    {ι : Type*} (S : Finset ι) (h : ι → X → ℂ) (x : X) (n : ℤ) :
    twistedProdSeq T i j A a b (Function.update f l (fun y => ∑ t ∈ S, h t y)) x n =
      ∑ t ∈ S, twistedProdSeq T i j A a b (Function.update f l (h t)) x n := by
  unfold twistedProdSeq
  split_ifs with hn
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    simp [Finset.ne_of_mem_erase hm]
  · simp

/-- Helper: scaling slot `l` by `c : ℂ` scales `prodSeq` by `c`. -/
lemma prodSeq_update_const_mul {k : ℕ} (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℂ) (l : Fin k)
    (c : ℂ) (h : X → ℂ) (x : X) (n : ℤ) :
    prodSeq T (Function.update f l (fun y => c * h y)) x n =
      c * prodSeq T (Function.update f l h) x n := by
  unfold prodSeq
  split_ifs with hn
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self]
    have hrest :
        (∏ m ∈ Finset.univ.erase l,
          Function.update f l (fun y => c * h y) m (zpowMap (T m) n x)) =
        ∏ m ∈ Finset.univ.erase l, Function.update f l h m (zpowMap (T m) n x) :=
      Finset.prod_congr rfl fun m hm => by simp [Finset.ne_of_mem_erase hm]
    rw [hrest]; ring
  · simp

/-- Helper: scaling slot `l` by `c : ℂ` scales `twistedProdSeq` by `c`. -/
lemma twistedProdSeq_update_const_mul {k d₀ : ℕ} (T : Fin k → X ≃ᵐ X) (i j : Fin k)
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (a b : Fin d₀)
    (f : Fin k → X → ℂ) (l : Fin k) (c : ℂ) (h : X → ℂ) (x : X) (n : ℤ) :
    twistedProdSeq T i j A a b (Function.update f l (fun y => c * h y)) x n =
      c * twistedProdSeq T i j A a b (Function.update f l h) x n := by
  unfold twistedProdSeq
  split_ifs with hn
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self]
    have hrest :
        (∏ m ∈ Finset.univ.erase l,
          Function.update f l (fun y => c * h y) m (zpowMap (T m) n x)) =
        ∏ m ∈ Finset.univ.erase l, Function.update f l h m (zpowMap (T m) n x) :=
      Finset.prod_congr rfl fun m hm => by simp [Finset.ne_of_mem_erase hm]
    rw [hrest]; ring
  · simp

/-- Helper: scaling every slot `f m` by `c m : ℂ` scales `prodSeq` by `∏ m, c m`. -/
lemma prodSeq_const_mul {k : ℕ} (T : Fin k → X ≃ᵐ X) (c : Fin k → ℂ)
    (f : Fin k → X → ℂ) (x : X) (n : ℤ) :
    prodSeq T (fun m y => c m * f m y) x n = (∏ m : Fin k, c m) * prodSeq T f x n := by
  unfold prodSeq
  split_ifs with hn
  · rw [Finset.prod_mul_distrib]
  · simp

/-- Helper: scaling every slot `f m` by `c m : ℂ` scales `twistedProdSeq` by `∏ m, c m`. -/
lemma twistedProdSeq_const_mul {k d₀ : ℕ} (T : Fin k → X ≃ᵐ X) (i j : Fin k)
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (a b : Fin d₀)
    (c : Fin k → ℂ) (f : Fin k → X → ℂ) (x : X) (n : ℤ) :
    twistedProdSeq T i j A a b (fun m y => c m * f m y) x n =
      (∏ m : Fin k, c m) * twistedProdSeq T i j A a b f x n := by
  unfold twistedProdSeq
  split_ifs with hn
  · rw [Finset.prod_mul_distrib]; ring
  · simp

/-- Helper: difference of `prodSeq` when changing only slot `l` is bounded by `|h₁(T_l^n x) - h₂(T_l^n x)|`
when all other slots are `1`-bounded. -/
lemma norm_prodSeq_update_sub_le {k : ℕ} (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℂ)
    (l : Fin k) (hf_bdd : ∀ m, m ≠ l → ∀ x, ‖f m x‖ ≤ 1)
    (h₁ h₂ : X → ℂ) (x : X) {n : ℤ} (hn : 1 ≤ n) :
    ‖prodSeq T (Function.update f l h₁) x n - prodSeq T (Function.update f l h₂) x n‖ ≤
      ‖h₁ (zpowMap (T l) n x) - h₂ (zpowMap (T l) n x)‖ := by
  unfold prodSeq
  simp only [hn, ↓reduceIte]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  simp only [Function.update_self]
  have hrest :
      (∏ m ∈ Finset.univ.erase l, Function.update f l h₁ m (zpowMap (T m) n x)) =
      ∏ m ∈ Finset.univ.erase l, Function.update f l h₂ m (zpowMap (T m) n x) :=
    Finset.prod_congr rfl fun m hm => by simp [Finset.ne_of_mem_erase hm]
  rw [hrest, ← sub_mul, norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  calc
    ∏ m ∈ Finset.univ.erase l, ‖Function.update f l h₂ m (zpowMap (T m) n x)‖
      ≤ ∏ _m ∈ Finset.univ.erase l, (1 : ℝ) := by
        gcongr with m hm
        have hne : m ≠ l := Finset.ne_of_mem_erase hm
        simp only [Function.update_of_ne hne]
        exact hf_bdd m hne _
    _ = 1 := by simp

/-- Helper: difference of `twistedProdSeq` when changing only slot `l` is bounded by
`|h₁(T_l^n x) - h₂(T_l^n x)|` when all other slots are `1`-bounded. -/
lemma norm_twistedProdSeq_update_sub_le {k d₀ : ℕ} (T : Fin k → X ≃ᵐ X) (i j : Fin k)
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (a b : Fin d₀)
    (f : Fin k → X → ℂ) (l : Fin k) (hf_bdd : ∀ m, m ≠ l → ∀ x, ‖f m x‖ ≤ 1)
    (h₁ h₂ : X → ℂ) (x : X) {n : ℤ} (hn : 1 ≤ n) :
    ‖twistedProdSeq T i j A a b (Function.update f l h₁) x n -
      twistedProdSeq T i j A a b (Function.update f l h₂) x n‖ ≤
      ‖h₁ (zpowMap (T l) n x) - h₂ (zpowMap (T l) n x)‖ := by
  unfold twistedProdSeq
  simp only [hn, ↓reduceIte]
  rw [← mul_sub, norm_mul]
  have hu := norm_unitary_entry_le_one
    (cocycleIterate ((T j).symm.trans (T i)) A n.toNat (zpowMap (T j) n x)) a b
  have hp : ‖(∏ m : Fin k, Function.update f l h₁ m (zpowMap (T m) n x)) -
      (∏ m : Fin k, Function.update f l h₂ m (zpowMap (T m) n x))‖ ≤
      ‖h₁ (zpowMap (T l) n x) - h₂ (zpowMap (T l) n x)‖ := by
    have := norm_prodSeq_update_sub_le T f l hf_bdd h₁ h₂ x hn
    simpa [prodSeq, hn] using this
  calc
    ‖(cocycleIterate ((T j).symm.trans (T i)) A n.toNat (zpowMap (T j) n x)).1 a b‖ *
        ‖(∏ m : Fin k, Function.update f l h₁ m (zpowMap (T m) n x)) -
          (∏ m : Fin k, Function.update f l h₂ m (zpowMap (T m) n x))‖
      ≤ 1 * ‖h₁ (zpowMap (T l) n x) - h₂ (zpowMap (T l) n x)‖ :=
        mul_le_mul hu hp (norm_nonneg _) zero_le_one
    _ = ‖h₁ (zpowMap (T l) n x) - h₂ (zpowMap (T l) n x)‖ := one_mul _

/-- Helper: given `f_l` (`1`-bounded, `StronglyMeasurable[ℱ.join]`, `μ[f_l | ℱ.tail] =ᵐ 0`),
produces a sequence of finite sums of `2`-bounded martingale differences `d_j` with
`∑_j ∫ ‖f_l - d_j‖ < ∞`. -/
lemma exists_martingale_diff_approx
    {α : AbelianMPS G X μ} {φ : GroupHomZ G} (ℱ : CovariantFiltration α φ)
    {fl : X → ℂ} (hfl_sm : StronglyMeasurable[ℱ.join] fl)
    (hfl_bdd : ∀ x, ‖fl x‖ ≤ 1)
    (hfl_tail : μ[fl | ℱ.tail] =ᵐ[μ] 0) :
    ∃ (Mseq : ℕ → ℕ),
      let d_step : ℤ → X → ℂ := fun m x =>
        clampCondExp (ℱ.F m) μ 1 fl x - clampCondExp (ℱ.F (m - 1)) μ 1 fl x
      let d_approx : ℕ → X → ℂ := fun j x =>
        ∑ m ∈ Finset.Icc (-(Mseq j : ℤ) + 1) (Mseq j : ℤ), d_step m x
      (∀ m : ℤ, IsMartingaleDiff ℱ m (d_step m)) ∧
      (∀ m : ℤ, ∀ x, ‖d_step m x‖ ≤ 2) ∧
      Summable (fun j : ℕ => ∫ x, ‖fl x - d_approx j x‖ ∂μ) := by
  have hfl_meas : Measurable fl := (hfl_sm.mono (iSup_le ℱ.F_le)).measurable
  have hfl_int : Integrable fl μ :=
    Integrable.of_bound hfl_meas.aestronglyMeasurable 1 (ae_of_all _ hfl_bdd)
  let d_step : ℤ → X → ℂ := fun m x =>
    clampCondExp (ℱ.F m) μ 1 fl x - clampCondExp (ℱ.F (m - 1)) μ 1 fl x
  have hd_step_md : ∀ m : ℤ, IsMartingaleDiff ℱ m (d_step m) := by
    intro m
    refine ⟨?_, ⟨2, fun x => ?_⟩, ?_⟩
    · exact (clampCondExp_stronglyMeasurable (ℱ.F m) μ 1 fl).sub
        ((clampCondExp_stronglyMeasurable (ℱ.F (m - 1)) μ 1 fl).mono (ℱ.mono (by omega)))
    · calc
        ‖d_step m x‖ ≤ ‖clampCondExp (ℱ.F m) μ 1 fl x‖ + ‖clampCondExp (ℱ.F (m - 1)) μ 1 fl x‖ :=
          norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (clampCondExp_norm_le _ μ zero_le_one fl x)
            (clampCondExp_norm_le _ μ zero_le_one fl x)
        _ = 2 := by norm_num
    · have hae : d_step m =ᵐ[μ] μ[fl | ℱ.F m] - μ[fl | ℱ.F (m - 1)] := by
        filter_upwards [clampCondExp_ae_eq (ℱ.F m) hfl_bdd,
          clampCondExp_ae_eq (ℱ.F (m - 1)) hfl_bdd] with x h1 h2
        simp [d_step, h1, h2]
      calc
        μ[d_step m | ℱ.F (m - 1)]
          =ᵐ[μ] μ[μ[fl | ℱ.F m] - μ[fl | ℱ.F (m - 1)] | ℱ.F (m - 1)] :=
            condExp_congr_ae hae
        _ =ᵐ[μ] μ[μ[fl | ℱ.F m] | ℱ.F (m - 1)] - μ[μ[fl | ℱ.F (m - 1)] | ℱ.F (m - 1)] :=
            condExp_sub integrable_condExp integrable_condExp _
        _ =ᵐ[μ] μ[fl | ℱ.F (m - 1)] - μ[fl | ℱ.F (m - 1)] := by
            filter_upwards [condExp_condExp_of_le (f := fl) (ℱ.mono (by omega : m - 1 ≤ m)) (ℱ.F_le m),
              condExp_condExp_of_le (f := fl) le_rfl (ℱ.F_le (m - 1))] with x h1 h2
            simp only [Pi.sub_apply, h1, h2]
        _ =ᵐ[μ] 0 := ae_of_all _ fun x => sub_self _
  have hd_step_bdd : ∀ m x, ‖d_step m x‖ ≤ 2 := fun m x => by
    calc
      ‖d_step m x‖ ≤ ‖clampCondExp (ℱ.F m) μ 1 fl x‖ + ‖clampCondExp (ℱ.F (m - 1)) μ 1 fl x‖ :=
        norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (clampCondExp_norm_le _ μ zero_le_one fl x)
          (clampCondExp_norm_le _ μ zero_le_one fl x)
      _ = 2 := by norm_num
  have htelescope : ∀ (M : ℕ) (x : X),
      ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ), d_step m x =
        clampCondExp (ℱ.F (M : ℤ)) μ 1 fl x - clampCondExp (ℱ.F (-(M : ℤ))) μ 1 fl x := by
    intro M x
    induction M with
    | zero =>
      simp
    | succ M ih =>
      have hdisj1 : (-(M + 1 : ℕ) + 1 : ℤ) ∉ Finset.Icc (-(M : ℤ) + 1) (M : ℤ) := by
        simp only [Finset.mem_Icc]; push_cast; omega
      have hdisj2 : ((M + 1 : ℕ) : ℤ) ∉ insert (-(M + 1 : ℕ) + 1 : ℤ)
          (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
      have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ) + 1) ((M + 1 : ℕ) : ℤ) =
          insert ((M + 1 : ℕ) : ℤ)
            (insert (-((M + 1 : ℕ) : ℤ) + 1) (Finset.Icc (-(M : ℤ) + 1) (M : ℤ))) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
      rw [hset, Finset.sum_insert hdisj2, Finset.sum_insert hdisj1, ih]
      have h1 : ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) := by push_cast; ring
      have h2 : (-((M + 1 : ℕ) : ℤ) + 1) = -(M : ℤ) := by push_cast; ring
      have h3 : (-((M + 1 : ℕ) : ℤ) + 1) - 1 = -((M + 1 : ℕ) : ℤ) := by push_cast; ring
      simp only [d_step, h1, h3]
      rw [h2]
      ring
  have hfwd := tendsto_integral_norm_condExp_forward ℱ hfl_sm ⟨1, hfl_bdd⟩
  have hbwd := tendsto_integral_norm_condExp_backward ℱ hfl_meas ⟨1, hfl_bdd⟩
  have htot : Tendsto (fun M : ℕ =>
      ∫ x, ‖fl x - ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ), d_step m x‖ ∂μ) atTop (nhds 0) := by
    refine squeeze_zero (fun M => integral_nonneg fun _ => norm_nonneg _) (fun M => ?_)
      (by simpa using hfwd.add hbwd)
    have hae_eq : (fun x => ‖fl x - ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ), d_step m x‖) =ᵐ[μ]
        fun x => ‖fl x - ((μ[fl | ℱ.F (M : ℤ)]) x - (μ[fl | ℱ.F (-(M : ℤ))]) x)‖ := by
      filter_upwards [clampCondExp_ae_eq (ℱ.F (M : ℤ)) hfl_bdd,
        clampCondExp_ae_eq (ℱ.F (-(M : ℤ))) hfl_bdd] with x h1 h2
      rw [htelescope M x, h1, h2]
    rw [integral_congr_ae hae_eq]
    have hint1 : Integrable (fun x => ‖(μ[fl | ℱ.F (M : ℤ)]) x - fl x‖) μ :=
      (integrable_condExp.sub hfl_int).norm
    have hint2 : Integrable (fun x => ‖(μ[fl | ℱ.F (-(M : ℤ))]) x - (μ[fl | ℱ.tail]) x‖) μ :=
      (integrable_condExp.sub integrable_condExp).norm
    have hint_lhs : Integrable (fun x =>
        ‖fl x - ((μ[fl | ℱ.F (M : ℤ)]) x - (μ[fl | ℱ.F (-(M : ℤ))]) x)‖) μ :=
      (hfl_int.sub (integrable_condExp.sub integrable_condExp)).norm
    rw [← integral_add hint1 hint2]
    refine integral_mono_ae hint_lhs (hint1.add hint2) ?_
    filter_upwards [hfl_tail] with x hx
    have hrew : fl x - ((μ[fl | ℱ.F (M : ℤ)]) x - (μ[fl | ℱ.F (-(M : ℤ))]) x) =
        (fl x - (μ[fl | ℱ.F (M : ℤ)]) x) + ((μ[fl | ℱ.F (-(M : ℤ))]) x - (μ[fl | ℱ.tail]) x) := by
      have hx0 : (μ[fl | ℱ.tail]) x = 0 := hx
      rw [hx0]; ring
    have hrev : ‖fl x - (μ[fl | ℱ.F (M : ℤ)]) x‖ = ‖(μ[fl | ℱ.F (M : ℤ)]) x - fl x‖ :=
      norm_sub_rev _ _
    have htri := norm_add_le (fl x - (μ[fl | ℱ.F (M : ℤ)]) x)
      ((μ[fl | ℱ.F (-(M : ℤ))]) x - (μ[fl | ℱ.tail]) x)
    rw [← hrew, hrev] at htri
    exact htri
  have hex : ∀ j : ℕ, ∃ M : ℕ,
      ∫ x, ‖fl x - ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ), d_step m x‖ ∂μ ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htot ((1 / 2 : ℝ) ^ j) (by positivity)
    refine ⟨M, ?_⟩
    have h1 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h1
    exact h1.le
  choose Mseq hMseq using hex
  refine ⟨Mseq, hd_step_md, hd_step_bdd, ?_⟩
  exact Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) hMseq
    (summable_geometric_of_lt_one (by positivity) (by norm_num))

/-- **Theorem 2(b) — Untwisted pointwise tail reduction**. -/
theorem theorem2b_tail_reduction_untwisted
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
    (φ : GroupHomZ G) (hφ : IsLTransverse T l φ)
    (ℱ : CovariantFiltration α φ)
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_sm : StronglyMeasurable[ℱ.join] (f l))
    (hfl_tail : μ[f l | ℱ.tail] =ᵐ[μ] 0)
    (hHK : HostKraLocalCriterion) :
    (∀ᵐ x ∂μ,
      (∀ s : ℕ, 1 ≤ s →
        Tendsto (fun N : ℕ =>
          gowersNorm (s + 1) N (truncSeq N (prodSeq (fun m => α.act (T m)) f x)))
          atTop (nhds 0)) ∧
      (∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ =>
          multAvg (fun n => w (n : ℤ)) (prodSeq (fun m => α.act (T m)) f x) N)
          atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (prodSeq (fun m => α.act (T m)) f x) N)
        atTop (nhds 0)) := by
  -- Rescale every slot `f m` to be `1`-bounded
  choose C₀ hC₀ using hf_bdd
  let c : Fin (k + 1) → ℝ := fun m => max (C₀ m) 1
  have hc_pos : ∀ m, 0 < c m := fun m => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let f' : Fin (k + 1) → X → ℂ := fun m x => ((c m)⁻¹ : ℂ) * f m x
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => measurable_const.mul (hf_meas m)
  have hf'_bdd : ∀ m x, ‖f' m x‖ ≤ 1 := fun m x => by
    simp only [f', norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hc_pos m).le]
    rw [inv_mul_le_iff₀ (hc_pos m), mul_one]
    exact le_trans (hC₀ m x) (le_max_left _ _)
  have hf'l_sm : StronglyMeasurable[ℱ.join] (f' l) := hfl_sm.const_mul _
  have hf'l_tail : μ[f' l | ℱ.tail] =ᵐ[μ] 0 := by
    filter_upwards [condExp_smul ((c l)⁻¹ : ℂ) (f l) ℱ.tail, hfl_tail] with x h1 h2
    have hsmul : f' l = ((c l)⁻¹ : ℂ) • f l := rfl
    rw [hsmul]
    change (μ[((c l)⁻¹ : ℂ) • f l | ℱ.tail]) x = 0
    rw [h1, Pi.smul_apply]
    change ((c l)⁻¹ : ℂ) * (μ[f l | ℱ.tail]) x = 0
    rw [h2]; simp
  have hf_eq_scale : ∀ x n,
      prodSeq (fun m => α.act (T m)) f x n =
        (∏ m : Fin (k + 1), (c m : ℂ)) * prodSeq (fun m => α.act (T m)) f' x n := by
    intro x n
    rw [← prodSeq_const_mul]
    congr 1
    funext m y
    have hne : (c m : ℂ) ≠ 0 := by exact_mod_cast (hc_pos m).ne'
    simp [f', mul_inv_cancel_left₀ hne]
  -- Reduce to `1`-bounded `f'`
  suffices h' :
      (∀ᵐ x ∂μ, VanishesGowersAndNil (prodSeq (fun m => α.act (T m)) f' x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (prodSeq (fun m => α.act (T m)) f' x) N)
          atTop (nhds 0)) by
    refine ⟨?_, fun w hw => ?_⟩
    · filter_upwards [h'.1] with x hx
      have heq : prodSeq (fun m => α.act (T m)) f x =
          fun n => (∏ m : Fin (k + 1), (c m : ℂ)) * prodSeq (fun m => α.act (T m)) f' x n :=
        funext (hf_eq_scale x)
      rw [heq]
      exact hx.const_mul _
    · filter_upwards [h'.2 w hw] with x hx
      have heq : prodSeq (fun m => α.act (T m)) f x =
          fun n => (∏ m : Fin (k + 1), (c m : ℂ)) * prodSeq (fun m => α.act (T m)) f' x n :=
        funext (hf_eq_scale x)
      rw [heq]
      simp_rw [multAvg_const_mul]
      simpa using hx.const_mul (∏ m : Fin (k + 1), (c m : ℂ))
  -- Now prove for `1`-bounded `f'` using `exists_martingale_diff_approx` + `l1_approx_transfer_gowers_and_nil`
  obtain ⟨Mseq, hd_step_md, hd_step_bdd, hsum_err⟩ :=
    exists_martingale_diff_approx ℱ hf'l_sm (hf'_bdd l) hf'l_tail
  let d_step : ℤ → X → ℂ := fun m x =>
    clampCondExp (ℱ.F m) μ 1 (f' l) x - clampCondExp (ℱ.F (m - 1)) μ 1 (f' l) x
  let d_approx : ℕ → X → ℂ := fun j x =>
    ∑ m ∈ Finset.Icc (-(Mseq j : ℤ) + 1) (Mseq j : ℤ), d_step m x
  let g_seq : ℕ → X → ℤ → ℂ := fun j =>
    prodSeq (fun m => α.act (T m)) (Function.update f' l (d_approx j))
  -- Each `d_step m` satisfies conclusions (after scaling by `1/2` to be `1`-bounded)
  have hstep_ok : ∀ m : ℤ,
      (∀ᵐ x ∂μ, VanishesGowersAndNil
          (prodSeq (fun q => α.act (T q)) (Function.update f' l (d_step m)) x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
          multAvg w (prodSeq (fun q => α.act (T q)) (Function.update f' l (d_step m)) x) N)
          atTop (nhds 0)) := by
    intro m
    let d_half : X → ℂ := fun x => (2⁻¹ : ℂ) * d_step m x
    have hdh_md : IsMartingaleDiff ℱ m d_half := by
      rcases hd_step_md m with ⟨hsm, ⟨Cd, hCd⟩, hce⟩
      refine ⟨hsm.const_mul _, ⟨Cd / 2, fun x => ?_⟩, ?_⟩
      · simp only [d_half, norm_mul, norm_inv, Complex.norm_ofNat]
        linarith [hCd x]
      · filter_upwards [condExp_smul (2⁻¹ : ℂ) (d_step m) (ℱ.F (m - 1)), hce] with x h1 h2
        have hsmul : d_half = (2⁻¹ : ℂ) • d_step m := rfl
        rw [hsmul]
        change (μ[(2⁻¹ : ℂ) • d_step m | ℱ.F (m - 1)]) x = 0
        rw [h1, Pi.smul_apply]
        change (2⁻¹ : ℂ) * (μ[d_step m | ℱ.F (m - 1)]) x = 0
        rw [h2]; simp
    have hdh_meas : Measurable d_half := (hdh_md.1.mono (ℱ.F_le m)).measurable
    have hdh_bdd : ∀ x, ‖d_half x‖ ≤ 1 := fun x => by
      simp only [d_half, norm_mul, norm_inv, Complex.norm_ofNat]
      linarith [hd_step_bdd m x]
    have hres := martingale_diff_conclusions_untwisted α T l φ hφ ℱ
      (Function.update f' l d_half)
      (fun q => by by_cases hq : q = l; subst hq; simpa using hdh_meas; simpa [hq] using hf'_meas q)
      (fun q x => by by_cases hq : q = l; subst hq; simpa using hdh_bdd x; simpa [hq] using hf'_bdd q x)
      (by simpa using hdh_md) hHK
    have hscale : ∀ x n,
        prodSeq (fun q => α.act (T q)) (Function.update f' l (d_step m)) x n =
          (2 : ℂ) * prodSeq (fun q => α.act (T q)) (Function.update f' l d_half) x n := by
      intro x n
      rw [← prodSeq_update_const_mul]
      congr 2; funext y; simp [d_half]
    refine ⟨?_, fun w ⟨W₀, hW₀⟩ => ?_⟩
    · filter_upwards [hres.1] with x hx
      rw [show prodSeq (fun q => α.act (T q)) (Function.update f' l (d_step m)) x =
        fun n => (2 : ℂ) * prodSeq (fun q => α.act (T q)) (Function.update f' l d_half) x n from
          funext (hscale x)]
      exact hx.const_mul 2
    · set W := max W₀ 1
      have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let w' : ℕ → ℂ := fun n => ((W : ℂ)⁻¹) * w n
      have hw' : ∀ n, ‖w' n‖ ≤ 1 := fun n => by
        simp only [w', norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hW_pos.le]
        rw [inv_mul_le_iff₀ hW_pos, mul_one]
        exact le_trans (hW₀ n) (le_max_left _ _)
      filter_upwards [hres.2 w' hw'] with x hx
      have heq : (fun N => multAvg w (prodSeq (fun q => α.act (T q)) (Function.update f' l (d_step m)) x) N) =
          fun N => ((2 : ℂ) * (W : ℂ)) *
            multAvg w' (prodSeq (fun q => α.act (T q)) (Function.update f' l d_half) x) N := by
        ext N
        have hWne : (W : ℂ) ≠ 0 := by exact_mod_cast hW_pos.ne'
        unfold multAvg
        split_ifs
        · simp
        · simp_rw [hscale x, w']
          have hsum :
              ∑ n ∈ Finset.Icc 1 N,
                w n * ((2 : ℂ) * prodSeq (fun q => α.act (T q)) (Function.update f' l d_half) x (n : ℤ)) =
              ((2 : ℂ) * (W : ℂ)) *
                ∑ n ∈ Finset.Icc 1 N,
                  ((W : ℂ)⁻¹ * w n) * prodSeq (fun q => α.act (T q)) (Function.update f' l d_half) x (n : ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            field_simp [hWne]
          rw [hsum]; ring
      rw [heq]
      simpa using hx.const_mul ((2 : ℂ) * (W : ℂ))
  -- Apply `l1_approx_transfer_gowers_and_nil`
  have htr := l1_approx_transfer_gowers_and_nil (α.mp (T l)) zero_le_one
    (fun x n => norm_prodSeq_le (fun m => α.act (T m)) hf'_bdd x n)
    (g_seq := g_seq)
    (e := fun j x => ‖f' l x - d_approx j x‖)
    (fun _ _ => norm_nonneg _)
    (fun j => by
      have hd_meas : Measurable (d_approx j) :=
        Finset.measurable_sum _ fun m _ => ((hd_step_md m).1.mono (ℱ.F_le m)).measurable
      have hd_bdd : ∀ x, ‖d_approx j x‖ ≤
          ((Finset.Icc (-(Mseq j : ℤ) + 1) (Mseq j : ℤ)).card : ℝ) * 2 := fun x =>
        le_trans (norm_sum_le _ _)
          (le_trans (Finset.sum_le_sum fun m _ => hd_step_bdd m x) (by simp))
      exact Integrable.of_bound ((hf'_meas l).sub hd_meas).norm.aestronglyMeasurable
        (1 + ((Finset.Icc (-(Mseq j : ℤ) + 1) (Mseq j : ℤ)).card : ℝ) * 2)
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact le_trans (norm_sub_le _ _) (add_le_add (hf'_bdd l x) (hd_bdd x))))
    hsum_err
    (fun j x n hn => by
      have hupd : Function.update f' l (f' l) = f' := Function.update_eq_self l f'
      conv_lhs => rw [← hupd]
      exact norm_prodSeq_update_sub_le (fun m => α.act (T m)) f' l
        (fun m _ y => hf'_bdd m y) (f' l) (d_approx j) x (by omega))
  refine ⟨htr.1 fun j => ?_, fun w hw => htr.2 w hw fun j => ?_⟩
  · have hall : ∀ᵐ x ∂μ, ∀ m ∈ Finset.Icc (-(Mseq j : ℤ) + 1) (Mseq j : ℤ),
        VanishesGowersAndNil (prodSeq (fun q => α.act (T q)) (Function.update f' l (d_step m)) x) :=
      ae_ball_iff (Finset.countable_toSet _) |>.mpr fun m _ => (hstep_ok m).1
    filter_upwards [hall] with x hx
    have hfun : g_seq j x = fun n =>
        ∑ m ∈ Finset.Icc (-(Mseq j : ℤ) + 1) (Mseq j : ℤ),
          prodSeq (fun q => α.act (T q)) (Function.update f' l (d_step m)) x n :=
      funext fun n => prodSeq_update_sum _ f' l _ d_step x n
    rw [hfun]
    exact VanishesGowersAndNil.finset_sum _ hx
  · have hall : ∀ᵐ x ∂μ, ∀ m ∈ Finset.Icc (-(Mseq j : ℤ) + 1) (Mseq j : ℤ),
        Tendsto (fun N : ℕ =>
          multAvg w (prodSeq (fun q => α.act (T q)) (Function.update f' l (d_step m)) x) N)
          atTop (nhds 0) :=
      ae_ball_iff (Finset.countable_toSet _) |>.mpr fun m _ => (hstep_ok m).2 w hw
    filter_upwards [hall] with x hx
    have hfun : g_seq j x = fun n =>
        ∑ m ∈ Finset.Icc (-(Mseq j : ℤ) + 1) (Mseq j : ℤ),
          prodSeq (fun q => α.act (T q)) (Function.update f' l (d_step m)) x n :=
      funext fun n => prodSeq_update_sum _ f' l _ d_step x n
    rw [hfun]
    simp_rw [multAvg_finset_sum]
    simpa using tendsto_finset_sum_normed fun m hm => hx m hm

/-- **Theorem 2(b) — One-ratio unitary-cocycle twisted pointwise tail reduction**. -/
theorem theorem2b_tail_reduction_twisted
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k d₀ : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (φ : GroupHomZ G) (hφ : IsLTransverse T l φ)
    (ℱ : CovariantFiltration α φ)
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A)
    (a b : Fin d₀)
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_sm : StronglyMeasurable[ℱ.join] (f l))
    (hfl_tail : μ[f l | ℱ.tail] =ᵐ[μ] 0)
    (hHK : HostKraLocalCriterion) :
    (∀ᵐ x ∂μ,
      (∀ s : ℕ, 1 ≤ s →
        Tendsto (fun N : ℕ =>
          gowersNorm (s + 1) N
            (truncSeq N (twistedProdSeq (fun m => α.act (T m)) i j A a b f x)))
          atTop (nhds 0)) ∧
      (∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ =>
          multAvg (fun n => w (n : ℤ))
            (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N)
          atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
      ∀ᵐ x ∂μ, Tendsto
        (fun N : ℕ => multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N)
        atTop (nhds 0)) := by
  choose C₀ hC₀ using hf_bdd
  let c : Fin (k + 1) → ℝ := fun m => max (C₀ m) 1
  have hc_pos : ∀ m, 0 < c m := fun m => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let f' : Fin (k + 1) → X → ℂ := fun m x => ((c m)⁻¹ : ℂ) * f m x
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => measurable_const.mul (hf_meas m)
  have hf'_bdd : ∀ m x, ‖f' m x‖ ≤ 1 := fun m x => by
    simp only [f', norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hc_pos m).le]
    rw [inv_mul_le_iff₀ (hc_pos m), mul_one]
    exact le_trans (hC₀ m x) (le_max_left _ _)
  have hf'l_sm : StronglyMeasurable[ℱ.join] (f' l) := hfl_sm.const_mul _
  have hf'l_tail : μ[f' l | ℱ.tail] =ᵐ[μ] 0 := by
    filter_upwards [condExp_smul ((c l)⁻¹ : ℂ) (f l) ℱ.tail, hfl_tail] with x h1 h2
    have hsmul : f' l = ((c l)⁻¹ : ℂ) • f l := rfl
    rw [hsmul]
    change (μ[((c l)⁻¹ : ℂ) • f l | ℱ.tail]) x = 0
    rw [h1, Pi.smul_apply]
    change ((c l)⁻¹ : ℂ) * (μ[f l | ℱ.tail]) x = 0
    rw [h2]; simp
  have hf_eq_scale : ∀ x n,
      twistedProdSeq (fun m => α.act (T m)) i j A a b f x n =
        (∏ m : Fin (k + 1), (c m : ℂ)) *
          twistedProdSeq (fun m => α.act (T m)) i j A a b f' x n := by
    intro x n
    rw [← twistedProdSeq_const_mul]
    congr 1
    funext m y
    have hne : (c m : ℂ) ≠ 0 := by exact_mod_cast (hc_pos m).ne'
    simp [f', mul_inv_cancel_left₀ hne]
  suffices h' :
      (∀ᵐ x ∂μ, VanishesGowersAndNil (twistedProdSeq (fun m => α.act (T m)) i j A a b f' x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto
          (fun N : ℕ => multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f' x) N)
          atTop (nhds 0)) by
    refine ⟨?_, fun w hw => ?_⟩
    · filter_upwards [h'.1] with x hx
      have heq : twistedProdSeq (fun m => α.act (T m)) i j A a b f x =
          fun n => (∏ m : Fin (k + 1), (c m : ℂ)) *
            twistedProdSeq (fun m => α.act (T m)) i j A a b f' x n :=
        funext (hf_eq_scale x)
      rw [heq]
      exact hx.const_mul _
    · filter_upwards [h'.2 w hw] with x hx
      have heq : twistedProdSeq (fun m => α.act (T m)) i j A a b f x =
          fun n => (∏ m : Fin (k + 1), (c m : ℂ)) *
            twistedProdSeq (fun m => α.act (T m)) i j A a b f' x n :=
        funext (hf_eq_scale x)
      rw [heq]
      simp_rw [multAvg_const_mul]
      simpa using hx.const_mul (∏ m : Fin (k + 1), (c m : ℂ))
  obtain ⟨Mseq, hd_step_md, hd_step_bdd, hsum_err⟩ :=
    exists_martingale_diff_approx ℱ hf'l_sm (hf'_bdd l) hf'l_tail
  let d_step : ℤ → X → ℂ := fun m x =>
    clampCondExp (ℱ.F m) μ 1 (f' l) x - clampCondExp (ℱ.F (m - 1)) μ 1 (f' l) x
  let d_approx : ℕ → X → ℂ := fun t x =>
    ∑ m ∈ Finset.Icc (-(Mseq t : ℤ) + 1) (Mseq t : ℤ), d_step m x
  let g_seq : ℕ → X → ℤ → ℂ := fun t =>
    twistedProdSeq (fun m => α.act (T m)) i j A a b (Function.update f' l (d_approx t))
  have hstep_ok : ∀ m : ℤ,
      (∀ᵐ x ∂μ, VanishesGowersAndNil
          (twistedProdSeq (fun q => α.act (T q)) i j A a b (Function.update f' l (d_step m)) x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
          multAvg w (twistedProdSeq (fun q => α.act (T q)) i j A a b
            (Function.update f' l (d_step m)) x) N)
          atTop (nhds 0)) := by
    intro m
    let d_half : X → ℂ := fun x => (2⁻¹ : ℂ) * d_step m x
    have hdh_md : IsMartingaleDiff ℱ m d_half := by
      rcases hd_step_md m with ⟨hsm, ⟨Cd, hCd⟩, hce⟩
      refine ⟨hsm.const_mul _, ⟨Cd / 2, fun x => ?_⟩, ?_⟩
      · simp only [d_half, norm_mul, norm_inv, Complex.norm_ofNat]
        linarith [hCd x]
      · filter_upwards [condExp_smul (2⁻¹ : ℂ) (d_step m) (ℱ.F (m - 1)), hce] with x h1 h2
        have hsmul : d_half = (2⁻¹ : ℂ) • d_step m := rfl
        rw [hsmul]
        change (μ[(2⁻¹ : ℂ) • d_step m | ℱ.F (m - 1)]) x = 0
        rw [h1, Pi.smul_apply]
        change (2⁻¹ : ℂ) * (μ[d_step m | ℱ.F (m - 1)]) x = 0
        rw [h2]; simp
    have hdh_meas : Measurable d_half := (hdh_md.1.mono (ℱ.F_le m)).measurable
    have hdh_bdd : ∀ x, ‖d_half x‖ ≤ 1 := fun x => by
      simp only [d_half, norm_mul, norm_inv, Complex.norm_ofNat]
      linarith [hd_step_bdd m x]
    have hres := martingale_diff_conclusions_twisted α T l i j hij hil hjl φ hφ ℱ A hA a b
      (Function.update f' l d_half)
      (fun q => by by_cases hq : q = l; subst hq; simpa using hdh_meas; simpa [hq] using hf'_meas q)
      (fun q x => by by_cases hq : q = l; subst hq; simpa using hdh_bdd x; simpa [hq] using hf'_bdd q x)
      (by simpa using hdh_md) hHK
    have hscale : ∀ x n,
        twistedProdSeq (fun q => α.act (T q)) i j A a b (Function.update f' l (d_step m)) x n =
          (2 : ℂ) * twistedProdSeq (fun q => α.act (T q)) i j A a b
            (Function.update f' l d_half) x n := by
      intro x n
      rw [← twistedProdSeq_update_const_mul]
      congr 2; funext y; simp [d_half]
    refine ⟨?_, fun w ⟨W₀, hW₀⟩ => ?_⟩
    · filter_upwards [hres.1] with x hx
      rw [show twistedProdSeq (fun q => α.act (T q)) i j A a b (Function.update f' l (d_step m)) x =
        fun n => (2 : ℂ) * twistedProdSeq (fun q => α.act (T q)) i j A a b
          (Function.update f' l d_half) x n from funext (hscale x)]
      exact hx.const_mul 2
    · set W := max W₀ 1
      have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let w' : ℕ → ℂ := fun n => ((W : ℂ)⁻¹) * w n
      have hw' : ∀ n, ‖w' n‖ ≤ 1 := fun n => by
        simp only [w', norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hW_pos.le]
        rw [inv_mul_le_iff₀ hW_pos, mul_one]
        exact le_trans (hW₀ n) (le_max_left _ _)
      filter_upwards [hres.2 w' hw'] with x hx
      have heq : (fun N => multAvg w (twistedProdSeq (fun q => α.act (T q)) i j A a b
            (Function.update f' l (d_step m)) x) N) =
          fun N => ((2 : ℂ) * (W : ℂ)) *
            multAvg w' (twistedProdSeq (fun q => α.act (T q)) i j A a b
              (Function.update f' l d_half) x) N := by
        ext N
        have hWne : (W : ℂ) ≠ 0 := by exact_mod_cast hW_pos.ne'
        unfold multAvg
        split_ifs
        · simp
        · simp_rw [hscale x, w']
          have hsum :
              ∑ n ∈ Finset.Icc 1 N,
                w n * ((2 : ℂ) * twistedProdSeq (fun q => α.act (T q)) i j A a b
                  (Function.update f' l d_half) x (n : ℤ)) =
              ((2 : ℂ) * (W : ℂ)) *
                ∑ n ∈ Finset.Icc 1 N,
                  ((W : ℂ)⁻¹ * w n) * twistedProdSeq (fun q => α.act (T q)) i j A a b
                    (Function.update f' l d_half) x (n : ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            field_simp [hWne]
          rw [hsum]; ring
      rw [heq]
      simpa using hx.const_mul ((2 : ℂ) * (W : ℂ))
  have htr := l1_approx_transfer_gowers_and_nil (α.mp (T l)) zero_le_one
    (fun x n => norm_twistedProdSeq_le (fun m => α.act (T m)) i j A a b hf'_bdd x n)
    (g_seq := g_seq)
    (e := fun t x => ‖f' l x - d_approx t x‖)
    (fun _ _ => norm_nonneg _)
    (fun t => by
      have hd_meas : Measurable (d_approx t) :=
        Finset.measurable_sum _ fun m _ => ((hd_step_md m).1.mono (ℱ.F_le m)).measurable
      have hd_bdd : ∀ x, ‖d_approx t x‖ ≤
          ((Finset.Icc (-(Mseq t : ℤ) + 1) (Mseq t : ℤ)).card : ℝ) * 2 := fun x =>
        le_trans (norm_sum_le _ _)
          (le_trans (Finset.sum_le_sum fun m _ => hd_step_bdd m x) (by simp))
      exact Integrable.of_bound ((hf'_meas l).sub hd_meas).norm.aestronglyMeasurable
        (1 + ((Finset.Icc (-(Mseq t : ℤ) + 1) (Mseq t : ℤ)).card : ℝ) * 2)
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact le_trans (norm_sub_le _ _) (add_le_add (hf'_bdd l x) (hd_bdd x))))
    hsum_err
    (fun t x n hn => by
      have hupd : Function.update f' l (f' l) = f' := Function.update_eq_self l f'
      conv_lhs => rw [← hupd]
      exact norm_twistedProdSeq_update_sub_le (fun m => α.act (T m)) i j A a b f' l
        (fun m _ y => hf'_bdd m y) (f' l) (d_approx t) x (by omega))
  refine ⟨htr.1 fun t => ?_, fun w hw => htr.2 w hw fun t => ?_⟩
  · have hall : ∀ᵐ x ∂μ, ∀ m ∈ Finset.Icc (-(Mseq t : ℤ) + 1) (Mseq t : ℤ),
        VanishesGowersAndNil (twistedProdSeq (fun q => α.act (T q)) i j A a b
          (Function.update f' l (d_step m)) x) :=
      ae_ball_iff (Finset.countable_toSet _) |>.mpr fun m _ => (hstep_ok m).1
    filter_upwards [hall] with x hx
    have hfun : g_seq t x = fun n =>
        ∑ m ∈ Finset.Icc (-(Mseq t : ℤ) + 1) (Mseq t : ℤ),
          twistedProdSeq (fun q => α.act (T q)) i j A a b
            (Function.update f' l (d_step m)) x n :=
      funext fun n => twistedProdSeq_update_sum _ i j A a b f' l _ d_step x n
    rw [hfun]
    exact VanishesGowersAndNil.finset_sum _ hx
  · have hall : ∀ᵐ x ∂μ, ∀ m ∈ Finset.Icc (-(Mseq t : ℤ) + 1) (Mseq t : ℤ),
        Tendsto (fun N : ℕ =>
          multAvg w (twistedProdSeq (fun q => α.act (T q)) i j A a b
            (Function.update f' l (d_step m)) x) N)
          atTop (nhds 0) :=
      ae_ball_iff (Finset.countable_toSet _) |>.mpr fun m _ => (hstep_ok m).2 w hw
    filter_upwards [hall] with x hx
    have hfun : g_seq t x = fun n =>
        ∑ m ∈ Finset.Icc (-(Mseq t : ℤ) + 1) (Mseq t : ℤ),
          twistedProdSeq (fun q => α.act (T q)) i j A a b
            (Function.update f' l (d_step m)) x n :=
      funext fun n => twistedProdSeq_update_sum _ i j A a b f' l _ d_step x n
    rw [hfun]
    simp_rw [multAvg_finset_sum]
    simpa using tendsto_finset_sum_normed fun m hm => hx m hm

end MartingaleConvergence2

/-! ### 8. Essential intersection modulo `μ`-null sets (`nullSigma`, `piHalfEss`) and Theorem 2(c) -/

section JointHalfspace

lemma nullSigma_le {X : Type*} [mX : MeasurableSpace X] (μ : Measure X) :
    nullSigma μ ≤ mX :=
  fun _ hs => hs.1

/-- Alias for `BoxGowers.piHalf` (defined in `BoxGowers.Defs`). -/
abbrev piHalfEss {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin k → G) (l : Fin k) : MeasurableSpace X :=
  piHalf α T l

lemma piHalfEss_le {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin k → G) (l : Fin k) :
    piHalfEss α T l ≤ mX :=
  inf_le_left

private lemma measurable_finset_sum_indicator {X ι : Type*} [m : MeasurableSpace X]
    (S : Finset ι) (t : ι → Set X) (ht : ∀ i ∈ S, MeasurableSet[m] (t i)) (c : ι → ℂ) :
    Measurable[m] (fun x => ∑ i ∈ S, (t i).indicator (fun _ => c i) x) :=
  Finset.measurable_sum S fun i hi => measurable_const.indicator (ht i hi)

/-- Helper: if every `m₁`-measurable set differs from an `m₂`-measurable set by a `μ`-null set,
then every `m₁`-strongly-measurable function `g : X → ℂ` is `=ᵐ[μ]` to an `m₂`-strongly-measurable
function. -/
private lemma exists_ae_eq_stronglyMeasurable_of_set_approx {X : Type*}
    {m₁ m₂ : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
    (hset : ∀ s, MeasurableSet[m₁] s → ∃ t, MeasurableSet[m₂] t ∧ μ (symmDiff s t) = 0)
    {g : X → ℂ} (hg : StronglyMeasurable[m₁] g) :
    ∃ w : X → ℂ, StronglyMeasurable[m₂] w ∧ g =ᵐ[μ] w := by
  classical
  have hsimple : ∀ (φ : @SimpleFunc X m₁ ℂ),
      ∃ w : X → ℂ, Measurable[m₂] w ∧ (φ : X → ℂ) =ᵐ[μ] w := by
    intro φ
    let R : Finset ℂ := @SimpleFunc.range X ℂ m₁ φ
    have hsets : ∀ c ∈ R, ∃ t, MeasurableSet[m₂] t ∧ μ (symmDiff (φ ⁻¹' {c}) t) = 0 :=
      fun c _ => hset _ (@SimpleFunc.measurableSet_fiber X ℂ m₁ φ c)
    choose t ht hst using hsets
    let w : X → ℂ := fun x => ∑ c ∈ R.attach, (t c.1 c.2).indicator (fun _ => c.1) x
    have hw_meas : Measurable[m₂] w :=
      @measurable_finset_sum_indicator X { c // c ∈ R } m₂ R.attach
        (fun c => t c.1 c.2) (fun c _ => ht c.1 c.2) (fun c => c.1)
    refine ⟨w, hw_meas, ?_⟩
    have hnull : ∀ᵐ x ∂μ, ∀ c : { c // c ∈ R }, x ∉ symmDiff (φ ⁻¹' {c.1}) (t c.1 c.2) := by
      rw [ae_all_iff]
      intro c
      exact compl_mem_ae_iff.mpr (by simpa [compl_compl] using hst c.1 c.2)
    filter_upwards [hnull] with x hx
    have hφx : φ x ∈ R := @SimpleFunc.mem_range_self X ℂ m₁ φ x
    have hx_iff : ∀ c : { c // c ∈ R }, x ∈ t c.1 c.2 ↔ φ x = c.1 := by
      intro c
      have hnot := hx c
      simp only [Set.mem_symmDiff, Set.mem_preimage, Set.mem_singleton_iff, not_or, not_and,
        not_not] at hnot
      exact ⟨hnot.2, hnot.1⟩
    change φ x = ∑ c ∈ R.attach, (t c.1 c.2).indicator (fun _ => c.1) x
    symm
    rw [Finset.sum_eq_single ⟨φ x, hφx⟩]
    · simp [(hx_iff ⟨φ x, hφx⟩).mpr rfl]
    · intro c _ hne
      have hneq : φ x ≠ c.1 := fun h => hne (Subtype.ext h.symm)
      simp [(hx_iff c).not.mpr hneq]
    · intro h; exact (h (Finset.mem_attach _ _)).elim
  let seq := hg.approx
  have hseq_ae : ∀ n, ∃ w : X → ℂ, Measurable[m₂] w ∧ (seq n : X → ℂ) =ᵐ[μ] w :=
    fun n => hsimple (seq n)
  choose ψ hψ_meas hψ_ae using hseq_ae
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n => ψ n x) atTop (nhds (g x)) := by
    filter_upwards [ae_all_iff.mpr hψ_ae] with x hx
    exact (hg.tendsto_approx x).congr hx
  let wRe : X → ℝ := fun x => EReal.toReal (limsup (fun n : ℕ => ((ψ n x).re : EReal)) atTop)
  let wIm : X → ℝ := fun x => EReal.toReal (limsup (fun n : ℕ => ((ψ n x).im : EReal)) atTop)
  let w : X → ℂ := fun x => (wRe x : ℂ) + Complex.I * (wIm x : ℂ)
  have hw_meas : Measurable[m₂] w := by
    let _ : MeasurableSpace X := m₂
    have hwRe : Measurable[m₂] wRe :=
      measurable_ereal_toReal.comp
        (Measurable.limsup fun n =>
          continuous_coe_real_ereal.measurable.comp
            (Complex.continuous_re.measurable.comp (hψ_meas n)))
    have hwIm : Measurable[m₂] wIm :=
      measurable_ereal_toReal.comp
        (Measurable.limsup fun n =>
          continuous_coe_real_ereal.measurable.comp
            (Complex.continuous_im.measurable.comp (hψ_meas n)))
    exact (Complex.continuous_ofReal.measurable.comp hwRe).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hwIm))
  have hw_ae : g =ᵐ[μ] w := by
    filter_upwards [hconv] with x hx
    have hre : Tendsto (fun n : ℕ => ((ψ n x).re : EReal)) atTop (nhds ((g x).re : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp ((Complex.continuous_re.tendsto _).comp hx)
    have him : Tendsto (fun n : ℕ => ((ψ n x).im : EReal)) atTop (nhds ((g x).im : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp ((Complex.continuous_im.tendsto _).comp hx)
    apply Complex.ext <;> simp [w, wRe, wIm, hre.limsup_eq, him.limsup_eq]
  exact ⟨w, hw_meas.stronglyMeasurable, hw_ae⟩

private def approxNullSigma {X : Type*} (m : MeasurableSpace X) [mX : MeasurableSpace X]
    (μ : Measure X) : MeasurableSpace X where
  MeasurableSet' s := MeasurableSet[mX] s ∧ ∃ t, MeasurableSet[m] t ∧ μ (symmDiff s t) = 0
  measurableSet_empty :=
    ⟨@MeasurableSet.empty X mX, ∅, @MeasurableSet.empty X m, by simp⟩
  measurableSet_compl s := fun ⟨hs, t, ht, hst⟩ =>
    ⟨hs.compl, tᶜ, ht.compl, by
      have hsc : symmDiff sᶜ tᶜ = symmDiff s t := by ext x; simp [symmDiff]; tauto
      rw [hsc]; exact hst⟩
  measurableSet_iUnion f hf := by
    refine ⟨@MeasurableSet.iUnion X ℕ mX _ _ (fun n => (hf n).1),
      ⋃ n, (hf n).2.choose,
      @MeasurableSet.iUnion X ℕ m _ _ (fun n => (hf n).2.choose_spec.1), ?_⟩
    refine measure_mono_null ?_ (measure_iUnion_null fun n => (hf n).2.choose_spec.2)
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_iUnion, not_exists] at hx ⊢
    rcases hx with ⟨⟨n, hxn⟩, hnt⟩ | ⟨⟨n, hxn⟩, hnf⟩
    · exact ⟨n, Or.inl ⟨hxn, hnt n⟩⟩
    · exact ⟨n, Or.inr ⟨hxn, hnf n⟩⟩

/-- Completing a sub-σ-algebra `m ≤ mX` with `nullSigma μ` leaves `lpMeas ℂ ℂ m 2 μ` unchanged. -/
lemma lpMeas_sup_nullSigma_eq {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
    {μ : Measure X} (hm : m ≤ mX) :
    lpMeas ℂ ℂ (m ⊔ nullSigma μ) 2 μ = lpMeas ℂ ℂ m 2 μ := by
  apply le_antisymm
  · intro u hu
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hu ⊢
    have hset_approx : ∀ s, MeasurableSet[m ⊔ nullSigma μ] s →
        ∃ t, MeasurableSet[m] t ∧ μ (symmDiff s t) = 0 := by
      have hle : m ⊔ nullSigma μ ≤ approxNullSigma m μ := by
        refine sup_le ?_ ?_
        · intro s hs; exact ⟨hm _ hs, s, hs, by simp⟩
        · intro s hs
          have hs' : MeasurableSet[mX] s ∧ (μ s = 0 ∨ μ sᶜ = 0) := hs
          refine ⟨hs'.1, ?_⟩
          rcases hs'.2 with h0 | hc
          · exact ⟨∅, @MeasurableSet.empty X m, by simpa using h0⟩
          · exact ⟨Set.univ, @MeasurableSet.univ X m, by
              have : symmDiff s Set.univ = sᶜ := by ext x; simp [symmDiff]
              rw [this]; exact hc⟩
      exact fun s hs => (hle s hs).2
    rcases hu with ⟨g, hg_sm, hgu⟩
    obtain ⟨w, hw_sm, hgw⟩ := exists_ae_eq_stronglyMeasurable_of_set_approx hset_approx hg_sm
    exact ⟨w, hw_sm, hgu.trans hgw⟩
  · intro u hu
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hu ⊢
    exact hu.mono le_sup_left

/-- Key characterization of `piHalfEss` in `L^2`:
`u ∈ lpMeas ℂ ℂ (piHalfEss α T l) 2 μ` iff `u ∈ lpMeas ℂ ℂ ℱ.tail 2 μ` for every `l`-transverse
`φ` and full `G`-covariant `φ`-filtration `ℱ`. -/
lemma mem_lpMeas_piHalfEss_iff {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin k → G) (l : Fin k) (u : Lp ℂ 2 μ) :
    u ∈ lpMeas ℂ ℂ (piHalfEss α T l) 2 μ ↔
      ∀ (φ : GroupHomZ G), IsLTransverse T l φ →
        ∀ (ℱ : CovariantFiltration α φ), ℱ.join = mX → u ∈ lpMeas ℂ ℂ ℱ.tail 2 μ := by
  constructor
  · intro hu φ hφ ℱ hjoin
    have hle : piHalfEss α T l ≤ ℱ.tail ⊔ nullSigma μ :=
      inf_le_right.trans (iInf_le_of_le φ (iInf_le_of_le hφ
        (iInf_le_of_le ℱ (iInf_le_of_le hjoin le_rfl))))
    have hu' : u ∈ lpMeas ℂ ℂ (ℱ.tail ⊔ nullSigma μ) 2 μ := by
      rw [mem_lpMeas_iff_aestronglyMeasurable] at hu ⊢
      exact hu.mono hle
    have htail_le : ℱ.tail ≤ mX := (iInf_le ℱ.F 0).trans (ℱ.F_le 0)
    rwa [lpMeas_sup_nullSigma_eq htail_le] at hu'
  · intro hall
    -- Pick an `mX`-measurable representative `f` of `u`; it is `(ℱ.tail ⊔ nullSigma μ)`-measurable
    -- for EVERY `(φ, ℱ)` simultaneously, hence `piHalfEss`-measurable!
    obtain ⟨f, hf_sm, hfu⟩ := Lp.aestronglyMeasurable u
    have hf_meas : Measurable[mX] f := hf_sm.measurable
    have hf_meas_ess : Measurable[piHalfEss α T l] f := by
      intro B hB
      change MeasurableSet[mX ⊓ ⨅ (φ : GroupHomZ G) (_ : IsLTransverse T l φ)
        (ℱ : CovariantFiltration α φ) (_ : ℱ.join = mX), (ℱ.tail ⊔ nullSigma μ)] (f ⁻¹' B)
      refine ⟨hf_meas hB, ?_⟩
      simp only [MeasurableSpace.measurableSet_iInf]
      intro φ hφ ℱ hjoin
      have hu_tail := hall φ hφ ℱ hjoin
      rw [mem_lpMeas_iff_aestronglyMeasurable] at hu_tail
      obtain ⟨g, hg_sm, hgu⟩ := hu_tail
      have htail_le : ℱ.tail ≤ mX := (iInf_le ℱ.F 0).trans (ℱ.F_le 0)
      have hfg : f =ᵐ[μ] g := hfu.symm.trans hgu
      have hD_meas : MeasurableSet[mX] (symmDiff (f ⁻¹' B) (g ⁻¹' B)) :=
        (hf_meas hB).symmDiff ((hg_sm.mono htail_le).measurable hB)
      have hD_null : μ (symmDiff (f ⁻¹' B) (g ⁻¹' B)) = 0 := by
        refine measure_mono_null (t := {x | f x ≠ g x}) ?_ hfg
        intro x hx
        simp only [Set.mem_symmDiff, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
        intro heq
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (heq ▸ h1)
        · exact h2 (heq.symm ▸ h1)
      have hD_in : MeasurableSet[ℱ.tail ⊔ nullSigma μ] (symmDiff (f ⁻¹' B) (g ⁻¹' B)) :=
        (le_sup_right : nullSigma μ ≤ ℱ.tail ⊔ nullSigma μ) _ ⟨hD_meas, Or.inl hD_null⟩
      have hgB_in : MeasurableSet[ℱ.tail ⊔ nullSigma μ] (g ⁻¹' B) :=
        (le_sup_left : ℱ.tail ≤ ℱ.tail ⊔ nullSigma μ) _ (hg_sm.measurable hB)
      have hEq : f ⁻¹' B = symmDiff (g ⁻¹' B) (symmDiff (f ⁻¹' B) (g ⁻¹' B)) := by
        ext x; simp [symmDiff]; tauto
      rw [hEq]
      exact hgB_in.symmDiff hD_in
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact ⟨f, hf_meas_ess.stronglyMeasurable, hfu⟩

/-- Density helper for Part (c): any bounded `f_l` with `μ[f_l | piHalfEss α T l] =ᵐ 0` can be
approximated in `L^1` with summable error by finite sums of bounded functions `h_t` each
satisfying `μ[h_t | ℱ_t.tail] =ᵐ 0` for some `l`-transverse `φ_t` and full `ℱ_t`. -/
lemma exists_joint_halfspace_approx
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
    {fl : X → ℂ} (hfl_meas : Measurable fl) (hfl_bdd : ∀ x, ‖fl x‖ ≤ 1)
    (hfl_orth : μ[fl | piHalfEss α T l] =ᵐ[μ] 0) :
    ∀ j : ℕ, ∃ (m : ℕ) (h : Fin m → X → ℂ),
      (∀ t : Fin m,
        Measurable (h t) ∧ (∃ C : ℝ, ∀ x, ‖h t x‖ ≤ C) ∧
        ∃ (φ : GroupHomZ G), IsLTransverse T l φ ∧
          ∃ (ℱ : CovariantFiltration α φ), ℱ.join = mX ∧ μ[h t | ℱ.tail] =ᵐ[μ] 0) ∧
      ∫ x, ‖fl x - ∑ t : Fin m, h t x‖ ∂μ ≤ (1 / 2 : ℝ) ^ j := by
  -- Define the set `S ⊆ Lp ℂ 2 μ` of `L^2` classes of bounded tail-mean-zero functions
  let IsGoodFun : (X → ℂ) → Prop := fun h =>
    Measurable h ∧ (∃ C : ℝ, ∀ x, ‖h x‖ ≤ C) ∧
    ∃ (φ : GroupHomZ G), IsLTransverse T l φ ∧
      ∃ (ℱ : CovariantFiltration α φ), ℱ.join = mX ∧ μ[h | ℱ.tail] =ᵐ[μ] 0
  let S : Set (Lp ℂ 2 μ) := { u | ∃ h : X → ℂ, IsGoodFun h ∧ (u : X → ℂ) =ᵐ[μ] h }
  let K : Submodule ℂ (Lp ℂ 2 μ) := (Submodule.span ℂ S).topologicalClosure
  -- Show `Kᗮ ≤ lpMeas ℂ ℂ (piHalfEss α T l) 2 μ`
  have hKorth : Kᗮ ≤ lpMeas ℂ ℂ (piHalfEss α T l) 2 μ := by
    intro v hv
    rw [mem_lpMeas_piHalfEss_iff]
    intro φ hφ ℱ hjoin
    have htail_le : ℱ.tail ≤ mX := (iInf_le ℱ.F 0).trans (ℱ.F_le 0)
    -- Show `v = condExpL2 ℂ ℂ htail_le v`, i.e., `v - P_tail v = 0`
    let Pv : Lp ℂ 2 μ := (condExpL2 ℂ ℂ htail_le v : Lp ℂ 2 μ)
    let w : Lp ℂ 2 μ := v - Pv
    -- For every bounded measurable `g`, `g - clampCondExp ℱ.tail C g` is in `S`, hence `⊥ v`
    have h_orth_bdd : ∀ (g : X → ℂ) (hg_meas : Measurable g) (C : ℝ) (hC : 0 ≤ C)
        (hg_bdd : ∀ x, ‖g x‖ ≤ C),
        ⟪(MemLp.of_bound hg_meas.aestronglyMeasurable C (ae_of_all _ hg_bdd)).toLp g, w⟫_ℂ = 0 := by
      intro g hg_meas C hC hg_bdd
      let hg_mem : MemLp g 2 μ :=
        MemLp.of_bound hg_meas.aestronglyMeasurable C (ae_of_all _ hg_bdd)
      let g2 : Lp ℂ 2 μ := hg_mem.toLp g
      let g_ce : X → ℂ := clampCondExp ℱ.tail μ C g
      let h : X → ℂ := fun x => g x - g_ce x
      have hg_ce_sm : StronglyMeasurable[ℱ.tail] g_ce :=
        clampCondExp_stronglyMeasurable ℱ.tail μ C g
      have hh_meas : Measurable h := hg_meas.sub (hg_ce_sm.mono htail_le).measurable
      have hh_bdd : ∀ x, ‖h x‖ ≤ 2 * C := fun x => by
        calc
          ‖g x - g_ce x‖ ≤ ‖g x‖ + ‖g_ce x‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add (hg_bdd x) (clampCondExp_norm_le _ μ hC g x)
          _ = 2 * C := by ring
      have hh_tail : μ[h | ℱ.tail] =ᵐ[μ] 0 := by
        have hae : h =ᵐ[μ] g - μ[g | ℱ.tail] := by
          filter_upwards [clampCondExp_ae_eq ℱ.tail hg_bdd] with x hx
          simp [h, g_ce, hx]
        calc
          μ[h | ℱ.tail] =ᵐ[μ] μ[g - μ[g | ℱ.tail] | ℱ.tail] := condExp_congr_ae hae
          _ =ᵐ[μ] μ[g | ℱ.tail] - μ[μ[g | ℱ.tail] | ℱ.tail] :=
              condExp_sub (memLp_one_iff_integrable.mp (hg_mem.mono_exponent one_le_two))
                integrable_condExp _
          _ =ᵐ[μ] μ[g | ℱ.tail] - μ[g | ℱ.tail] := by
              filter_upwards [condExp_condExp_of_le (f := g) le_rfl htail_le] with x hx
              simp only [Pi.sub_apply, hx]
          _ =ᵐ[μ] 0 := ae_of_all _ fun _ => sub_self _
      let u : Lp ℂ 2 μ := g2 - (condExpL2 ℂ ℂ htail_le g2 : Lp ℂ 2 μ)
      have hu_in_S : u ∈ S := by
        refine ⟨h, ⟨hh_meas, ⟨2 * C, hh_bdd⟩, φ, hφ, ℱ, hjoin, hh_tail⟩, ?_⟩
        filter_upwards [Lp.coeFn_sub g2 (condExpL2 ℂ ℂ htail_le g2 : Lp ℂ 2 μ),
          hg_mem.coeFn_toLp, hg_mem.condExpL2_ae_eq_condExp htail_le (𝕜 := ℂ),
          clampCondExp_ae_eq ℱ.tail hg_bdd] with x h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, ← h4]
      have hu_in_K : u ∈ K :=
        Submodule.le_topologicalClosure (Submodule.span ℂ S) (Submodule.subset_span hu_in_S)
      have huv0 : ⟪u, v⟫_ℂ = 0 := (Submodule.mem_orthogonal K v).mp hv u hu_in_K
      have hu_orth_Pv : ⟪u, Pv⟫_ℂ = 0 := by
        have h1 : ⟪g2, Pv⟫_ℂ = ⟪(condExpL2 ℂ ℂ htail_le g2 : Lp ℂ 2 μ), Pv⟫_ℂ :=
          (inner_condExpL2_eq_inner_fun htail_le g2 Pv
            (mem_lpMeas_iff_aestronglyMeasurable.mp (condExpL2 ℂ ℂ htail_le v).2)).symm
        change ⟪g2 - (condExpL2 ℂ ℂ htail_le g2 : Lp ℂ 2 μ), Pv⟫_ℂ = 0
        rw [inner_sub_left, h1, sub_self]
      have hPg_orth_w : ⟪(condExpL2 ℂ ℂ htail_le g2 : Lp ℂ 2 μ), w⟫_ℂ = 0 := by
        have h1 : ⟪(condExpL2 ℂ ℂ htail_le g2 : Lp ℂ 2 μ), v⟫_ℂ =
            ⟪(condExpL2 ℂ ℂ htail_le g2 : Lp ℂ 2 μ), Pv⟫_ℂ := by
          have := inner_condExpL2_eq_inner_fun (𝕜 := ℂ) htail_le v
            (condExpL2 ℂ ℂ htail_le g2 : Lp ℂ 2 μ)
            (mem_lpMeas_iff_aestronglyMeasurable.mp (condExpL2 ℂ ℂ htail_le g2).2)
          have hconj := congrArg (starRingEnd ℂ) this
          simpa [Pv, inner_conj_symm] using hconj.symm
        change ⟪(condExpL2 ℂ ℂ htail_le g2 : Lp ℂ 2 μ), v - Pv⟫_ℂ = 0
        rw [inner_sub_right, h1, sub_self]
      calc
        ⟪g2, w⟫_ℂ = ⟪u + (condExpL2 ℂ ℂ htail_le g2 : Lp ℂ 2 μ), w⟫_ℂ := by
          congr 1; simp [u]
        _ = ⟪u, w⟫_ℂ + ⟪(condExpL2 ℂ ℂ htail_le g2 : Lp ℂ 2 μ), w⟫_ℂ := inner_add_left _ _ _
        _ = ⟪u, v - Pv⟫_ℂ + 0 := by rw [hPg_orth_w]
        _ = ⟪u, v⟫_ℂ - ⟪u, Pv⟫_ℂ := by rw [add_zero, inner_sub_right]
        _ = 0 := by rw [huv0, hu_orth_Pv, sub_self]
    -- Truncate `w` to `‖w‖ ≤ n` to show `⟪w, w⟫ = 0`, hence `v = Pv ∈ lpMeas ℱ.tail`
    obtain ⟨w₀, hw₀_sm, hww₀⟩ := Lp.aestronglyMeasurable w
    let truncW : ℕ → X → ℂ := fun n x => if ‖w₀ x‖ ≤ (n : ℝ) then w₀ x else 0
    have htruncW_meas : ∀ n, Measurable (truncW n) := fun n =>
      Measurable.ite (hw₀_sm.measurable.norm measurableSet_Iic) hw₀_sm.measurable measurable_const
    have htruncW_bdd : ∀ n x, ‖truncW n x‖ ≤ (n : ℝ) := fun n x => by
      dsimp only [truncW]; split_ifs with h
      · exact h
      · simp
    let truncLp : ℕ → Lp ℂ 2 μ := fun n =>
      (MemLp.of_bound (htruncW_meas n).aestronglyMeasurable (n : ℝ)
        (ae_of_all _ (htruncW_bdd n))).toLp (truncW n)
    have htrunc_tend : Tendsto truncLp atTop (nhds w) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_sq : Tendsto (fun n : ℕ => ∫ x, ‖truncW n x - w₀ x‖ ^ 2 ∂μ) atTop (nhds 0) := by
        have hdom := tendsto_integral_of_dominated_convergence (fun x => ‖w₀ x‖ ^ 2)
          (fun n => ((htruncW_meas n).sub hw₀_sm.measurable).norm.pow_const 2 |>.aestronglyMeasurable)
          (((Lp.memLp w).ae_eq hww₀).norm.integrable_sq)
          (fun n => ae_of_all _ fun x => by
            change ‖‖truncW n x - w₀ x‖ ^ 2‖ ≤ ‖w₀ x‖ ^ 2
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            simp only [truncW]; split_ifs <;> simp)
          (ae_of_all _ fun x => by
            change Tendsto (fun n : ℕ => ‖truncW n x - w₀ x‖ ^ 2) atTop (nhds 0)
            obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖w₀ x‖
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
            have hle : ‖w₀ x‖ ≤ (n : ℝ) := le_trans hN₀ (by exact_mod_cast hn)
            simp [truncW, hle])
        simpa using hdom
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun n => ?_
      dsimp only [Function.comp_def]
      have heq_fn : ((truncLp n - w : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => truncW n x - w₀ x := by
        filter_upwards [Lp.coeFn_sub (truncLp n) w,
          (MemLp.of_bound (htruncW_meas n).aestronglyMeasurable (n : ℝ)
            (ae_of_all _ (htruncW_bdd n))).coeFn_toLp, hww₀] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hnorm2 : ‖truncLp n - w‖ ^ 2 = ∫ x, ‖truncW n x - w₀ x‖ ^ 2 ∂μ := by
        have hinner := L2.inner_def (𝕜 := ℂ) (truncLp n - w) (truncLp n - w)
        have hre := congrArg (RCLike.re (K := ℂ)) hinner
        rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
        rw [hre]
        have hint_inner : Integrable (fun x => ⟪(truncLp n - w : Lp ℂ 2 μ) x, (truncLp n - w : Lp ℂ 2 μ) x⟫_ℂ) μ :=
          L2.integrable_inner (𝕜 := ℂ) _ _
        rw [← integral_re hint_inner]
        refine integral_congr_ae ?_
        filter_upwards [heq_fn] with x hx
        rw [hx, inner_self_eq_norm_sq (𝕜 := ℂ)]
      rw [← hnorm2, Real.sqrt_sq (norm_nonneg _)]
    have hw_inner0 : ⟪w, w⟫_ℂ = 0 := by
      have htend : Tendsto (fun n : ℕ => ⟪truncLp n, w⟫_ℂ) atTop (nhds ⟪w, w⟫_ℂ) :=
        htrunc_tend.inner tendsto_const_nhds
      have h0 : ∀ n : ℕ, ⟪truncLp n, w⟫_ℂ = 0 := fun n =>
        h_orth_bdd (truncW n) (htruncW_meas n) (n : ℝ) (Nat.cast_nonneg n) (htruncW_bdd n)
      simp_rw [h0] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    have hw0 : w = 0 := inner_self_eq_zero.mp hw_inner0
    have hv_eq : v = Pv := sub_eq_zero.mp hw0
    rw [hv_eq]
    exact (condExpL2 ℂ ℂ htail_le v).2
  -- Therefore `fl.toLp ∈ (lpMeas (piHalfEss))ᗮ ≤ Kᗮᗮ = K`!
  have hfl_mem2 : MemLp fl 2 μ :=
    MemLp.of_bound hfl_meas.aestronglyMeasurable 1 (ae_of_all _ hfl_bdd)
  let fl2 : Lp ℂ 2 μ := hfl_mem2.toLp fl
  have hfl2_orth : fl2 ∈ (lpMeas ℂ ℂ (piHalfEss α T l) 2 μ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have h1 := inner_condExpL2_eq_inner_fun (𝕜 := ℂ) (piHalfEss_le α T l) fl2 v
      (mem_lpMeas_iff_aestronglyMeasurable.mp hv)
    have hce0 : (condExpL2 ℂ ℂ (piHalfEss_le α T l) fl2 : Lp ℂ 2 μ) = 0 := by
      apply Lp.ext
      filter_upwards [hfl_mem2.condExpL2_ae_eq_condExp (piHalfEss_le α T l) (𝕜 := ℂ), hfl_orth,
        Lp.coeFn_zero ℂ 2 μ] with x h1 h2 h3
      rw [h1, h2, h3]
    rw [hce0, inner_zero_left] at h1
    rw [← inner_conj_symm, ← h1, map_zero]
  have hfl2_in_K : fl2 ∈ K := by
    have hle : (lpMeas ℂ ℂ (piHalfEss α T l) 2 μ)ᗮ ≤ Kᗮᗮ :=
      Submodule.orthogonal_le hKorth
    have hKK : Kᗮᗮ = K := K.orthogonal_orthogonal
    rw [← hKK]
    exact hle hfl2_orth
  -- Extract a finite linear combination from `Submodule.span ℂ S` within `(1/2)^j` in `L^2` (hence `L^1`)
  intro j
  have hfl2_cl : fl2 ∈ closure (Submodule.span ℂ S : Set (Lp ℂ 2 μ)) := hfl2_in_K
  rw [Metric.mem_closure_iff] at hfl2_cl
  obtain ⟨p, hp_span, hp_dist⟩ := hfl2_cl ((1 / 2 : ℝ) ^ j) (by positivity)
  -- Express `p ∈ Submodule.span ℂ S` as a finite sum of elements of `S` (scaling preserves `IsGoodFun`!)
  have hspan_good : ∀ q ∈ Submodule.span ℂ S,
      ∃ (m : ℕ) (h : Fin m → X → ℂ),
        (∀ t : Fin m, IsGoodFun (h t)) ∧
        (q : X → ℂ) =ᵐ[μ] fun x => ∑ t : Fin m, h t x := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro u ⟨h, hh_good, huh⟩
      refine ⟨1, fun _ => h, fun _ => hh_good, ?_⟩
      simpa using huh
    · refine ⟨0, Fin.elim0, fun t => Fin.elim0 t, ?_⟩
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
      rw [hx]; simp
    · rintro q₁ q₂ _ _ ⟨m₁, h₁, hh₁, hq₁⟩ ⟨m₂, h₂, hh₂, hq₂⟩
      refine ⟨m₁ + m₂, Fin.append h₁ h₂, fun t =>
        Fin.addCases (fun i => by simpa [Fin.append_left] using hh₁ i)
          (fun i => by simpa [Fin.append_right] using hh₂ i) t, ?_⟩
      filter_upwards [Lp.coeFn_add q₁ q₂, hq₁, hq₂] with x ha h1 h2
      rw [ha, Pi.add_apply, h1, h2, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_right]
    · rintro c q₁ _ ⟨m₁, h₁, hh₁, hq₁⟩
      refine ⟨m₁, fun t x => c * h₁ t x, fun t => ?_, ?_⟩
      · rcases hh₁ t with ⟨hm, ⟨C, hC⟩, φ, hφ, ℱ, hjoin, htail⟩
        refine ⟨measurable_const.mul hm, ⟨‖c‖ * max C 0, fun x => ?_⟩, φ, hφ, ℱ, hjoin, ?_⟩
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (le_trans (hC x) (le_max_left C 0)) (norm_nonneg c)
        · filter_upwards [condExp_smul c (h₁ t) ℱ.tail, htail] with x hs ht
          change (μ[c • h₁ t | ℱ.tail]) x = 0
          rw [hs, Pi.smul_apply]
          change c * (μ[h₁ t | ℱ.tail]) x = 0
          rw [ht]; simp
      · filter_upwards [Lp.coeFn_smul c q₁, hq₁] with x hs h1
        rw [hs, Pi.smul_apply, smul_eq_mul, h1, Finset.mul_sum]
  obtain ⟨m, h, hh_good, hp_ae⟩ := hspan_good p hp_span
  refine ⟨m, h, hh_good, ?_⟩
  have h1 : ∫ x, ‖fl x - ∑ t : Fin m, h t x‖ ∂μ = ∫ x, ‖(fl2 - p : Lp ℂ 2 μ) x‖ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hfl_mem2.coeFn_toLp, hp_ae, Lp.coeFn_sub fl2 p] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
  rw [h1]
  have hmem := Lp.memLp (fl2 - p)
  have h12 : eLpNorm (fl2 - p : Lp ℂ 2 μ) 1 μ ≤ eLpNorm (fl2 - p : Lp ℂ 2 μ) 2 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h1eq : ENNReal.ofReal (∫ x, ‖(fl2 - p : Lp ℂ 2 μ) x‖ ∂μ) =
      eLpNorm (fl2 - p : Lp ℂ 2 μ) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm
        (memLp_one_iff_integrable.mp (hmem.mono_exponent one_le_two))]
  have hL1_le : ∫ x, ‖(fl2 - p : Lp ℂ 2 μ) x‖ ∂μ ≤ ‖fl2 - p‖ := by
    rw [Lp.norm_def, ← ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), h1eq]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h12
  rw [dist_eq_norm] at hp_dist
  exact le_trans hL1_le hp_dist.le

/-- **Theorem 2(c) — Untwisted joint half-space tail reduction** (for the essential intersection
`piHalfEss α T l` modulo `μ`-null sets). -/
theorem theorem2c_joint_halfspace_untwisted
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_orth : μ[f l | piHalfEss α T l] =ᵐ[μ] 0)
    (hHK : HostKraLocalCriterion) :
    (∀ᵐ x ∂μ,
      (∀ s : ℕ, 1 ≤ s →
        Tendsto (fun N : ℕ =>
          gowersNorm (s + 1) N (truncSeq N (prodSeq (fun m => α.act (T m)) f x)))
          atTop (nhds 0)) ∧
      (∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ =>
          multAvg (fun n => w (n : ℤ)) (prodSeq (fun m => α.act (T m)) f x) N)
          atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (prodSeq (fun m => α.act (T m)) f x) N)
        atTop (nhds 0)) := by
  choose C₀ hC₀ using hf_bdd
  let c : Fin (k + 1) → ℝ := fun m => max (C₀ m) 1
  have hc_pos : ∀ m, 0 < c m := fun m => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let f' : Fin (k + 1) → X → ℂ := fun m x => ((c m)⁻¹ : ℂ) * f m x
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => measurable_const.mul (hf_meas m)
  have hf'_bdd : ∀ m x, ‖f' m x‖ ≤ 1 := fun m x => by
    simp only [f', norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hc_pos m).le]
    rw [inv_mul_le_iff₀ (hc_pos m), mul_one]
    exact le_trans (hC₀ m x) (le_max_left _ _)
  have hf'l_orth : μ[f' l | piHalfEss α T l] =ᵐ[μ] 0 := by
    filter_upwards [condExp_smul ((c l)⁻¹ : ℂ) (f l) (piHalfEss α T l), hfl_orth] with x h1 h2
    have hsmul : f' l = ((c l)⁻¹ : ℂ) • f l := rfl
    rw [hsmul]
    change (μ[((c l)⁻¹ : ℂ) • f l | piHalfEss α T l]) x = 0
    rw [h1, Pi.smul_apply]
    change ((c l)⁻¹ : ℂ) * (μ[f l | piHalfEss α T l]) x = 0
    rw [h2]; simp
  have hf_eq_scale : ∀ x n,
      prodSeq (fun m => α.act (T m)) f x n =
        (∏ m : Fin (k + 1), (c m : ℂ)) * prodSeq (fun m => α.act (T m)) f' x n := by
    intro x n
    rw [← prodSeq_const_mul]
    congr 1; funext m y
    have hne : (c m : ℂ) ≠ 0 := by exact_mod_cast (hc_pos m).ne'
    simp [f', mul_inv_cancel_left₀ hne]
  suffices h' :
      (∀ᵐ x ∂μ, VanishesGowersAndNil (prodSeq (fun m => α.act (T m)) f' x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (prodSeq (fun m => α.act (T m)) f' x) N)
          atTop (nhds 0)) by
    refine ⟨?_, fun w hw => ?_⟩
    · filter_upwards [h'.1] with x hx
      rw [show prodSeq (fun m => α.act (T m)) f x =
        fun n => (∏ m : Fin (k + 1), (c m : ℂ)) * prodSeq (fun m => α.act (T m)) f' x n from
          funext (hf_eq_scale x)]
      exact hx.const_mul _
    · filter_upwards [h'.2 w hw] with x hx
      rw [show prodSeq (fun m => α.act (T m)) f x =
        fun n => (∏ m : Fin (k + 1), (c m : ℂ)) * prodSeq (fun m => α.act (T m)) f' x n from
          funext (hf_eq_scale x)]
      simp_rw [multAvg_const_mul]
      simpa using hx.const_mul (∏ m : Fin (k + 1), (c m : ℂ))
  choose mSeq hSeq hh_good herr using
    exists_joint_halfspace_approx α T l (hf'_meas l) (hf'_bdd l) hf'l_orth
  let p_approx : ℕ → X → ℂ := fun j x => ∑ t : Fin (mSeq j), hSeq j t x
  let g_seq : ℕ → X → ℤ → ℂ := fun j =>
    prodSeq (fun m => α.act (T m)) (Function.update f' l (p_approx j))
  have htr := l1_approx_transfer_gowers_and_nil (α.mp (T l)) zero_le_one
    (fun x n => norm_prodSeq_le (fun m => α.act (T m)) hf'_bdd x n)
    (g_seq := g_seq)
    (e := fun j x => ‖f' l x - p_approx j x‖)
    (fun _ _ => norm_nonneg _)
    (fun j => by
      have hp_meas : Measurable (p_approx j) :=
        Finset.measurable_sum _ fun t _ => (hh_good j t).1
      choose Ch hCh using fun t : Fin (mSeq j) => (hh_good j t).2.1
      have hp_bdd : ∀ x, ‖p_approx j x‖ ≤ ∑ t : Fin (mSeq j), max (Ch t) 0 := fun x =>
        le_trans (norm_sum_le _ _)
          (Finset.sum_le_sum fun t _ => le_trans (hCh t x) (le_max_left _ _))
      exact Integrable.of_bound ((hf'_meas l).sub hp_meas).norm.aestronglyMeasurable
        (1 + ∑ t : Fin (mSeq j), max (Ch t) 0)
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact le_trans (norm_sub_le _ _) (add_le_add (hf'_bdd l x) (hp_bdd x))))
    (Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) herr
      (summable_geometric_of_lt_one (by positivity) (by norm_num)))
    (fun j x n hn => by
      have hupd : Function.update f' l (f' l) = f' := Function.update_eq_self l f'
      conv_lhs => rw [← hupd]
      exact norm_prodSeq_update_sub_le (fun m => α.act (T m)) f' l
        (fun m _ y => hf'_bdd m y) (f' l) (p_approx j) x (by omega))
  have hterm_ok : ∀ (j : ℕ) (t : Fin (mSeq j)),
      (∀ᵐ x ∂μ, VanishesGowersAndNil
          (prodSeq (fun q => α.act (T q)) (Function.update f' l (hSeq j t)) x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
          multAvg w (prodSeq (fun q => α.act (T q)) (Function.update f' l (hSeq j t)) x) N)
          atTop (nhds 0)) := by
    intro j t
    rcases hh_good j t with ⟨hm, hbdd, φ, hφ, ℱ, hjoin, htail⟩
    exact theorem2b_tail_reduction_untwisted α T l φ hφ ℱ
      (Function.update f' l (hSeq j t))
      (fun q => by by_cases hq : q = l; subst hq; simpa using hm; simpa [hq] using hf'_meas q)
      (fun q => by by_cases hq : q = l; subst hq; simpa using hbdd; exact ⟨1, fun x => by simpa [hq] using hf'_bdd q x⟩)
      (by rw [Function.update_self, hjoin]; exact hm.stronglyMeasurable)
      (by simpa using htail) hHK
  refine ⟨htr.1 fun j => ?_, fun w hw => htr.2 w hw fun j => ?_⟩
  · filter_upwards [ae_all_iff.mpr fun t => (hterm_ok j t).1] with x hx
    have hfun : g_seq j x = fun n =>
        ∑ t : Fin (mSeq j),
          prodSeq (fun q => α.act (T q)) (Function.update f' l (hSeq j t)) x n :=
      funext fun n => prodSeq_update_sum _ f' l _ (hSeq j) x n
    rw [hfun]
    exact VanishesGowersAndNil.finset_sum _ fun t _ => hx t
  · filter_upwards [ae_all_iff.mpr fun t => (hterm_ok j t).2 w hw] with x hx
    have hfun : g_seq j x = fun n =>
        ∑ t : Fin (mSeq j),
          prodSeq (fun q => α.act (T q)) (Function.update f' l (hSeq j t)) x n :=
      funext fun n => prodSeq_update_sum _ f' l _ (hSeq j) x n
    rw [hfun]
    simp_rw [multAvg_finset_sum]
    simpa using tendsto_finset_sum_normed fun t _ => hx t

/-- **Theorem 2(c) — One-ratio unitary-cocycle twisted joint half-space tail reduction**
(for the essential intersection `piHalfEss α T l` modulo `μ`-null sets). -/
theorem theorem2c_joint_halfspace_twisted
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k d₀ : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A)
    (a b : Fin d₀)
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_orth : μ[f l | piHalfEss α T l] =ᵐ[μ] 0)
    (hHK : HostKraLocalCriterion) :
    (∀ᵐ x ∂μ,
      (∀ s : ℕ, 1 ≤ s →
        Tendsto (fun N : ℕ =>
          gowersNorm (s + 1) N
            (truncSeq N (twistedProdSeq (fun m => α.act (T m)) i j A a b f x)))
          atTop (nhds 0)) ∧
      (∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ =>
          multAvg (fun n => w (n : ℤ))
            (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N)
          atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
      ∀ᵐ x ∂μ, Tendsto
        (fun N : ℕ => multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N)
        atTop (nhds 0)) := by
  choose C₀ hC₀ using hf_bdd
  let c : Fin (k + 1) → ℝ := fun m => max (C₀ m) 1
  have hc_pos : ∀ m, 0 < c m := fun m => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let f' : Fin (k + 1) → X → ℂ := fun m x => ((c m)⁻¹ : ℂ) * f m x
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => measurable_const.mul (hf_meas m)
  have hf'_bdd : ∀ m x, ‖f' m x‖ ≤ 1 := fun m x => by
    simp only [f', norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hc_pos m).le]
    rw [inv_mul_le_iff₀ (hc_pos m), mul_one]
    exact le_trans (hC₀ m x) (le_max_left _ _)
  have hf'l_orth : μ[f' l | piHalfEss α T l] =ᵐ[μ] 0 := by
    filter_upwards [condExp_smul ((c l)⁻¹ : ℂ) (f l) (piHalfEss α T l), hfl_orth] with x h1 h2
    have hsmul : f' l = ((c l)⁻¹ : ℂ) • f l := rfl
    rw [hsmul]
    change (μ[((c l)⁻¹ : ℂ) • f l | piHalfEss α T l]) x = 0
    rw [h1, Pi.smul_apply]
    change ((c l)⁻¹ : ℂ) * (μ[f l | piHalfEss α T l]) x = 0
    rw [h2]; simp
  have hf_eq_scale : ∀ x n,
      twistedProdSeq (fun m => α.act (T m)) i j A a b f x n =
        (∏ m : Fin (k + 1), (c m : ℂ)) *
          twistedProdSeq (fun m => α.act (T m)) i j A a b f' x n := by
    intro x n
    rw [← twistedProdSeq_const_mul]
    congr 1; funext m y
    have hne : (c m : ℂ) ≠ 0 := by exact_mod_cast (hc_pos m).ne'
    simp [f', mul_inv_cancel_left₀ hne]
  suffices h' :
      (∀ᵐ x ∂μ, VanishesGowersAndNil (twistedProdSeq (fun m => α.act (T m)) i j A a b f' x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto
          (fun N : ℕ => multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f' x) N)
          atTop (nhds 0)) by
    refine ⟨?_, fun w hw => ?_⟩
    · filter_upwards [h'.1] with x hx
      rw [show twistedProdSeq (fun m => α.act (T m)) i j A a b f x =
        fun n => (∏ m : Fin (k + 1), (c m : ℂ)) *
          twistedProdSeq (fun m => α.act (T m)) i j A a b f' x n from
          funext (hf_eq_scale x)]
      exact hx.const_mul _
    · filter_upwards [h'.2 w hw] with x hx
      rw [show twistedProdSeq (fun m => α.act (T m)) i j A a b f x =
        fun n => (∏ m : Fin (k + 1), (c m : ℂ)) *
          twistedProdSeq (fun m => α.act (T m)) i j A a b f' x n from
          funext (hf_eq_scale x)]
      simp_rw [multAvg_const_mul]
      simpa using hx.const_mul (∏ m : Fin (k + 1), (c m : ℂ))
  choose mSeq hSeq hh_good herr using
    exists_joint_halfspace_approx α T l (hf'_meas l) (hf'_bdd l) hf'l_orth
  let p_approx : ℕ → X → ℂ := fun t x => ∑ s : Fin (mSeq t), hSeq t s x
  let g_seq : ℕ → X → ℤ → ℂ := fun t =>
    twistedProdSeq (fun m => α.act (T m)) i j A a b (Function.update f' l (p_approx t))
  have htr := l1_approx_transfer_gowers_and_nil (α.mp (T l)) zero_le_one
    (fun x n => norm_twistedProdSeq_le (fun m => α.act (T m)) i j A a b hf'_bdd x n)
    (g_seq := g_seq)
    (e := fun t x => ‖f' l x - p_approx t x‖)
    (fun _ _ => norm_nonneg _)
    (fun t => by
      have hp_meas : Measurable (p_approx t) :=
        Finset.measurable_sum _ fun s _ => (hh_good t s).1
      choose Ch hCh using fun s : Fin (mSeq t) => (hh_good t s).2.1
      have hp_bdd : ∀ x, ‖p_approx t x‖ ≤ ∑ s : Fin (mSeq t), max (Ch s) 0 := fun x =>
        le_trans (norm_sum_le _ _)
          (Finset.sum_le_sum fun s _ => le_trans (hCh s x) (le_max_left _ _))
      exact Integrable.of_bound ((hf'_meas l).sub hp_meas).norm.aestronglyMeasurable
        (1 + ∑ s : Fin (mSeq t), max (Ch s) 0)
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact le_trans (norm_sub_le _ _) (add_le_add (hf'_bdd l x) (hp_bdd x))))
    (Summable.of_nonneg_of_le (fun t => integral_nonneg fun _ => norm_nonneg _) herr
      (summable_geometric_of_lt_one (by positivity) (by norm_num)))
    (fun t x n hn => by
      have hupd : Function.update f' l (f' l) = f' := Function.update_eq_self l f'
      conv_lhs => rw [← hupd]
      exact norm_twistedProdSeq_update_sub_le (fun m => α.act (T m)) i j A a b f' l
        (fun m _ y => hf'_bdd m y) (f' l) (p_approx t) x (by omega))
  have hterm_ok : ∀ (t : ℕ) (s : Fin (mSeq t)),
      (∀ᵐ x ∂μ, VanishesGowersAndNil
          (twistedProdSeq (fun q => α.act (T q)) i j A a b
            (Function.update f' l (hSeq t s)) x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
          multAvg w (twistedProdSeq (fun q => α.act (T q)) i j A a b
            (Function.update f' l (hSeq t s)) x) N)
          atTop (nhds 0)) := by
    intro t s
    rcases hh_good t s with ⟨hm, hbdd, φ, hφ, ℱ, hjoin, htail⟩
    exact theorem2b_tail_reduction_twisted α T l i j hij hil hjl φ hφ ℱ A hA a b
      (Function.update f' l (hSeq t s))
      (fun q => by by_cases hq : q = l; subst hq; simpa using hm; simpa [hq] using hf'_meas q)
      (fun q => by by_cases hq : q = l; subst hq; simpa using hbdd; exact ⟨1, fun x => by simpa [hq] using hf'_bdd q x⟩)
      (by rw [Function.update_self, hjoin]; exact hm.stronglyMeasurable)
      (by simpa using htail) hHK
  refine ⟨htr.1 fun t => ?_, fun w hw => htr.2 w hw fun t => ?_⟩
  · filter_upwards [ae_all_iff.mpr fun s => (hterm_ok t s).1] with x hx
    have hfun : g_seq t x = fun n =>
        ∑ s : Fin (mSeq t),
          twistedProdSeq (fun q => α.act (T q)) i j A a b
            (Function.update f' l (hSeq t s)) x n :=
      funext fun n => twistedProdSeq_update_sum _ i j A a b f' l _ (hSeq t) x n
    rw [hfun]
    exact VanishesGowersAndNil.finset_sum _ fun s _ => hx s
  · filter_upwards [ae_all_iff.mpr fun s => (hterm_ok t s).2 w hw] with x hx
    have hfun : g_seq t x = fun n =>
        ∑ s : Fin (mSeq t),
          twistedProdSeq (fun q => α.act (T q)) i j A a b
            (Function.update f' l (hSeq t s)) x n :=
      funext fun n => twistedProdSeq_update_sum _ i j A a b f' l _ (hSeq t) x n
    rw [hfun]
    simp_rw [multAvg_finset_sum]
    simpa using tendsto_finset_sum_normed fun s _ => hx s

end JointHalfspace

end BoxGowers
