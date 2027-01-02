/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs
public import BoxGowers.Proofs.Remark8_Lacunary
public import BoxGowers.Proofs.Theorem5a_GaussianBoost
public import BoxGowers.Proofs.RieszMeasure
public import BoxGowers.Proofs.Theorem5b_RieszCore
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# BoxGowers.Proofs.Theorem5b_MixedGaussian — Mixed Atomic-Plus-Decaying Gaussian `ℤ^r`-Actions

Complete Lean 4 formalization of **Theorem 5(b)** (`thm:gaussian`(b))
of the paper:
1. Nilsequence frequency modulation: `isBasicNilsequence_mul_ePhase`, `isNilsequence_mul_ePhase`,
   and `nilsequence_mul_ePhase_converges`.
2. Pure-point-spectrum simultaneous nilsequence convergence: `HasPurePointSpectrum` and
   `purePointSpectrum_simultaneous_nilsequence_convergence`.
3. Pure-point spectrum of atomic Gaussian `ℤ^r`-actions:
   `stationaryGaussian_hasPurePointSpectrum_of_atomic` and `atomicGaussian_hasPurePointSpectrum`.
4. Full Theorem 5(b) statements:
   `theorem5b_mixed_gaussian_convergence`, `theorem5b_mixed_atomic_gaussian_convergence`,
   and `theorem5b_riesz_separation_witness`.
-/

@[expose] public section

open scoped BigOperators ENNReal Manifold ContDiff commutatorElement
open MeasureTheory ProbabilityTheory Filter Topology

set_option warn.classDefReducibility false

namespace BoxGowers

/-! ### Section 0: Elementary `ePhase`, filter, and product-telescoping helpers -/

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma ePhase_add (s t : ℝ) : ePhase (s + t) = ePhase s * ePhase t := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ePhase_neg (t : ℝ) : ePhase (-t) = starRingEnd ℂ (ePhase t) := by
  unfold ePhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma ePhase_int (k : ℤ) : ePhase (k : ℝ) = 1 := by
  unfold ePhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma ePhase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ePhase (∑ i ∈ s, f i) = ∏ i ∈ s, ePhase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ePhase_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ePhase_add, ih]

private lemma ePhase_continuous : Continuous ePhase := by
  unfold ePhase
  fun_prop

private lemma torusChar_eq_ePhase {r : ℕ} (w : Fin r → ℤ) (θ : Fin r → ℝ) :
    torusChar w (fun c => (θ c : AddCircle (1 : ℝ))) =
      ePhase (∑ c : Fin r, (w c : ℝ) * θ c) := by
  rw [ePhase_sum]
  unfold torusChar
  refine Finset.prod_congr rfl fun c _ => ?_
  change AddCircle.fourier (w c) (θ c : AddCircle (1 : ℝ)) = ePhase ((w c : ℝ) * θ c)
  rw [AddCircle.fourier_coe_apply]
  unfold ePhase
  congr 1
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

private lemma tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {L : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (L i))) :
    Tendsto (fun N => ∑ i ∈ s, f i N) atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma fin_prod_sub_prod_telescope {k : ℕ} (a b : Fin (k + 1) → ℂ) :
    (∏ m : Fin (k + 1), a m) - (∏ m : Fin (k + 1), b m) =
      ∑ l : Fin (k + 1),
        ∏ m : Fin (k + 1),
          if m < l then b m else if m = l then a m - b m else a m := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Fin.prod_univ_succ (f := a), Fin.prod_univ_succ (f := b), Fin.sum_univ_succ]
    have hfirst :
        (∏ m : Fin (k + 2), if m < 0 then b m else if m = 0 then a m - b m else a m) =
          (a 0 - b 0) * ∏ j : Fin (k + 1), a j.succ := by
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero]
    have hrest :
        (∑ l : Fin (k + 1),
          ∏ m : Fin (k + 2),
            if m < l.succ then b m else if m = l.succ then a m - b m else a m) =
        b 0 * ∑ l : Fin (k + 1),
          ∏ j : Fin (k + 1),
            if j < l then b j.succ else if j = l then a j.succ - b j.succ else a j.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fin.prod_univ_succ]
      have h0lt : (0 : Fin (k + 2)) < l.succ := Fin.succ_pos l
      simp only [h0lt, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fin.succ_lt_succ_iff, Fin.succ_inj]
    rw [hfirst, hrest, ← ih (fun j => a j.succ) (fun j => b j.succ)]
    ring

/-! ### Section 1: Nilsequence frequency modulation (`isNilsequence_mul_ePhase`) -/

/-- Additive `ℝ` viewed as a multiplicative abelian Lie group, without polluting global
instances on `Multiplicative ℝ`. -/
@[ext]
private structure MulReal : Type where
  val : ℝ

private instance : Group MulReal where
  mul a b := ⟨a.val + b.val⟩
  one := ⟨0⟩
  inv a := ⟨-a.val⟩
  mul_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  one_mul a := by ext; exact zero_add a.val
  mul_one a := by ext; exact add_zero a.val
  inv_mul_cancel a := by ext; exact neg_add_cancel a.val

private instance : CommGroup MulReal where
  mul_comm a b := by ext; exact add_comm a.val b.val

private lemma mulReal_zpow (a : MulReal) (n : ℤ) : (a ^ n).val = (n : ℝ) * a.val := by
  have hnat : ∀ k : ℕ, (a ^ k).val = (k : ℝ) * a.val := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      change (0 : ℝ) = ((0 : ℕ) : ℝ) * a.val
      simp
    | succ k ih =>
      rw [pow_succ]
      change (a ^ k).val + a.val = ((k + 1 : ℕ) : ℝ) * a.val
      rw [ih]; push_cast; ring
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    rw [zpow_negSucc]
    change -((a ^ (k + 1)).val) = (Int.negSucc k : ℝ) * a.val
    rw [hnat (k + 1), Int.cast_negSucc]
    push_cast; ring

private instance : TopologicalSpace MulReal :=
  TopologicalSpace.induced MulReal.val inferInstance

private def mulRealHomeo : MulReal ≃ₜ ℝ where
  toFun := MulReal.val
  invFun := MulReal.mk
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance : T2Space MulReal :=
  T2Space.of_injective_continuous mulRealHomeo.injective mulRealHomeo.continuous

private instance : SecondCountableTopology MulReal :=
  mulRealHomeo.secondCountableTopology

private instance : ChartedSpace ℝ MulReal where
  atlas := {mulRealHomeo.toOpenPartialHomeomorph}
  chartAt _ := mulRealHomeo.toOpenPartialHomeomorph
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _

private instance : IsManifold 𝓘(ℝ, ℝ) ∞ MulReal := by
  have : HasGroupoid MulReal (contDiffGroupoid ∞ 𝓘(ℝ, ℝ)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    have h1 : e = mulRealHomeo.toOpenPartialHomeomorph := Set.mem_singleton_iff.mp he
    have h2 : e' = mulRealHomeo.toOpenPartialHomeomorph := Set.mem_singleton_iff.mp he'
    subst h1; subst h2
    refine ⟨?_, ?_⟩
    · dsimp only [contDiffPregroupoid]
      have hEq : (𝓘(ℝ, ℝ) ∘ (mulRealHomeo.toOpenPartialHomeomorph.symm ≫ₕ
          mulRealHomeo.toOpenPartialHomeomorph) ∘ 𝓘(ℝ, ℝ).symm : ℝ → ℝ) = id := by
        ext t; rfl
      rw [hEq]
      exact contDiffOn_id
    · dsimp only [contDiffPregroupoid]
      have hEq : (𝓘(ℝ, ℝ) ∘ (mulRealHomeo.toOpenPartialHomeomorph.symm ≫ₕ
          mulRealHomeo.toOpenPartialHomeomorph).symm ∘ 𝓘(ℝ, ℝ).symm : ℝ → ℝ) = id := by
        ext t; rfl
      rw [hEq]
      exact contDiffOn_id
  exact ⟨⟩

private instance : LieGroup 𝓘(ℝ, ℝ) ∞ MulReal := by
  have : ContMDiffMul 𝓘(ℝ, ℝ) ∞ MulReal := by
    refine ⟨?_⟩
    rw [contMDiff_iff]
    refine ⟨?_, fun x y => ?_⟩
    · exact mulRealHomeo.symm.continuous.comp
        ((mulRealHomeo.continuous.comp continuous_fst).add
          (mulRealHomeo.continuous.comp continuous_snd))
    · have hEq : (↑(extChartAt 𝓘(ℝ, ℝ) y) ∘ (fun p : MulReal × MulReal => p.1 * p.2) ∘
          ↑(extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) x).symm) = fun p : ℝ × ℝ => p.1 + p.2 := by
        ext ⟨a, b⟩; rfl
      rw [hEq]
      exact contDiff_add.contDiffOn
  refine ⟨?_⟩
  rw [contMDiff_iff]
  refine ⟨?_, fun x y => ?_⟩
  · exact mulRealHomeo.symm.continuous.comp (mulRealHomeo.continuous.neg)
  · have hEq : (↑(extChartAt 𝓘(ℝ, ℝ) y) ∘ (fun a : MulReal => a⁻¹) ∘
        ↑(extChartAt 𝓘(ℝ, ℝ) x).symm) = fun a : ℝ => -a := by
      ext a; rfl
    rw [hEq]
    exact contDiff_neg.contDiffOn

/-- The discrete cocompact integer subgroup `ℤ ⊆ MulReal`. -/
private def mulInt : Subgroup MulReal where
  carrier := {a : MulReal | ∃ k : ℤ, a.val = (k : ℝ)}
  mul_mem' := by rintro a b ⟨k, hk⟩ ⟨l, hl⟩; exact ⟨k + l, by change a.val + b.val = _; rw [hk, hl]; push_cast; ring⟩
  one_mem' := ⟨0, by change (0 : ℝ) = ((0 : ℤ) : ℝ); simp⟩
  inv_mem' := by rintro a ⟨k, hk⟩; exact ⟨-k, by change -a.val = _; rw [hk]; push_cast; ring⟩

private instance : DiscreteTopology mulInt := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨a, ha⟩
  rcases ha with ⟨k, hk⟩
  have hopen : IsOpen (MulReal.val ⁻¹' Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) :=
    isOpen_Ioo.preimage mulRealHomeo.continuous
  refine isOpen_induced_iff.mpr ⟨MulReal.val ⁻¹' Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), hopen, ?_⟩
  ext ⟨b, hb⟩
  simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · intro ⟨hlo, hhi⟩
    rcases hb with ⟨l, hl⟩
    rw [hl] at hlo hhi
    have h1 : (k : ℤ) - 1 < l := by
      have : ((k - 1 : ℤ) : ℝ) < (l : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2 : l < (k : ℤ) + 1 := by
      have : (l : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hkl : l = k := by omega
    apply Subtype.ext
    ext
    rw [hl, hk, hkl]
  · intro heq
    have hba : b = a := congrArg Subtype.val heq
    rw [hba, hk]
    constructor <;> linarith

private instance : CompactSpace (MulReal ⧸ mulInt) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let g : AddCircle (1 : ℝ) → MulReal ⧸ mulInt :=
    Quotient.lift (fun t : ℝ => QuotientGroup.mk (s := mulInt) (MulReal.mk t)) (by
      intro a b hab
      have hab' : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) := (QuotientAddGroup.leftRel_apply).mp hab
      rcases AddSubgroup.mem_zmultiples_iff.mp hab' with ⟨k, hk⟩
      rw [QuotientGroup.eq]
      refine ⟨k, ?_⟩
      change -a + b = (k : ℝ)
      simpa [zsmul_eq_mul] using hk.symm)
  have hg_cont : Continuous g :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp mulRealHomeo.symm.continuous)
  have hg_surj : Function.Surjective g := by
    intro q
    rcases QuotientGroup.mk_surjective q with ⟨⟨t⟩, rfl⟩
    exact ⟨(t : AddCircle (1 : ℝ)), rfl⟩
  exact ⟨by rw [← hg_surj.range_eq]; exact isCompact_range hg_cont⟩

/-- Continuous linear equivalence `(EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))`. -/
private noncomputable def euclidSnocCLE (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  let eL : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun p =>
        (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
          (Fin.snoc (EuclideanSpace.equiv (Fin d) ℝ p.1) p.2)
      invFun := fun x =>
        ((EuclideanSpace.equiv (Fin d) ℝ).symm
          (Fin.init (EuclideanSpace.equiv (Fin (d + 1)) ℝ x)),
         EuclideanSpace.equiv (Fin (d + 1)) ℝ x (Fin.last d))
      left_inv := fun ⟨u, t⟩ => by
        refine Prod.ext ?_ ?_
        · apply (EuclideanSpace.equiv (Fin d) ℝ).injective
          simp only [ContinuousLinearEquiv.apply_symm_apply]
          exact Fin.init_snoc _ _
        · simp [Fin.snoc_last]
      right_inv := fun x => by
        apply (EuclideanSpace.equiv (Fin (d + 1)) ℝ).injective
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        exact Fin.snoc_init_self _
      map_add' := fun ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ => by
        apply (EuclideanSpace.equiv (Fin (d + 1)) ℝ).injective
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc]
      map_smul' := fun c ⟨u, t⟩ => by
        apply (EuclideanSpace.equiv (Fin (d + 1)) ℝ).injective
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc] }
  eL.toContinuousLinearEquiv

/-- Product Lie group `G × MulReal` wrapped as a dedicated type so its `ChartedSpace`
instance on `EuclideanSpace ℝ (Fin (d + 1))` has zero typeclass diamonds with `ModelProd`. -/
@[ext]
private structure NilExt (G : Type) : Type where
  fst : G
  snd : MulReal

private instance {G : Type} [Group G] : Group (NilExt G) where
  mul a b := ⟨a.fst * b.fst, a.snd * b.snd⟩
  one := ⟨1, 1⟩
  inv a := ⟨a.fst⁻¹, a.snd⁻¹⟩
  mul_assoc a b c := NilExt.ext (mul_assoc a.fst b.fst c.fst) (mul_assoc a.snd b.snd c.snd)
  one_mul a := NilExt.ext (one_mul a.fst) (one_mul a.snd)
  mul_one a := NilExt.ext (mul_one a.fst) (mul_one a.snd)
  inv_mul_cancel a := NilExt.ext (inv_mul_cancel a.fst) (inv_mul_cancel a.snd)

private lemma nilExt_zpow {G : Type} [Group G] (p : NilExt G) (n : ℤ) :
    p ^ n = ⟨p.fst ^ n, p.snd ^ n⟩ := by
  let φ₁ : NilExt G →* G := ⟨⟨NilExt.fst, rfl⟩, fun _ _ => rfl⟩
  let φ₂ : NilExt G →* MulReal := ⟨⟨NilExt.snd, rfl⟩, fun _ _ => rfl⟩
  exact NilExt.ext (map_zpow φ₁ p n) (map_zpow φ₂ p n)

private instance {G : Type} [TopologicalSpace G] : TopologicalSpace (NilExt G) :=
  TopologicalSpace.induced (fun p : NilExt G => (p.fst, p.snd)) inferInstance

private def nilExtHomeo (G : Type) [TopologicalSpace G] : NilExt G ≃ₜ G × MulReal where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance {G : Type} [TopologicalSpace G] [T2Space G] : T2Space (NilExt G) :=
  T2Space.of_injective_continuous (nilExtHomeo G).injective (nilExtHomeo G).continuous

private instance {G : Type} [TopologicalSpace G] [SecondCountableTopology G] :
    SecondCountableTopology (NilExt G) :=
  (nilExtHomeo G).secondCountableTopology

private noncomputable instance nilExtChartedSpace {d : ℕ} {G : Type} [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] :
    ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) (NilExt G) := by
  let e := euclidSnocCLE d
  let h := nilExtHomeo G
  refine
    { atlas := (fun φ : OpenPartialHomeomorph (G × MulReal)
          (ModelProd (EuclideanSpace ℝ (Fin d)) ℝ) =>
        h.toOpenPartialHomeomorph.trans (φ.trans e.toHomeomorph.toOpenPartialHomeomorph)) ''
        atlas (ModelProd (EuclideanSpace ℝ (Fin d)) ℝ) (G × MulReal)
      chartAt := fun p =>
        h.toOpenPartialHomeomorph.trans
          ((chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) ℝ) (h p)).trans
            e.toHomeomorph.toOpenPartialHomeomorph)
      mem_chart_source := fun p => by
        simp [mem_chart_source]
      chart_mem_atlas := fun p =>
        Set.mem_image_of_mem _ (chart_mem_atlas _ (h p)) }

private lemma nilExt_chartAt_mem_target {d : ℕ} {G : Type} [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] (p : NilExt G) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    z ∈ (chartAt (EuclideanSpace ℝ (Fin (d + 1))) p).target ↔
      (euclidSnocCLE d).symm z ∈
        (chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) ℝ) (nilExtHomeo G p)).target := by
  change z ∈ ((nilExtHomeo G).toOpenPartialHomeomorph.trans
    ((chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) ℝ) (nilExtHomeo G p)).trans
      (euclidSnocCLE d).toHomeomorph.toOpenPartialHomeomorph)).target ↔ _
  simp

private lemma nilExt_chartAt_mem_source {d : ℕ} {G : Type} [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] (p q : NilExt G) :
    q ∈ (chartAt (EuclideanSpace ℝ (Fin (d + 1))) p).source ↔
      nilExtHomeo G q ∈
        (chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) ℝ) (nilExtHomeo G p)).source := by
  change q ∈ ((nilExtHomeo G).toOpenPartialHomeomorph.trans
    ((chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) ℝ) (nilExtHomeo G p)).trans
      (euclidSnocCLE d).toHomeomorph.toOpenPartialHomeomorph)).source ↔ _
  simp

private lemma nilExt_chartAt_symm_apply {d : ℕ} {G : Type} [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] (p : NilExt G) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    (chartAt (EuclideanSpace ℝ (Fin (d + 1))) p).symm z =
      (nilExtHomeo G).symm
        ((chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) ℝ) (nilExtHomeo G p)).symm
          ((euclidSnocCLE d).symm z)) := rfl

private instance nilExt_isManifold {d : ℕ} {G : Type} [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G] :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ (NilExt G) := by
  let e := euclidSnocCLE d
  let h := nilExtHomeo G
  have : IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)) ∞ (G × MulReal) := inferInstance
  have : HasGroupoid (NilExt G) (contDiffGroupoid ∞ 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine ⟨fun {c₁ c₂} hc₁ hc₂ => ?_⟩
    rcases hc₁ with ⟨φ₁, hφ₁, rfl⟩
    rcases hc₂ with ⟨φ₂, hφ₂, rfl⟩
    have hcomp : φ₁.symm ≫ₕ φ₂ ∈
        contDiffGroupoid ∞ (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)) :=
      HasGroupoid.compatible hφ₁ hφ₂
    let Iprod := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)
    let S₁ : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Iprod.symm ⁻¹' (φ₁.symm ≫ₕ φ₂).source ∩ Set.range Iprod
    let S₂ : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Iprod.symm ⁻¹' (φ₁.symm ≫ₕ φ₂).target ∩ Set.range Iprod
    have h12 : ContDiffOn ℝ ∞ (Iprod ∘ (φ₁.symm ≫ₕ φ₂) ∘ Iprod.symm) S₁ := hcomp.1
    have h21 : ContDiffOn ℝ ∞ (Iprod ∘ (φ₁.symm ≫ₕ φ₂).symm ∘ Iprod.symm) S₂ := hcomp.2
    have hsrc :
        ((h.toOpenPartialHomeomorph.trans (φ₁.trans e.toHomeomorph.toOpenPartialHomeomorph)).symm ≫ₕ
          (h.toOpenPartialHomeomorph.trans (φ₂.trans e.toHomeomorph.toOpenPartialHomeomorph))).source =
        e.symm ⁻¹' S₁ := by
      ext x
      simp [e, h, S₁, Iprod]
    have htgt :
        ((h.toOpenPartialHomeomorph.trans (φ₁.trans e.toHomeomorph.toOpenPartialHomeomorph)).symm ≫ₕ
          (h.toOpenPartialHomeomorph.trans (φ₂.trans e.toHomeomorph.toOpenPartialHomeomorph))).target =
        e.symm ⁻¹' S₂ := by
      ext x
      simp [e, h, S₂, Iprod]
    have hfun :
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∘
          ((h.toOpenPartialHomeomorph.trans (φ₁.trans e.toHomeomorph.toOpenPartialHomeomorph)).symm ≫ₕ
            (h.toOpenPartialHomeomorph.trans (φ₂.trans e.toHomeomorph.toOpenPartialHomeomorph))) ∘
          𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))).symm :
          EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) =
        fun x => e ((Iprod ∘ (φ₁.symm ≫ₕ φ₂) ∘ Iprod.symm) (e.symm x)) := by
      ext x
      simp [e, h, Iprod]
    have hsymm_fun :
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∘
          ((h.toOpenPartialHomeomorph.trans (φ₁.trans e.toHomeomorph.toOpenPartialHomeomorph)).symm ≫ₕ
            (h.toOpenPartialHomeomorph.trans (φ₂.trans e.toHomeomorph.toOpenPartialHomeomorph))).symm ∘
          𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))).symm :
          EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) =
        fun x => e ((Iprod ∘ (φ₁.symm ≫ₕ φ₂).symm ∘ Iprod.symm) (e.symm x)) := by
      ext x
      simp [e, h, Iprod]
    refine ⟨?_, ?_⟩
    · dsimp only [contDiffPregroupoid]
      have hdom : 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))).symm ⁻¹'
          ((h.toOpenPartialHomeomorph.trans (φ₁.trans e.toHomeomorph.toOpenPartialHomeomorph)).symm ≫ₕ
            (h.toOpenPartialHomeomorph.trans (φ₂.trans e.toHomeomorph.toOpenPartialHomeomorph))).source ∩
          Set.range 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) = e.symm ⁻¹' S₁ := by
        simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hsrc
      rw [hdom, hfun]
      exact e.contDiff.comp_contDiffOn
        (h12.comp e.symm.contDiff.contDiffOn (Set.mapsTo_preimage _ _))
    · dsimp only [contDiffPregroupoid]
      have hdom : 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))).symm ⁻¹'
          ((h.toOpenPartialHomeomorph.trans (φ₁.trans e.toHomeomorph.toOpenPartialHomeomorph)).symm ≫ₕ
            (h.toOpenPartialHomeomorph.trans (φ₂.trans e.toHomeomorph.toOpenPartialHomeomorph))).target ∩
          Set.range 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) = e.symm ⁻¹' S₂ := by
        simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using htgt
      rw [hdom, hsymm_fun]
      exact e.contDiff.comp_contDiffOn
        (h21.comp e.symm.contDiff.contDiffOn (Set.mapsTo_preimage _ _))
  exact ⟨⟩

private instance nilExt_lieGroup {d : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G] :
    LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ (NilExt G) := by
  let e := euclidSnocCLE d
  let h := nilExtHomeo G
  have : LieGroup (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)) ∞ (G × MulReal) := inferInstance
  have : ContMDiffMul 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ (NilExt G) := by
    refine ⟨?_⟩
    have hmul_old := contMDiff_iff.mp
      (ContMDiffMul.contMDiff_mul (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ))
        (n := ∞) (G := G × MulReal))
    rw [contMDiff_iff]
    refine ⟨?_, fun x y => ?_⟩
    · have : (fun p : NilExt G × NilExt G => p.1 * p.2) =
          h.symm ∘ (fun p : (G × MulReal) × (G × MulReal) => p.1 * p.2) ∘
            (fun p : NilExt G × NilExt G => (h p.1, h p.2)) := rfl
      rw [this]
      exact h.symm.continuous.comp (hmul_old.1.comp (h.continuous.prodMap h.continuous))
    · have hold := hmul_old.2 (h x.1, h x.2) (h y)
      let eProd : (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))) ≃L[ℝ]
          ((EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ)) :=
        e.symm.prodCongr e.symm
      have hfun :
          (↑(extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) y) ∘
            (fun p : NilExt G × NilExt G => p.1 * p.2) ∘
            ↑(extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))).prod
              𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) x).symm) =
          fun z => e ((↑(extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)) (h y)) ∘
            (fun p : (G × MulReal) × (G × MulReal) => p.1 * p.2) ∘
            ↑(extChartAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)).prod
              (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ))) (h x.1, h x.2)).symm)
            (eProd z)) := by
        ext ⟨z₁, z₂⟩
        rfl
      have hdom :
          ((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))).prod
              𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) x).target ∩
            ↑(extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))).prod
              𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) x).symm ⁻¹'
              (fun p : NilExt G × NilExt G => p.1 * p.2) ⁻¹'
              (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) y).source) ⊆
          eProd ⁻¹'
            ((extChartAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)).prod
              (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ))) (h x.1, h x.2)).target ∩
              ↑(extChartAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)).prod
                (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ))) (h x.1, h x.2)).symm ⁻¹'
                (fun p : (G × MulReal) × (G × MulReal) => p.1 * p.2) ⁻¹'
                (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)) (h y)).source) := by
        intro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
        refine ⟨?_, ?_⟩
        · have hz1' : z₁ ∈ (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x.1).target := hz₁.2.1
          have hz2' : z₂ ∈ (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x.2).target := hz₁.2.2
          exact ⟨⟨⟨Set.mem_univ _, Set.mem_univ _⟩, ⟨Set.mem_univ _, Set.mem_univ _⟩⟩,
            ⟨(nilExt_chartAt_mem_target x.1 z₁).mp hz1',
             (nilExt_chartAt_mem_target x.2 z₂).mp hz2'⟩⟩
        · simp only [Set.mem_preimage, extChartAt_source] at hz₂ ⊢
          exact (nilExt_chartAt_mem_source y _).mp hz₂
      rw [hfun]
      exact (e.contDiff.comp_contDiffOn
        (hold.comp eProd.contDiff.contDiffOn (Set.mapsTo_preimage _ _))).mono hdom
  refine ⟨?_⟩
  have hinv_old := contMDiff_iff.mp
    (LieGroup.contMDiff_inv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ))
      (n := ∞) (G := G × MulReal))
  rw [contMDiff_iff]
  refine ⟨?_, fun x y => ?_⟩
  · have : (fun a : NilExt G => a⁻¹) = h.symm ∘ (fun a : G × MulReal => a⁻¹) ∘ h := rfl
    rw [this]
    exact h.symm.continuous.comp (hinv_old.1.comp h.continuous)
  · have hold := hinv_old.2 (h x) (h y)
    have hfun :
        (↑(extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) y) ∘
          (fun a : NilExt G => a⁻¹) ∘
          ↑(extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) x).symm) =
        fun z => e ((↑(extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)) (h y)) ∘
          (fun a : G × MulReal => a⁻¹) ∘
          ↑(extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)) (h x)).symm)
          (e.symm z)) := by
      ext z; rfl
    have hdom :
        ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) x).target ∩
          ↑(extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) x).symm ⁻¹'
            (fun a : NilExt G => a⁻¹) ⁻¹'
            (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) y).source) ⊆
        e.symm ⁻¹'
          ((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)) (h x)).target ∩
            ↑(extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)) (h x)).symm ⁻¹'
              (fun a : G × MulReal => a⁻¹) ⁻¹'
              (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, ℝ)) (h y)).source) := by
      intro z ⟨hz₁, hz₂⟩
      refine ⟨?_, ?_⟩
      · have hz1' : z ∈ (chartAt (EuclideanSpace ℝ (Fin (d + 1))) x).target := hz₁.2
        exact ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, (nilExt_chartAt_mem_target x z).mp hz1'⟩
      · simp only [Set.mem_preimage, extChartAt_source] at hz₂ ⊢
        exact (nilExt_chartAt_mem_source y _).mp hz₂
    rw [hfun]
    exact (e.contDiff.comp_contDiffOn
      (hold.comp e.symm.contDiff.contDiffOn (Set.mapsTo_preimage _ _))).mono hdom

private lemma upperCentralSeries_nilExt {G : Type} [Group G] (n : ℕ) (hn : 1 ≤ n)
    (hG : Subgroup.upperCentralSeries G n = ⊤) :
    Subgroup.upperCentralSeries (NilExt G) n = ⊤ := by
  have hmem : ∀ (k : ℕ) (p : NilExt G),
      1 ≤ k → p.fst ∈ Subgroup.upperCentralSeries G k →
      p ∈ Subgroup.upperCentralSeries (NilExt G) k := by
    intro k
    induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro p _ hp
      rw [Subgroup.mem_upperCentralSeries_succ_iff] at hp ⊢
      intro q
      have hcomm_fst : (⁅p, q⁆).fst = ⁅p.fst, q.fst⁆ := rfl
      have hcomm_snd : (⁅p, q⁆).snd = 1 := by
        change p.snd * q.snd * p.snd⁻¹ * q.snd⁻¹ = 1
        ext
        change p.snd.val + q.snd.val + (-p.snd.val) + (-q.snd.val) = 0
        ring
      cases k with
      | zero =>
        have h1 : ⁅p.fst, q.fst⁆ = 1 := by
          have := hp q.fst
          simpa [Subgroup.upperCentralSeries_zero] using this
        have heq : ⁅p, q⁆ = 1 :=
          NilExt.ext (hcomm_fst.trans h1) hcomm_snd
        rw [heq]
        exact (Subgroup.upperCentralSeries (NilExt G) 0).one_mem
      | succ m =>
        exact ih ⁅p, q⁆ (Nat.succ_pos m) (by rw [hcomm_fst]; exact hp q.fst)
  ext p
  simp only [Subgroup.mem_top, iff_true]
  exact hmem n p hn (by rw [hG]; trivial)

private def nilExtLattice {s : ℕ} (M : Nilmanifold s) : Subgroup (NilExt M.G) where
  carrier := {p : NilExt M.G | p.fst ∈ M.Γ ∧ p.snd ∈ mulInt}
  mul_mem' := by rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩; exact ⟨M.Γ.mul_mem ha1 hb1, mulInt.mul_mem ha2 hb2⟩
  one_mem' := ⟨M.Γ.one_mem, mulInt.one_mem⟩
  inv_mem' := by rintro a ⟨ha1, ha2⟩; exact ⟨M.Γ.inv_mem ha1, mulInt.inv_mem ha2⟩

private lemma nilExtLattice_discrete {s : ℕ} (M : Nilmanifold s) :
    DiscreteTopology (nilExtLattice M) := by
  let e : nilExtLattice M ≃ₜ M.Γ × mulInt :=
    { toFun := fun ⟨p, hp1, hp2⟩ => (⟨p.fst, hp1⟩, ⟨p.snd, hp2⟩)
      invFun := fun ⟨⟨g, hg⟩, ⟨t, ht⟩⟩ => ⟨⟨g, t⟩, hg, ht⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      continuous_toFun :=
        Continuous.prodMk
          (((continuous_fst.comp (nilExtHomeo M.G).continuous).comp continuous_subtypeVal).subtype_mk _)
          (((continuous_snd.comp (nilExtHomeo M.G).continuous).comp continuous_subtypeVal).subtype_mk _)
      continuous_invFun :=
        ((nilExtHomeo M.G).symm.continuous.comp
          ((continuous_subtypeVal.comp continuous_fst).prodMk
            (continuous_subtypeVal.comp continuous_snd))).subtype_mk _ }
  exact e.discreteTopology_iff.mpr inferInstance

private lemma nilExtLattice_cocompact {s : ℕ} (M : Nilmanifold s) :
    CompactSpace (NilExt M.G ⧸ nilExtLattice M) := by
  have : ContinuousMul M.G :=
    ⟨(ContMDiffMul.contMDiff_mul (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin M.dim))) (n := ∞) (G := M.G)).continuous⟩
  have : ContinuousMul MulReal :=
    ⟨(ContMDiffMul.contMDiff_mul (I := 𝓘(ℝ, ℝ)) (n := ∞) (G := MulReal)).continuous⟩
  let f : (M.G ⧸ M.Γ) × (MulReal ⧸ mulInt) → NilExt M.G ⧸ nilExtLattice M :=
    fun pq =>
      Quotient.liftOn₂ pq.1 pq.2
        (fun g t => QuotientGroup.mk (s := nilExtLattice M) ⟨g, t⟩)
        (by
          intro g₁ t₁ g₂ t₂ hg ht
          have hg' : g₁⁻¹ * g₂ ∈ M.Γ := (QuotientGroup.leftRel_apply).mp hg
          have ht' : t₁⁻¹ * t₂ ∈ mulInt := (QuotientGroup.leftRel_apply).mp ht
          rw [QuotientGroup.eq]
          exact ⟨hg', ht'⟩)
  have hf_cont : Continuous f := by
    have hq : Topology.IsQuotientMap
        (Prod.map (QuotientGroup.mk (s := M.Γ)) (QuotientGroup.mk (s := mulInt))) :=
      (IsOpenMap.prodMap (QuotientGroup.isOpenMap_coe (N := M.Γ))
        (QuotientGroup.isOpenMap_coe (N := mulInt))).isQuotientMap
        (QuotientGroup.continuous_mk.prodMap QuotientGroup.continuous_mk)
        (QuotientGroup.mk_surjective.prodMap QuotientGroup.mk_surjective)
    rw [hq.continuous_iff]
    exact QuotientGroup.continuous_mk.comp (nilExtHomeo M.G).symm.continuous
  have hf_surj : Function.Surjective f := by
    intro q
    rcases QuotientGroup.mk_surjective q with ⟨⟨g, t⟩, rfl⟩
    exact ⟨(QuotientGroup.mk g, QuotientGroup.mk t), rfl⟩
  exact ⟨by rw [← hf_surj.range_eq]; exact isCompact_range hf_cont⟩

/-- **Frequency modulation of a basic `s`-step nilsequence:**
for any `s ≥ 1`, any basic `s`-step nilsequence `w`, and any `β : ℝ`,
`fun n => w n * ePhase (β * (n : ℝ))` is again a basic `s`-step nilsequence. -/
theorem isBasicNilsequence_mul_ePhase {s : ℕ} {w : ℤ → ℂ}
    (hw : IsBasicNilsequence s w) (β : ℝ) :
    IsBasicNilsequence s (fun n : ℤ => w n * ePhase (β * (n : ℝ))) := by
  rcases hw with ⟨hs, M, F, hw_eq⟩
  have : DiscreteTopology (nilExtLattice M) := nilExtLattice_discrete M
  have : CompactSpace (NilExt M.G ⧸ nilExtLattice M) := nilExtLattice_cocompact M
  let M' : Nilmanifold s :=
    { dim := M.dim + 1
      G := NilExt M.G
      step_le := upperCentralSeries_nilExt s hs M.step_le
      Γ := nilExtLattice M
      g := ⟨M.g, ⟨β⟩⟩
      x₀ := ⟨M.x₀, 1⟩ }
  let F'_fun : M'.G ⧸ M'.Γ → ℂ :=
    Quotient.lift (fun p : NilExt M.G => F (QuotientGroup.mk p.fst) * ePhase p.snd.val) (by
      intro p₁ p₂ hrel
      have hrel' : p₁⁻¹ * p₂ ∈ nilExtLattice M := (QuotientGroup.leftRel_apply).mp hrel
      rcases hrel' with ⟨h1, ⟨k, hk⟩⟩
      have hq : (QuotientGroup.mk p₁.fst : M.G ⧸ M.Γ) = QuotientGroup.mk p₂.fst :=
        QuotientGroup.eq.mpr h1
      have ht : p₂.snd.val = p₁.snd.val + (k : ℝ) := by
        have : -p₁.snd.val + p₂.snd.val = (k : ℝ) := hk
        linarith
      rw [hq, ht, ePhase_add, ePhase_int, mul_one])
  have hF'_cont : Continuous F'_fun :=
    (QuotientGroup.isQuotientMap_mk M'.Γ).continuous_iff.mpr
      ((F.continuous.comp (QuotientGroup.continuous_mk.comp
        (continuous_fst.comp (nilExtHomeo M.G).continuous))).mul
        (ePhase_continuous.comp (mulRealHomeo.continuous.comp
          (continuous_snd.comp (nilExtHomeo M.G).continuous))))
  refine ⟨hs, M', ⟨F'_fun, hF'_cont⟩, fun n => ?_⟩
  change w n * ePhase (β * (n : ℝ)) =
    F (QuotientGroup.mk (M'.g ^ n * M'.x₀).fst) * ePhase (M'.g ^ n * M'.x₀).snd.val
  have hpow : M'.g ^ n * M'.x₀ = ⟨M.g ^ n * M.x₀, (MulReal.mk β) ^ n * 1⟩ := by
    change (NilExt.mk M.g (MulReal.mk β)) ^ n * NilExt.mk M.x₀ 1 = _
    rw [nilExt_zpow]; rfl
  rw [hpow, mul_one, ← hw_eq n, mulReal_zpow, mul_comm (n : ℝ) β]

/-- Frequency modulation preserves `IsStepNilsequence s`. -/
theorem isStepNilsequence_mul_ePhase {s : ℕ} {w : ℤ → ℂ}
    (hw : IsStepNilsequence s w) (β : ℝ) :
    IsStepNilsequence s (fun n : ℤ => w n * ePhase (β * (n : ℝ))) := by
  rcases hw with ⟨hs, happrox⟩
  refine ⟨hs, fun ε hε => ?_⟩
  obtain ⟨v, hv_basic, hv_dist⟩ := happrox ε hε
  refine ⟨fun n => v n * ePhase (β * (n : ℝ)), isBasicNilsequence_mul_ePhase hv_basic β, fun n => ?_⟩
  have hsub : w n * ePhase (β * (n : ℝ)) - v n * ePhase (β * (n : ℝ)) =
      (w n - v n) * ePhase (β * (n : ℝ)) := by ring
  rw [hsub, norm_mul, norm_ePhase, mul_one]
  exact hv_dist n

/-- Frequency modulation preserves `IsNilsequence`. -/
theorem isNilsequence_mul_ePhase {w : ℤ → ℂ} (hw : IsNilsequence w) (β : ℝ) :
    IsNilsequence (fun n : ℤ => w n * ePhase (β * (n : ℝ))) := by
  rcases hw with ⟨s, hs⟩
  exact ⟨s, isStepNilsequence_mul_ePhase hs β⟩

/-- **Cesàro convergence of frequency-modulated nilsequences** (`[Leibman]` + uniform approximation). -/
theorem nilsequence_mul_ePhase_converges
    (hLeib : LeibmanNilsequenceConvergence)
    {w : ℤ → ℂ} (hw : IsNilsequence w) (β : ℝ) :
    ∃ L : ℂ, Tendsto (fun N : ℕ =>
      ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * ePhase (β * (n : ℝ)))
      atTop (nhds L) := by
  rcases isNilsequence_mul_ePhase hw β with ⟨s, _, happrox⟩
  let A : ℕ → ℂ := fun N =>
    ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * ePhase (β * (n : ℝ))
  suffices hC : CauchySeq A from cauchySeq_tendsto_of_complete hC
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨v, hv_basic, hv_dist⟩ := happrox (ε / 4) (by linarith)
  obtain ⟨Lv, hLv⟩ := hLeib s v hv_basic
  have hCv : CauchySeq (fun N : ℕ =>
      ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), v n) := hLv.cauchySeq
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hCv (ε / 2) (by linarith)
  refine ⟨max N₀ 1, fun m hm n hn => ?_⟩
  have hdiff : ∀ N : ℕ, 1 ≤ N →
      ‖A N - ((1 : ℂ) / (N : ℂ)) * ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), v k‖ ≤ ε / 4 := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    dsimp only [A]
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
    have hcoef : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
    rw [hcoef]
    calc
      ((1 : ℝ) / (N : ℝ)) *
          ‖∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), (w k * ePhase (β * (k : ℝ)) - v k)‖
          ≤ ((1 : ℝ) / (N : ℝ)) *
              ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖w k * ePhase (β * (k : ℝ)) - v k‖ := by
            gcongr; exact norm_sum_le _ _
      _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ _k ∈ Finset.Icc (1 : ℤ) (N : ℤ), (ε / 4) := by
            gcongr with k _; exact (hv_dist k).le
      _ = ε / 4 := by
            simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            have hcard : ((N : ℤ) + 1 - 1).toNat = N := by omega
            rw [hcard]; field_simp
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hmn : ‖(((1 : ℂ) / (m : ℂ)) * ∑ k ∈ Finset.Icc (1 : ℤ) (m : ℤ), v k) -
      (((1 : ℂ) / (n : ℂ)) * ∑ k ∈ Finset.Icc (1 : ℤ) (n : ℤ), v k)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₀ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  rw [dist_eq_norm]
  let V : ℕ → ℂ := fun N => ((1 : ℂ) / (N : ℂ)) * ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), v k
  have htri : A m - A n = (A m - V m) + (V m - V n) - (A n - V n) := by ring
  rw [htri]
  have h1 := norm_sub_le ((A m - V m) + (V m - V n)) (A n - V n)
  have h2 := norm_add_le (A m - V m) (V m - V n)
  linarith [hdiff m hm1, hdiff n hn1, hmn]

/-! ### Section 2: Pure-point-spectrum simultaneous nilsequence convergence -/

/-- A `ℤ^r`-action `actZ` has pure point spectrum if every bounded measurable function `g : Z → ℂ`
can be approximated arbitrarily closely in `L^2(ν)` by finite sums of products `ψ * χ`, where
each `ψ` is bounded measurable and `ℤ^r`-invariant (`ν`-a.e.), and each `χ` is `1`-bounded
measurable and a joint eigenfunction with some eigenfrequency `θ : Fin r → ℝ` (`ν`-a.e.). -/
def HasPurePointSpectrum {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν) : Prop :=
  ∀ (g : Z → ℂ), Measurable g → (∃ M : ℝ, ∀ z, ‖g z‖ ≤ M) →
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (ψ χ : Fin n → Z → ℂ) (θ : Fin n → Fin r → ℝ),
      (∀ i, Measurable (ψ i)) ∧
      (∀ i, ∃ C : ℝ, ∀ z, ‖ψ i z‖ ≤ C) ∧
      (∀ i (v : Fin r → ℤ), (fun z => ψ i (actZ.act (Multiplicative.ofAdd v) z)) =ᵐ[ν] ψ i) ∧
      (∀ i, Measurable (χ i)) ∧
      (∀ i z, ‖χ i z‖ ≤ 1) ∧
      (∀ i (v : Fin r → ℤ),
        (fun z => χ i (actZ.act (Multiplicative.ofAdd v) z)) =ᵐ[ν]
          fun z => ePhase (∑ c : Fin r, (v c : ℝ) * θ i c) * χ i z) ∧
      (∫ z, ‖g z - ∑ i : Fin n, ψ i z * χ i z‖ ^ 2 ∂ν) < ε ^ 2

/-- Packaged pure-point-spectrum finite sum `∑_{i < n} ψ_i * χ_i` with uniform bound `bound`. -/
private structure PurePointSum {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν) where
  n : ℕ
  ψ : Fin n → Z → ℂ
  χ : Fin n → Z → ℂ
  θ : Fin n → Fin r → ℝ
  bound : ℝ
  bound_nn : 0 ≤ bound
  ψ_meas : ∀ i, Measurable (ψ i)
  ψ_bdd : ∀ i, ∃ C : ℝ, ∀ z, ‖ψ i z‖ ≤ C
  ψ_inv : ∀ i (u : Fin r → ℤ), (fun z => ψ i (actZ.act (Multiplicative.ofAdd u) z)) =ᵐ[ν] ψ i
  χ_meas : ∀ i, Measurable (χ i)
  χ_bdd : ∀ i z, ‖χ i z‖ ≤ 1
  χ_eig : ∀ i (u : Fin r → ℤ),
    (fun z => χ i (actZ.act (Multiplicative.ofAdd u) z)) =ᵐ[ν]
      fun z => ePhase (∑ c : Fin r, (u c : ℝ) * θ i c) * χ i z
  eval_bdd : ∀ z, ‖∑ i : Fin n, ψ i z * χ i z‖ ≤ bound

private def PurePointSum.eval {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (P : PurePointSum actZ) (z : Z) : ℂ :=
  ∑ i : Fin P.n, P.ψ i z * P.χ i z

private lemma PurePointSum.eval_meas {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (P : PurePointSum actZ) : Measurable P.eval :=
  Finset.measurable_sum _ fun i _ => (P.ψ_meas i).mul (P.χ_meas i)

private lemma abelianMPS_zpowMap_ofAdd {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν) (v : Fin r → ℤ) (n : ℤ) (z : Z) :
    zpowMap (actZ.act (Multiplicative.ofAdd v)) n z =
      actZ.act (Multiplicative.ofAdd (n • v)) z := by
  have hnat : ∀ (g : Multiplicative (Fin r → ℤ)) (k : ℕ) (y : Z),
      ((actZ.act g).toEquiv ^ k) y = actZ.act (g ^ k) y := by
    intro g k
    induction k with
    | zero => intro y; simp [actZ.act_one]
    | succ k ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', actZ.act_mul, ih]; rfl
  have hsymm : ∀ (g : Multiplicative (Fin r → ℤ)) (y : Z),
      (actZ.act g).symm y = actZ.act g⁻¹ y := by
    intro g y
    have h : actZ.act g (actZ.act g⁻¹ y) = y := by
      rw [← actZ.act_mul, mul_inv_cancel, actZ.act_one]
    exact ((actZ.act g).symm_apply_eq).mpr h.symm
  have hzpow : ∀ (g : Multiplicative (Fin r → ℤ)) (m : ℤ) (y : Z),
      zpowMap (actZ.act g) m y = actZ.act (g ^ m) y := by
    intro g m y
    unfold zpowMap
    cases m with
    | ofNat k =>
      change ((actZ.act g).toEquiv ^ (k : ℤ)) y = actZ.act (g ^ (k : ℤ)) y
      rw [zpow_natCast, zpow_natCast]
      exact hnat g k y
    | negSucc k =>
      have h1 : (actZ.act g).toEquiv⁻¹ = (actZ.act g⁻¹).toEquiv := by
        ext x; exact hsymm g x
      change ((actZ.act g).toEquiv ^ Int.negSucc k) y = _
      rw [zpow_negSucc, ← inv_pow, h1, hnat g⁻¹ (k + 1) y, zpow_negSucc, inv_pow]
  rw [hzpow, ← ofAdd_zsmul]

private lemma isNilsequence_bdd {w : ℤ → ℂ} (hw : IsNilsequence w) :
    ∃ W : ℝ, 0 < W ∧ ∀ n : ℤ, ‖w n‖ ≤ W := by
  rcases hw with ⟨s, _, happrox⟩
  obtain ⟨v, ⟨_, M, F, hv⟩, hdist⟩ := happrox 1 zero_lt_one
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
  refine ⟨max C 0 + 1, by positivity, fun n => ?_⟩
  have hvn : ‖v n‖ ≤ C := by
    rw [hv n]; exact hC _ (Set.mem_univ _)
  calc
    ‖w n‖ = ‖(w n - v n) + v n‖ := by ring_nf
    _ ≤ ‖w n - v n‖ + ‖v n‖ := norm_add_le _ _
    _ ≤ 1 + C := add_le_add (hdist n).le hvn
    _ ≤ max C 0 + 1 := by linarith [le_max_left C 0]

private lemma integral_norm_le_sqrt_integral_sq {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν] {f : Z → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ z, 0 ≤ f z) (hf_bdd : ∃ C : ℝ, ∀ z, f z ≤ C) :
    (∫ z, f z ∂ν) ^ 2 ≤ ∫ z, (f z) ^ 2 ∂ν := by
  rcases hf_bdd with ⟨C, hC⟩
  have hf_int : Integrable f ν :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (max C 0) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hf_nn z)]; exact (hC z).trans (le_max_left _ _))
  have hf2_int : Integrable (fun z => (f z) ^ 2) ν :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable ((max C 0) ^ 2)
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hf_nn z) ((hC z).trans (le_max_left _ _)) 2)
  let c := ∫ z, f z ∂ν
  have hnn : 0 ≤ ∫ z, (f z - c) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun z => (f z - c) ^ 2) = fun z => (f z ^ 2 - 2 * c * f z) + c ^ 2 := by
    ext z; ring
  have hsub_int : Integrable (fun z => f z ^ 2 - 2 * c * f z) ν :=
    hf2_int.sub (by simpa [mul_assoc] using hf_int.const_mul (2 * c))
  rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
    integral_sub hf2_int (by simpa [mul_assoc] using hf_int.const_mul (2 * c)),
    show (∫ z, 2 * c * f z ∂ν) = 2 * c * ∫ z, f z ∂ν from by
      simpa [mul_assoc] using integral_const_mul (2 * c) f,
    integral_const, probReal_univ, one_smul] at hnn
  dsimp only [c] at hnn
  nlinarith

/-- Step B: simultaneous nilsequence convergence for tuples of `PurePointSum`. -/
private lemma purePointSum_simultaneous_convergence
    {k r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    (v : Fin (k + 1) → Fin r → ℤ)
    (P : Fin (k + 1) → PurePointSum actZ)
    (hLeib : LeibmanNilsequenceConvergence) :
    ∀ᵐ z ∂ν, ∀ w : ℤ → ℂ, IsNilsequence w →
      ∃ L : ℂ, Tendsto (fun N : ℕ =>
        multAvg (fun t => w (t : ℤ))
          (prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m)))
            (fun m => (P m).eval) z) N)
        atTop (nhds L) := by
  have hinv_all : ∀ᵐ z ∂ν, ∀ (m : Fin (k + 1)) (i : Fin (P m).n) (u : Fin r → ℤ),
      (P m).ψ i (actZ.act (Multiplicative.ofAdd u) z) = (P m).ψ i z :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun i => ae_all_iff.mpr fun u => (P m).ψ_inv i u
  have heig_all : ∀ᵐ z ∂ν, ∀ (m : Fin (k + 1)) (i : Fin (P m).n) (u : Fin r → ℤ),
      (P m).χ i (actZ.act (Multiplicative.ofAdd u) z) =
        ePhase (∑ c : Fin r, (u c : ℝ) * (P m).θ i c) * (P m).χ i z :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun i => ae_all_iff.mpr fun u => (P m).χ_eig i u
  filter_upwards [hinv_all, heig_all] with z hψz hχz
  intro w hw
  let coeff : ((m : Fin (k + 1)) → Fin (P m).n) → ℂ := fun α =>
    ∏ m : Fin (k + 1), ((P m).ψ (α m) z * (P m).χ (α m) z)
  let freq : ((m : Fin (k + 1)) → Fin (P m).n) → ℝ := fun α =>
    ∑ m : Fin (k + 1), ∑ c : Fin r, (v m c : ℝ) * (P m).θ (α m) c
  have hterm_conv : ∀ α : (m : Fin (k + 1)) → Fin (P m).n,
      ∃ L : ℂ, Tendsto (fun N : ℕ =>
        ((1 : ℂ) / (N : ℂ)) * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          w t * ePhase (freq α * (t : ℝ))) atTop (nhds L) :=
    fun α => nilsequence_mul_ePhase_converges hLeib hw (freq α)
  choose Lα hLα using hterm_conv
  refine ⟨∑ α : (m : Fin (k + 1)) → Fin (P m).n, coeff α * Lα α, ?_⟩
  have hsum_tend : Tendsto (fun N : ℕ =>
      ∑ α : (m : Fin (k + 1)) → Fin (P m).n,
        coeff α * (((1 : ℂ) / (N : ℂ)) * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          w t * ePhase (freq α * (t : ℝ))))
      atTop (nhds (∑ α : (m : Fin (k + 1)) → Fin (P m).n, coeff α * Lα α)) :=
    tendsto_finset_sum_nhds _ fun α _ => (hLα α).const_mul (coeff α)
  refine hsum_tend.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  have hN0 : N ≠ 0 := by omega
  simp only [multAvg, hN0, ↓reduceIte]
  have hIcc : ∀ f : ℤ → ℂ,
      ∑ t ∈ Finset.Icc (1 : ℕ) N, f (t : ℤ) = ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), f t := by
    intro f
    refine Finset.sum_nbij' (fun t : ℕ => (t : ℤ)) (fun t : ℤ => t.toNat) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t _; simp
    · intro t ht; simp only [Finset.mem_Icc] at ht; omega
    · intro t _; rfl
  rw [hIcc (fun t => w t * prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m)))
    (fun m => (P m).eval) z t)]
  have hprod_eq : ∀ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m)))
        (fun m => (P m).eval) z t =
      ∑ α : (m : Fin (k + 1)) → Fin (P m).n, coeff α * ePhase (freq α * (t : ℝ)) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    simp only [prodSeq, ht1, ↓reduceIte, PurePointSum.eval]
    have hshift : ∀ m : Fin (k + 1),
        (∑ i : Fin (P m).n,
          (P m).ψ i (zpowMap (actZ.act (Multiplicative.ofAdd (v m))) t z) *
            (P m).χ i (zpowMap (actZ.act (Multiplicative.ofAdd (v m))) t z)) =
        ∑ i : Fin (P m).n,
          ((P m).ψ i z * (P m).χ i z) * ePhase ((∑ c : Fin r, (v m c : ℝ) * (P m).θ i c) * (t : ℝ)) := by
      intro m
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abelianMPS_zpowMap_ofAdd, hψz, hχz]
      have harg : (∑ c : Fin r, (((t • v m) c : ℤ) : ℝ) * (P m).θ i c) =
          (∑ c : Fin r, (v m c : ℝ) * (P m).θ i c) * (t : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring
      rw [harg]; ring
    simp_rw [hshift]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.prod_mul_distrib]
    dsimp only [coeff, freq]
    congr 1
    rw [Finset.sum_mul, ePhase_sum]
  calc
    ∑ α : (m : Fin (k + 1)) → Fin (P m).n,
        coeff α * (((1 : ℂ) / (N : ℂ)) * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          w t * ePhase (freq α * (t : ℝ)))
        = ((1 : ℂ) / (N : ℂ)) * ∑ α : (m : Fin (k + 1)) → Fin (P m).n,
            ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              w t * (coeff α * ePhase (freq α * (t : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun t _ => by ring
    _ = ((1 : ℂ) / (N : ℂ)) * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          w t * ∑ α : (m : Fin (k + 1)) → Fin (P m).n, coeff α * ePhase (freq α * (t : ℝ)) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    _ = ((1 : ℂ) / (N : ℂ)) * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          w t * prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m)))
            (fun m => (P m).eval) z t := by
          congr 1
          refine Finset.sum_congr rfl fun t ht => by rw [hprod_eq t ht]

/-- **Simultaneous nilsequence convergence for pure-point-spectrum `ℤ^r`-actions:**
for any `HasPurePointSpectrum actZ`, directions `v : Fin (k + 1) → Fin r → ℤ`,
bounded measurable functions `g : Fin (k + 1) → Z → ℂ`, and `LeibmanNilsequenceConvergence`,
there is a single conull set on which `multAvg w (prodSeq T g z) N` converges simultaneously
for every nilsequence `w`. -/
theorem purePointSpectrum_simultaneous_nilsequence_convergence
    {k r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (hPPS : HasPurePointSpectrum actZ)
    (v : Fin (k + 1) → Fin r → ℤ)
    (g : Fin (k + 1) → Z → ℂ)
    (hg_meas : ∀ m, Measurable (g m))
    (hg_bdd : ∀ m, ∃ M : ℝ, ∀ z, ‖g m z‖ ≤ M)
    (hLeib : LeibmanNilsequenceConvergence) :
    ∀ᵐ z ∂ν, ∀ w : ℤ → ℂ, IsNilsequence w →
      ∃ L : ℂ, Tendsto (fun N : ℕ =>
        multAvg (fun n => w (n : ℤ))
          (prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m))) g z) N)
        atTop (nhds L) := by
  classical
  -- Step 1: Rescale `g m` to `1`-bounded `g' m`.
  let M : Fin (k + 1) → ℝ := fun m => max (Classical.choose (hg_bdd m)) 1
  have hM_pos : ∀ m, 0 < M m := fun m => by dsimp only [M]; positivity
  let g' : Fin (k + 1) → Z → ℂ := fun m z => ((M m : ℝ)⁻¹ : ℂ) * g m z
  have hg'_meas : ∀ m, Measurable (g' m) := fun m => measurable_const.mul (hg_meas m)
  have hg'_bdd : ∀ m z, ‖g' m z‖ ≤ 1 := fun m z => by
    dsimp only [g']
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hM_pos m).le]
    have hle : ‖g m z‖ ≤ M m := (Classical.choose_spec (hg_bdd m) z).trans (le_max_left _ _)
    calc (M m)⁻¹ * ‖g m z‖ ≤ (M m)⁻¹ * M m := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hM_pos m).le)
      _ = 1 := inv_mul_cancel₀ (hM_pos m).ne'
  let scaleC : ℂ := ∏ m : Fin (k + 1), (M m : ℂ)
  have hprod_scale : ∀ z t,
      prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m))) g z t =
        scaleC * prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m))) g' z t := by
    intro z t
    unfold prodSeq
    split_ifs
    · dsimp only [scaleC, g']
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      have hne : (M m : ℂ) ≠ 0 := by exact_mod_cast (hM_pos m).ne'
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · simp
  -- Step 2: Existence of a `PurePointSum` approximating `g' m` within `δ` in `L^1(ν)`.
  have hex_app : ∀ (m : Fin (k + 1)) (δ : ℝ), 0 < δ →
      ∃ P : PurePointSum actZ, (∫ z, ‖g' m z - P.eval z‖ ∂ν) ≤ δ := by
    intro m δ hδ
    obtain ⟨n, ψ, χ, θ, hψm, hψb, hψinv, hχm, hχb, hχeig, hl2⟩ :=
      hPPS (g' m) (hg'_meas m) ⟨1, hg'_bdd m⟩ δ hδ
    let Csum : ℝ := ∑ i : Fin n, max (Classical.choose (hψb i)) 0
    have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun i _ => le_max_right _ _
    have hsum_bdd : ∀ z, ‖∑ i : Fin n, ψ i z * χ i z‖ ≤ Csum := by
      intro z
      calc
        ‖∑ i : Fin n, ψ i z * χ i z‖ ≤ ∑ i : Fin n, ‖ψ i z * χ i z‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, max (Classical.choose (hψb i)) 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul]
            have h1 : ‖ψ i z‖ ≤ max (Classical.choose (hψb i)) 0 :=
              le_trans (Classical.choose_spec (hψb i) z) (le_max_left _ 0)
            have h2 := hχb i z
            nlinarith [norm_nonneg (ψ i z), norm_nonneg (χ i z), le_max_right (Classical.choose (hψb i)) 0]
    let P0 : PurePointSum actZ :=
      { n := n, ψ := ψ, χ := χ, θ := θ, bound := Csum, bound_nn := hCsum_nn,
        ψ_meas := hψm, ψ_bdd := hψb, ψ_inv := hψinv, χ_meas := hχm, χ_bdd := hχb,
        χ_eig := hχeig, eval_bdd := hsum_bdd }
    refine ⟨P0, ?_⟩
    have hsq := integral_norm_le_sqrt_integral_sq (ν := ν)
      (f := fun z => ‖g' m z - P0.eval z‖)
      ((hg'_meas m).sub P0.eval_meas).norm
      (fun _ => norm_nonneg _)
      ⟨1 + Csum, fun z => (norm_sub_le _ _).trans (add_le_add (hg'_bdd m z) (hsum_bdd z))⟩
    have hlt : (∫ z, ‖g' m z - P0.eval z‖ ∂ν) ^ 2 < δ ^ 2 := lt_of_le_of_lt hsq hl2
    have hnn : 0 ≤ ∫ z, ‖g' m z - P0.eval z‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
    nlinarith
  -- Step 3: Recursively build for each `j : ℕ` a tuple `P j : Fin (k + 1) → PurePointSum actZ`
  -- with `(∏_{r < m} ((P j r).bound + 1)) * ∫ ‖g' m - (P j m).eval‖ dν ≤ (1 / 2) ^ j`.
  have hex_tuple : ∀ j : ℕ, ∃ P : Fin (k + 1) → PurePointSum actZ,
      ∀ m : Fin (k + 1),
        (∏ r_idx : Fin (k + 1), if r_idx < m then ((P r_idx).bound + 1) else 1) *
          (∫ z, ‖g' m z - (P m).eval z‖ ∂ν) ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have hrec : ∀ (m : ℕ), m ≤ k + 1 →
        ∃ F : Fin m → PurePointSum actZ,
          ∀ (i : Fin m) (hi : i.1 < k + 1),
            (∏ r_idx : Fin m, if r_idx < i then ((F r_idx).bound + 1) else 1) *
              (∫ z, ‖g' ⟨i.1, hi⟩ z - (F i).eval z‖ ∂ν) ≤ (1 / 2 : ℝ) ^ j := by
      intro m
      induction m with
      | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0⟩
      | succ m ih =>
        intro hm
        obtain ⟨prev, hprev⟩ := ih (by omega)
        let K : ℝ := ∏ r_idx : Fin m, ((prev r_idx).bound + 1)
        have hK_pos : 0 < K := Finset.prod_pos fun r_idx _ => by linarith [(prev r_idx).bound_nn]
        obtain ⟨next, hnext⟩ := hex_app ⟨m, hm⟩ ((1 / 2 : ℝ) ^ j / K) (div_pos (by positivity) hK_pos)
        refine ⟨Fin.snoc (α := fun _ => PurePointSum actZ) prev next, fun i hi => ?_⟩
        by_cases hlast : i = Fin.last m
        · subst hlast
          simp only [Fin.snoc_last]
          have hprod_eq :
              (∏ r_idx : Fin (m + 1), if r_idx < Fin.last m then
                ((Fin.snoc (α := fun _ => PurePointSum actZ) prev next r_idx).bound + 1) else 1) = K := by
            rw [Fin.prod_univ_castSucc]
            simp only [lt_self_iff_false, ↓reduceIte, mul_one]
            refine Finset.prod_congr rfl fun r_idx _ => ?_
            simp [Fin.castSucc_lt_last]
          rw [hprod_eq]
          have hmul := mul_le_mul_of_nonneg_left hnext hK_pos.le
          simpa [mul_div_cancel₀ _ hK_pos.ne'] using hmul
        · have hlt : i.1 < m := by
            have := i.2
            have : i.1 ≠ m := fun h => hlast (Fin.ext h)
            omega
          obtain ⟨r_idx, rfl⟩ : ∃ r_idx : Fin m, i = Fin.castSucc r_idx :=
            ⟨⟨i.1, hlt⟩, Fin.ext rfl⟩
          simp only [Fin.snoc_castSucc]
          have hprod_eq :
              (∏ s_idx : Fin (m + 1), if s_idx < Fin.castSucc r_idx then
                ((Fin.snoc (α := fun _ => PurePointSum actZ) prev next s_idx).bound + 1) else 1) =
              ∏ s_idx : Fin m, if s_idx < r_idx then ((prev s_idx).bound + 1) else 1 := by
            rw [Fin.prod_univ_castSucc]
            have hnot : ¬ (Fin.last m < Fin.castSucc r_idx) := not_lt.mpr (Fin.le_last _)
            simp only [hnot, ↓reduceIte, mul_one]
            refine Finset.prod_congr rfl fun s_idx _ => ?_
            simp [Fin.castSucc_lt_castSucc_iff]
          rw [hprod_eq]
          exact hprev r_idx (by omega)
    obtain ⟨F, hF⟩ := hrec (k + 1) le_rfl
    exact ⟨F, fun m => hF m m.2⟩
  choose P hP using hex_tuple
  let Kcoeff (j : ℕ) (m : Fin (k + 1)) : ℝ :=
    ∏ r_idx : Fin (k + 1), if r_idx < m then ((P j r_idx).bound + 1) else 1
  have hK_nn : ∀ j m, 0 ≤ Kcoeff j m := fun j m =>
    Finset.prod_nonneg fun r_idx _ => by split_ifs <;> linarith [(P j r_idx).bound_nn]
  -- Step 4: Each `P j` converges simultaneously for all nilsequences a.e.
  have hae_approx : ∀ᵐ z ∂ν, ∀ j : ℕ, ∀ w : ℤ → ℂ, IsNilsequence w →
      ∃ L : ℂ, Tendsto (fun N : ℕ =>
        multAvg (fun n => w (n : ℤ))
          (prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m)))
            (fun m => (P j m).eval) z) N)
        atTop (nhds L) :=
    ae_all_iff.mpr fun j => purePointSum_simultaneous_convergence actZ v (P j) hLeib
  -- Step 5: Apply `ae_eventually_birkhoff_le` to `h m j z = Kcoeff j m * ‖g' m z - (P j m).eval z‖`.
  let hfun (m : Fin (k + 1)) (j : ℕ) (z : Z) : ℝ := Kcoeff j m * ‖g' m z - (P j m).eval z‖
  have hae_birk : ∀ᵐ z ∂ν, ∀ m : Fin (k + 1), ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, ∀ j ≥ J, ∀ N : ℕ, 1 ≤ N →
        ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N,
          hfun m j (zpowMap (actZ.act (Multiplicative.ofAdd (v m))) (n : ℤ) z) ≤ ε := by
    refine ae_all_iff.mpr fun m => ?_
    refine ae_eventually_birkhoff_le (actZ.mp (Multiplicative.ofAdd (v m)))
      (fun j z => mul_nonneg (hK_nn j m) (norm_nonneg _))
      (fun j => ?_) (by
        have hdom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
          summable_geometric_of_lt_one (by positivity) (by norm_num)
        refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun z =>
          mul_nonneg (hK_nn j m) (norm_nonneg _)) (fun j => ?_) hdom
        dsimp only [hfun]
        rw [integral_const_mul]
        exact hP j m)
    exact Integrable.of_bound
      ((measurable_const.mul ((hg'_meas m).sub (P j m).eval_meas).norm).aestronglyMeasurable)
      (Kcoeff j m * (1 + (P j m).bound)) (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (hK_nn j m) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (hg'_bdd m z) ((P j m).eval_bdd z))) (hK_nn j m))
  -- Step 6: Combine on the single conull set via Cauchy completeness!
  filter_upwards [hae_approx, hae_birk] with z hz_app hz_birk
  intro w hw
  obtain ⟨W, hW_pos, hW_bdd⟩ := isNilsequence_bdd hw
  let A' : ℕ → ℂ := fun N =>
    multAvg (fun n => w (n : ℤ))
      (prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m))) g' z) N
  have hCauchy : CauchySeq A' := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * W * ((k + 1 : ℕ) : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hexJ : ∀ m : Fin (k + 1), ∃ J : ℕ, ∀ j ≥ J, ∀ N : ℕ, 1 ≤ N →
        ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N,
          hfun m j (zpowMap (actZ.act (Multiplicative.ofAdd (v m))) (n : ℤ) z) ≤ δ :=
      fun m => hz_birk m δ hδ_pos
    choose Jm hJm using hexJ
    let j₀ : ℕ := Finset.univ.sup Jm
    have hj₀ : ∀ m : Fin (k + 1), ∀ N : ℕ, 1 ≤ N →
        ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N,
          hfun m j₀ (zpowMap (actZ.act (Multiplicative.ofAdd (v m))) (n : ℤ) z) ≤ δ :=
      fun m N hN => hJm m j₀ (Finset.le_sup (Finset.mem_univ m)) N hN
    let Aj : ℕ → ℂ := fun N =>
      multAvg (fun n => w (n : ℤ))
        (prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m)))
          (fun m => (P j₀ m).eval) z) N
    have hclose : ∀ N : ℕ, 1 ≤ N → ‖A' N - Aj N‖ ≤ ε / 4 := by
      intro N hN
      have hN0 : N ≠ 0 := by omega
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      dsimp only [A', Aj]
      simp only [multAvg, hN0, ↓reduceIte]
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
      have hcoef : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
      rw [hcoef]
      have hpt : ∀ n ∈ Finset.Icc (1 : ℕ) N,
          ‖w (n : ℤ) * prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m))) g' z (n : ℤ) -
            w (n : ℤ) * prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m)))
              (fun m => (P j₀ m).eval) z (n : ℤ)‖ ≤
          W * ∑ m : Fin (k + 1), hfun m j₀ (zpowMap (actZ.act (Multiplicative.ofAdd (v m))) (n : ℤ) z) := by
        intro n hn
        have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        rw [← mul_sub, norm_mul]
        refine mul_le_mul (hW_bdd (n : ℤ)) ?_ (norm_nonneg _) hW_pos.le
        simp only [prodSeq, hn1, ↓reduceIte]
        rw [fin_prod_sub_prod_telescope]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_prod]
        have hsplit := Finset.mul_prod_erase Finset.univ
          (fun r_idx : Fin (k + 1) =>
            ‖if r_idx < m then (P j₀ r_idx).eval (zpowMap (actZ.act (Multiplicative.ofAdd (v r_idx))) (n : ℤ) z)
              else if r_idx = m then
                g' r_idx (zpowMap (actZ.act (Multiplicative.ofAdd (v r_idx))) (n : ℤ) z) -
                  (P j₀ r_idx).eval (zpowMap (actZ.act (Multiplicative.ofAdd (v r_idx))) (n : ℤ) z)
              else g' r_idx (zpowMap (actZ.act (Multiplicative.ofAdd (v r_idx))) (n : ℤ) z)‖)
          (Finset.mem_univ m)
        rw [← hsplit]
        simp only [lt_self_iff_false, ↓reduceIte]
        have hrest_le :
            ∏ r_idx ∈ Finset.univ.erase m,
              ‖if r_idx < m then (P j₀ r_idx).eval (zpowMap (actZ.act (Multiplicative.ofAdd (v r_idx))) (n : ℤ) z)
                else if r_idx = m then
                  g' r_idx (zpowMap (actZ.act (Multiplicative.ofAdd (v r_idx))) (n : ℤ) z) -
                    (P j₀ r_idx).eval (zpowMap (actZ.act (Multiplicative.ofAdd (v r_idx))) (n : ℤ) z)
                else g' r_idx (zpowMap (actZ.act (Multiplicative.ofAdd (v r_idx))) (n : ℤ) z)‖ ≤
            Kcoeff j₀ m := by
          dsimp only [Kcoeff]
          have hK_split := Finset.mul_prod_erase Finset.univ
            (fun r_idx : Fin (k + 1) => if r_idx < m then ((P j₀ r_idx).bound + 1) else 1)
            (Finset.mem_univ m)
          rw [← hK_split]
          simp only [lt_self_iff_false, ↓reduceIte, one_mul]
          gcongr with r_idx hr
          have hne : r_idx ≠ m := Finset.ne_of_mem_erase hr
          by_cases hlt : r_idx < m
          · simp only [hlt, ↓reduceIte]
            exact ((P j₀ r_idx).eval_bdd _).trans (by linarith)
          · simp only [hlt, hne, ↓reduceIte]
            exact hg'_bdd r_idx _
        dsimp only [hfun]
        rw [mul_comm (Kcoeff j₀ m)]
        exact mul_le_mul_of_nonneg_left hrest_le (norm_nonneg _)
      calc
        ((1 : ℝ) / (N : ℝ)) *
            ‖∑ n ∈ Finset.Icc (1 : ℕ) N,
              (w (n : ℤ) * prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m))) g' z (n : ℤ) -
                w (n : ℤ) * prodSeq (fun m => actZ.act (Multiplicative.ofAdd (v m)))
                  (fun m => (P j₀ m).eval) z (n : ℤ))‖
            ≤ ((1 : ℝ) / (N : ℝ)) *
                ∑ n ∈ Finset.Icc (1 : ℕ) N,
                  (W * ∑ m : Fin (k + 1), hfun m j₀ (zpowMap (actZ.act (Multiplicative.ofAdd (v m))) (n : ℤ) z)) := by
              gcongr
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
        _ = W * ∑ m : Fin (k + 1),
              (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℕ) N,
                hfun m j₀ (zpowMap (actZ.act (Multiplicative.ofAdd (v m))) (n : ℤ) z)) := by
              rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
        _ ≤ W * ∑ _m : Fin (k + 1), δ := by
              gcongr with m _
              exact hj₀ m N hN
        _ = ε / 4 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
              field_simp
    obtain ⟨Lj, hLj⟩ := hz_app j₀ w hw
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hLj.cauchySeq (ε / 2) (by linarith)
    refine ⟨max N₀ 1, fun m hm n hn => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hmn : ‖Aj m - Aj n‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₀ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    rw [dist_eq_norm]
    have htri : A' m - A' n = (A' m - Aj m) + (Aj m - Aj n) - (A' n - Aj n) := by ring
    rw [htri]
    have h1 := norm_sub_le ((A' m - Aj m) + (Aj m - Aj n)) (A' n - Aj n)
    have h2 := norm_add_le (A' m - Aj m) (Aj m - Aj n)
    linarith [hclose m hm1, hclose n hn1, hmn]
  obtain ⟨L', hL'⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨scaleC * L', ?_⟩
  have hlim := hL'.const_mul scaleC
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  have hN0 : N ≠ 0 := by omega
  dsimp only [A']
  simp only [multAvg, hN0, ↓reduceIte, hprod_scale]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

/-! ### Section 3: Pure-point spectrum of atomic Gaussian `ℤ^r`-actions -/

/-! #### 3.1 Algebra closure of `PurePointSum` -/

private def PurePointSum.zero {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν) : PurePointSum actZ where
  n := 0
  ψ := Fin.elim0
  χ := Fin.elim0
  θ := Fin.elim0
  bound := 0
  bound_nn := le_rfl
  ψ_meas := fun i => i.elim0
  ψ_bdd := fun i => i.elim0
  ψ_inv := fun i => i.elim0
  χ_meas := fun i => i.elim0
  χ_bdd := fun i => i.elim0
  χ_eig := fun i => i.elim0
  eval_bdd := fun _ => by simp

private lemma PurePointSum.eval_zero {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν) (z : Z) :
    (PurePointSum.zero actZ).eval z = 0 := by
  unfold PurePointSum.eval PurePointSum.zero
  simp

private def PurePointSum.singleton {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (ψ χ : Z → ℂ) (θ : Fin r → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hψm : Measurable ψ) (hψb : ∀ z, ‖ψ z‖ ≤ C)
    (hψinv : ∀ u : Fin r → ℤ, (fun z => ψ (actZ.act (Multiplicative.ofAdd u) z)) =ᵐ[ν] ψ)
    (hχm : Measurable χ) (hχb : ∀ z, ‖χ z‖ ≤ 1)
    (hχeig : ∀ u : Fin r → ℤ,
      (fun z => χ (actZ.act (Multiplicative.ofAdd u) z)) =ᵐ[ν]
        fun z => ePhase (∑ c : Fin r, (u c : ℝ) * θ c) * χ z) :
    PurePointSum actZ where
  n := 1
  ψ := fun _ => ψ
  χ := fun _ => χ
  θ := fun _ => θ
  bound := C
  bound_nn := hC
  ψ_meas := fun _ => hψm
  ψ_bdd := fun _ => ⟨C, hψb⟩
  ψ_inv := fun _ => hψinv
  χ_meas := fun _ => hχm
  χ_bdd := fun _ => hχb
  χ_eig := fun _ => hχeig
  eval_bdd := fun z => by
    simp only [Fin.sum_univ_one, norm_mul]
    nlinarith [hψb z, hχb z, norm_nonneg (ψ z), norm_nonneg (χ z)]

private lemma PurePointSum.eval_singleton {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (ψ χ : Z → ℂ) (θ : Fin r → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hψm : Measurable ψ) (hψb : ∀ z, ‖ψ z‖ ≤ C)
    (hψinv : ∀ u : Fin r → ℤ, (fun z => ψ (actZ.act (Multiplicative.ofAdd u) z)) =ᵐ[ν] ψ)
    (hχm : Measurable χ) (hχb : ∀ z, ‖χ z‖ ≤ 1)
    (hχeig : ∀ u : Fin r → ℤ,
      (fun z => χ (actZ.act (Multiplicative.ofAdd u) z)) =ᵐ[ν]
        fun z => ePhase (∑ c : Fin r, (u c : ℝ) * θ c) * χ z) (z : Z) :
    (PurePointSum.singleton ψ χ θ C hC hψm hψb hψinv hχm hχb hχeig).eval z = ψ z * χ z := by
  unfold PurePointSum.eval PurePointSum.singleton
  simp

private noncomputable def PurePointSum.const {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν) (c : ℂ) : PurePointSum actZ :=
  PurePointSum.singleton (fun _ => c) (fun _ => 1) 0 ‖c‖ (norm_nonneg c)
    measurable_const (fun _ => le_rfl) (fun _ => EventuallyEq.rfl)
    measurable_const (fun _ => by simp)
    (fun _ => Filter.Eventually.of_forall fun _ => by simp [ePhase_zero])

private lemma PurePointSum.eval_const {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν) (c : ℂ) (z : Z) :
    (PurePointSum.const actZ c).eval z = c := by
  unfold PurePointSum.eval PurePointSum.const PurePointSum.singleton
  simp

private noncomputable def PurePointSum.smul {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (c : ℂ) (P : PurePointSum actZ) : PurePointSum actZ where
  n := P.n
  ψ := fun i z => c * P.ψ i z
  χ := P.χ
  θ := P.θ
  bound := ‖c‖ * P.bound
  bound_nn := mul_nonneg (norm_nonneg c) P.bound_nn
  ψ_meas := fun i => measurable_const.mul (P.ψ_meas i)
  ψ_bdd := fun i => by
    rcases P.ψ_bdd i with ⟨C, hC⟩
    refine ⟨‖c‖ * max C 0, fun z => ?_⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hC z).trans (le_max_left _ _)) (norm_nonneg c)
  ψ_inv := fun i u => by
    filter_upwards [P.ψ_inv i u] with z hz
    exact congrArg (c * ·) hz
  χ_meas := P.χ_meas
  χ_bdd := P.χ_bdd
  χ_eig := P.χ_eig
  eval_bdd := fun z => by
    have heq : (∑ i : Fin P.n, (c * P.ψ i z) * P.χ i z) = c * ∑ i : Fin P.n, P.ψ i z * P.χ i z := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, norm_mul]
    exact mul_le_mul_of_nonneg_left (P.eval_bdd z) (norm_nonneg c)

private lemma PurePointSum.eval_smul {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (c : ℂ) (P : PurePointSum actZ) (z : Z) :
    (P.smul c).eval z = c * P.eval z := by
  dsimp only [PurePointSum.eval, PurePointSum.smul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private def PurePointSum.add {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (P Q : PurePointSum actZ) : PurePointSum actZ where
  n := P.n + Q.n
  ψ := Fin.addCases P.ψ Q.ψ
  χ := Fin.addCases P.χ Q.χ
  θ := Fin.addCases P.θ Q.θ
  bound := P.bound + Q.bound
  bound_nn := add_nonneg P.bound_nn Q.bound_nn
  ψ_meas := fun i => Fin.addCases (fun a => by simpa using P.ψ_meas a)
    (fun b => by simpa using Q.ψ_meas b) i
  ψ_bdd := fun i => Fin.addCases (fun a => by simpa using P.ψ_bdd a)
    (fun b => by simpa using Q.ψ_bdd b) i
  ψ_inv := fun i u => Fin.addCases (fun a => by simpa using P.ψ_inv a u)
    (fun b => by simpa using Q.ψ_inv b u) i
  χ_meas := fun i => Fin.addCases (fun a => by simpa using P.χ_meas a)
    (fun b => by simpa using Q.χ_meas b) i
  χ_bdd := fun i z => Fin.addCases (fun a => by simpa using P.χ_bdd a z)
    (fun b => by simpa using Q.χ_bdd b z) i
  χ_eig := fun i u => Fin.addCases (fun a => by simpa using P.χ_eig a u)
    (fun b => by simpa using Q.χ_eig b u) i
  eval_bdd := fun z => by
    have heq : (∑ i : Fin (P.n + Q.n), Fin.addCases P.ψ Q.ψ i z * Fin.addCases P.χ Q.χ i z) =
        (∑ a : Fin P.n, P.ψ a z * P.χ a z) + (∑ b : Fin Q.n, Q.ψ b z * Q.χ b z) := by
      rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (P.eval_bdd z) (Q.eval_bdd z))

private lemma PurePointSum.eval_add {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (P Q : PurePointSum actZ) (z : Z) :
    (P.add Q).eval z = P.eval z + Q.eval z := by
  dsimp only [PurePointSum.eval, PurePointSum.add]
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp

private def PurePointSum.mul {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (P Q : PurePointSum actZ) : PurePointSum actZ where
  n := P.n * Q.n
  ψ := fun idx z =>
    let ab := finProdFinEquiv.symm idx
    P.ψ ab.1 z * Q.ψ ab.2 z
  χ := fun idx z =>
    let ab := finProdFinEquiv.symm idx
    P.χ ab.1 z * Q.χ ab.2 z
  θ := fun idx c =>
    let ab := finProdFinEquiv.symm idx
    P.θ ab.1 c + Q.θ ab.2 c
  bound := P.bound * Q.bound
  bound_nn := mul_nonneg P.bound_nn Q.bound_nn
  ψ_meas := fun idx => (P.ψ_meas _).mul (Q.ψ_meas _)
  ψ_bdd := fun idx => by
    rcases P.ψ_bdd (finProdFinEquiv.symm idx).1 with ⟨C₁, hC₁⟩
    rcases Q.ψ_bdd (finProdFinEquiv.symm idx).2 with ⟨C₂, hC₂⟩
    refine ⟨max C₁ 0 * max C₂ 0, fun z => ?_⟩
    rw [norm_mul]
    exact mul_le_mul ((hC₁ z).trans (le_max_left _ _)) ((hC₂ z).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  ψ_inv := fun idx u => by
    filter_upwards [P.ψ_inv (finProdFinEquiv.symm idx).1 u,
      Q.ψ_inv (finProdFinEquiv.symm idx).2 u] with z hz₁ hz₂
    dsimp only; rw [hz₁, hz₂]
  χ_meas := fun idx => (P.χ_meas _).mul (Q.χ_meas _)
  χ_bdd := fun idx z => by
    dsimp only; rw [norm_mul]
    nlinarith [P.χ_bdd (finProdFinEquiv.symm idx).1 z, Q.χ_bdd (finProdFinEquiv.symm idx).2 z,
      norm_nonneg (P.χ (finProdFinEquiv.symm idx).1 z), norm_nonneg (Q.χ (finProdFinEquiv.symm idx).2 z)]
  χ_eig := fun idx u => by
    filter_upwards [P.χ_eig (finProdFinEquiv.symm idx).1 u,
      Q.χ_eig (finProdFinEquiv.symm idx).2 u] with z hz₁ hz₂
    dsimp only; rw [hz₁, hz₂]
    have hsum : (∑ c : Fin r, (u c : ℝ) * (P.θ (finProdFinEquiv.symm idx).1 c +
          Q.θ (finProdFinEquiv.symm idx).2 c)) =
        (∑ c : Fin r, (u c : ℝ) * P.θ (finProdFinEquiv.symm idx).1 c) +
        (∑ c : Fin r, (u c : ℝ) * Q.θ (finProdFinEquiv.symm idx).2 c) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsum, ePhase_add]; ring
  eval_bdd := fun z => by
    have heq : (∑ idx : Fin (P.n * Q.n),
        (P.ψ (finProdFinEquiv.symm idx).1 z * Q.ψ (finProdFinEquiv.symm idx).2 z) *
        (P.χ (finProdFinEquiv.symm idx).1 z * Q.χ (finProdFinEquiv.symm idx).2 z)) =
        (∑ a : Fin P.n, P.ψ a z * P.χ a z) * (∑ b : Fin Q.n, Q.ψ b z * Q.χ b z) := by
      rw [Fintype.sum_equiv finProdFinEquiv.symm _
        (fun ab : Fin P.n × Fin Q.n => (P.ψ ab.1 z * Q.ψ ab.2 z) * (P.χ ab.1 z * Q.χ ab.2 z))
        (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [heq, norm_mul]
    exact mul_le_mul (P.eval_bdd z) (Q.eval_bdd z) (norm_nonneg _) P.bound_nn

private lemma PurePointSum.eval_mul {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (P Q : PurePointSum actZ) (z : Z) :
    (P.mul Q).eval z = P.eval z * Q.eval z := by
  dsimp only [PurePointSum.eval, PurePointSum.mul]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun ab : Fin P.n × Fin Q.n => (P.ψ ab.1 z * Q.ψ ab.2 z) * (P.χ ab.1 z * Q.χ ab.2 z))
    (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private noncomputable def PurePointSum.pow {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (P : PurePointSum actZ) : ℕ → PurePointSum actZ
  | 0 => PurePointSum.const actZ 1
  | m + 1 => (P.pow m).mul P

private lemma PurePointSum.eval_pow {r : ℕ} {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (P : PurePointSum actZ) (m : ℕ) (z : Z) :
    (P.pow m).eval z = (P.eval z) ^ m := by
  induction m with
  | zero => simp [PurePointSum.pow, PurePointSum.eval_const]
  | succ m ih => rw [PurePointSum.pow, PurePointSum.eval_mul, ih, pow_succ]

private lemma PurePointSum.exists_finsetSum {ι : Type*} {r : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (s : Finset ι) (P : ι → PurePointSum actZ) :
    ∃ Q : PurePointSum actZ, ∀ z, Q.eval z = ∑ i ∈ s, (P i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨PurePointSum.zero actZ, fun z => by simp [PurePointSum.eval_zero]⟩
  | insert a s ha ih =>
    obtain ⟨Q, hQ⟩ := ih
    exact ⟨(P a).add Q, fun z => by rw [PurePointSum.eval_add, hQ z, Finset.sum_insert ha]⟩

private lemma PurePointSum.exists_finsetProd {ι : Type*} {r : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} {actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν}
    (s : Finset ι) (P : ι → PurePointSum actZ) :
    ∃ Q : PurePointSum actZ, ∀ z, Q.eval z = ∏ i ∈ s, (P i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨PurePointSum.const actZ 1, fun z => by simp [PurePointSum.eval_const]⟩
  | insert a s ha ih =>
    obtain ⟨Q, hQ⟩ := ih
    exact ⟨(P a).mul Q, fun z => by rw [PurePointSum.eval_mul, hQ z, Finset.prod_insert ha]⟩

/-! #### 3.2 Elementary `L^2` and complex exponential inequalities -/

private lemma memLp_finset_sum' {ι X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd : MemLp (fun x => f a x + ∑ i ∈ s, f i x) p μ := h1.add h2
    simpa only [Finset.sum_insert ha] using hadd

private lemma continuous_finset_sum' {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {ι X E : Type*} [TopologicalSpace X]
    [CommMonoid E] [TopologicalSpace E] [ContinuousMul E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  set t : ℝ := a - b
  have hfac : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * (t : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    dsimp only [t]; push_cast; ring
  rw [hfac, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1).re = Real.cos t - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1).im = Real.sin t := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [hre, him]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        4 * (Real.sin (t / 2)) ^ 2 := by
      have h1 : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
        simpa [sq] using Real.cos_sq_add_sin_sq t
      have h2 : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
        have hcos2 := Real.cos_two_mul' (t / 2)
        have hcs : Real.cos (t / 2) ^ 2 = 1 - Real.sin (t / 2) ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq (t / 2)]
        have h2t : 2 * (t / 2) = t := by ring
        rw [h2t] at hcos2
        linarith
      linarith
    rw [htrig]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsin_sq : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (t : ℂ)) - 1), abs_nonneg t]

private lemma l2_integral_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ a ^ 2) (hgb : ∫ x, ‖g x‖ ^ 2 ∂μ ≤ b ^ 2) :
    ∫ x, ‖f x + g x‖ ^ 2 ∂μ ≤ (a + b) ^ 2 := by
  have hfg_int : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := by
    have h1 : MemLp (fun x => ‖f x‖) 2 μ := by
      rw [memLp_two_iff_integrable_sq_norm hf_meas.norm]
      simpa using hf
    have h2 : MemLp (fun x => ‖g x‖) 2 μ := by
      rw [memLp_two_iff_integrable_sq_norm hg_meas.norm]
      simpa using hg
    exact h1.integrable_mul h2
  have hcs : ∀ ε : ℝ, 0 < ε →
      2 * ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ε * (∫ x, ‖f x‖ ^ 2 ∂μ) + ε⁻¹ * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    intro ε hε
    have hnn : 0 ≤ ∫ x, (Real.sqrt ε * ‖f x‖ - Real.sqrt ε⁻¹ * ‖g x‖) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : ∀ x, (Real.sqrt ε * ‖f x‖ - Real.sqrt ε⁻¹ * ‖g x‖) ^ 2 =
        (ε * ‖f x‖ ^ 2 + ε⁻¹ * ‖g x‖ ^ 2) - 2 * (‖f x‖ * ‖g x‖) := by
      intro x
      have h1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
      have h2 : Real.sqrt ε⁻¹ ^ 2 = ε⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hε.le)
      have h3 : Real.sqrt ε * Real.sqrt ε⁻¹ = 1 := by
        rw [← Real.sqrt_mul hε.le, mul_inv_cancel₀ hε.ne', Real.sqrt_one]
      have h4 : 2 * (Real.sqrt ε * ‖f x‖) * (Real.sqrt ε⁻¹ * ‖g x‖) = 2 * (‖f x‖ * ‖g x‖) := by
        calc 2 * (Real.sqrt ε * ‖f x‖) * (Real.sqrt ε⁻¹ * ‖g x‖)
            = 2 * (Real.sqrt ε * Real.sqrt ε⁻¹) * (‖f x‖ * ‖g x‖) := by ring
          _ = 2 * 1 * (‖f x‖ * ‖g x‖) := by rw [h3]
          _ = 2 * (‖f x‖ * ‖g x‖) := by ring
      rw [sub_sq, mul_pow, mul_pow, h1, h2, h4]; ring
    simp_rw [hexp] at hnn
    have hI1 : Integrable (fun x => ε * ‖f x‖ ^ 2) μ := hf.const_mul ε
    have hI2 : Integrable (fun x => ε⁻¹ * ‖g x‖ ^ 2) μ := hg.const_mul ε⁻¹
    have hI12 : Integrable (fun x => ε * ‖f x‖ ^ 2 + ε⁻¹ * ‖g x‖ ^ 2) μ := hI1.add hI2
    have hI3 : Integrable (fun x => 2 * (‖f x‖ * ‖g x‖)) μ := hfg_int.const_mul 2
    rw [integral_sub hI12 hI3, integral_add hI1 hI2,
      integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    linarith
  have hprod_le : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ a * b := by
    by_cases ha0 : a = 0
    · subst ha0
      have hf0 : ∫ x, ‖f x‖ ^ 2 ∂μ = 0 :=
        le_antisymm (by simpa using hfa) (integral_nonneg fun _ => sq_nonneg _)
      by_contra hgt
      push Not at hgt
      rw [zero_mul] at hgt
      set I := ∫ x, ‖f x‖ * ‖g x‖ ∂μ
      have hbig := hcs ((∫ x, ‖g x‖ ^ 2 ∂μ + 1) / I) (by positivity)
      rw [hf0, mul_zero, zero_add] at hbig
      have h1 : ((∫ x, ‖g x‖ ^ 2 ∂μ + 1) / I)⁻¹ * (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ I := by
        rw [inv_div]
        have hpos : 0 < ∫ x, ‖g x‖ ^ 2 ∂μ + 1 := by linarith [integral_nonneg (μ := μ) fun x => sq_nonneg ‖g x‖]
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
        nlinarith [integral_nonneg (μ := μ) fun x => sq_nonneg ‖g x‖]
      linarith
    · by_cases hb0 : b = 0
      · subst hb0
        have hg0 : ∫ x, ‖g x‖ ^ 2 ∂μ = 0 :=
          le_antisymm (by simpa using hgb) (integral_nonneg fun _ => sq_nonneg _)
        by_contra hgt
        push Not at hgt
        rw [mul_zero] at hgt
        set I := ∫ x, ‖f x‖ * ‖g x‖ ∂μ
        have hsmall := hcs (I / (∫ x, ‖f x‖ ^ 2 ∂μ + 1)) (by positivity)
        rw [hg0, mul_zero, add_zero] at hsmall
        have hpos : 0 < ∫ x, ‖f x‖ ^ 2 ∂μ + 1 := by linarith [integral_nonneg (μ := μ) fun x => sq_nonneg ‖f x‖]
        have h1 : (I / (∫ x, ‖f x‖ ^ 2 ∂μ + 1)) * (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ I := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
          nlinarith [integral_nonneg (μ := μ) fun x => sq_nonneg ‖f x‖]
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have h1 := hcs (b / a) (div_pos hb_pos ha_pos)
        rw [inv_div] at h1
        have h2 : (b / a) * (∫ x, ‖f x‖ ^ 2 ∂μ) + (a / b) * (∫ x, ‖g x‖ ^ 2 ∂μ) ≤
            (b / a) * a ^ 2 + (a / b) * b ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hfa (by positivity))
            (mul_le_mul_of_nonneg_left hgb (by positivity))
        have h3 : (b / a) * a ^ 2 + (a / b) * b ^ 2 = 2 * (a * b) := by field_simp; ring
        linarith
  have h2fg_int : Integrable (fun x => 2 * (‖f x‖ * ‖g x‖)) μ := hfg_int.const_mul 2
  have hf2fg_int : Integrable (fun x => ‖f x‖ ^ 2 + 2 * (‖f x‖ * ‖g x‖)) μ := hf.add h2fg_int
  have hsum_int : Integrable (fun x => ‖f x‖ ^ 2 + 2 * (‖f x‖ * ‖g x‖) + ‖g x‖ ^ 2) μ :=
    hf2fg_int.add hg
  calc
    ∫ x, ‖f x + g x‖ ^ 2 ∂μ
        ≤ ∫ x, (‖f x‖ ^ 2 + 2 * (‖f x‖ * ‖g x‖) + ‖g x‖ ^ 2) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hsum_int
            (ae_of_all _ fun x => ?_)
          have h := norm_add_le (f x) (g x)
          nlinarith [norm_nonneg (f x + g x), norm_nonneg (f x), norm_nonneg (g x)]
    _ = (∫ x, ‖f x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖f x‖ * ‖g x‖ ∂μ) + (∫ x, ‖g x‖ ^ 2 ∂μ) := by
          rw [integral_add hf2fg_int hg, integral_add hf h2fg_int, integral_const_mul]
    _ ≤ a ^ 2 + 2 * (a * b) + b ^ 2 := by linarith
    _ = (a + b) ^ 2 := by ring

private lemma l2_integral_finset_sum_le {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℂ) (a : ι → ℝ)
    (hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) μ)
    (hf_int : ∀ i ∈ s, Integrable (fun x => ‖f i x‖ ^ 2) μ)
    (ha_nn : ∀ i ∈ s, 0 ≤ a i)
    (hfa : ∀ i ∈ s, ∫ x, ‖f i x‖ ^ 2 ∂μ ≤ (a i) ^ 2) :
    ∫ x, ‖∑ i ∈ s, f i x‖ ^ 2 ∂μ ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    have hsum_memLp : MemLp (fun x => ∑ i ∈ s, f i x) 2 μ :=
      memLp_finset_sum' s f fun i hi =>
        (memLp_two_iff_integrable_sq_norm (hf_meas i (Finset.mem_insert_of_mem hi))).mpr
          (hf_int i (Finset.mem_insert_of_mem hi))
    have hsum_meas : AEStronglyMeasurable (fun x => ∑ i ∈ s, f i x) μ :=
      hsum_memLp.aestronglyMeasurable
    have hsum_int : Integrable (fun x => ‖∑ i ∈ s, f i x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hsum_meas).mp hsum_memLp
    exact l2_integral_add_le
      (hf_int j (Finset.mem_insert_self j s)) hsum_int
      (hf_meas j (Finset.mem_insert_self j s)) hsum_meas
      (ha_nn j (Finset.mem_insert_self j s))
      (Finset.sum_nonneg fun i hi => ha_nn i (Finset.mem_insert_of_mem hi))
      (hfa j (Finset.mem_insert_self j s))
      (ih (fun i hi => hf_meas i (Finset.mem_insert_of_mem hi))
          (fun i hi => hf_int i (Finset.mem_insert_of_mem hi))
          (fun i hi => ha_nn i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfa i (Finset.mem_insert_of_mem hi)))

private lemma norm_finset_prod_sub_le_two_pow {α : Type*} (S : Finset α) (f g : α → ℂ)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ 1) (hg : ∀ i ∈ S, ‖g i‖ ≤ 2) :
    ‖(∏ i ∈ S, f i) - (∏ i ∈ S, g i)‖ ≤ (2 : ℝ) ^ S.card * ∑ i ∈ S, ‖f i - g i‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : f a * (∏ i ∈ S, f i) - g a * (∏ i ∈ S, g i) =
        (f a - g a) * (∏ i ∈ S, f i) + g a * ((∏ i ∈ S, f i) - (∏ i ∈ S, g i)) := by ring
    rw [hsplit]
    have hprod_le1 : ‖∏ i ∈ S, f i‖ ≤ 1 := by
      rw [norm_prod]
      exact finset_prod_le_one_of_nonneg S (fun i => ‖f i‖)
        (fun _ _ => norm_nonneg _) fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : ‖g a‖ ≤ 2 := hg a (Finset.mem_insert_self a S)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (S.card + 1) := one_le_pow₀ (by norm_num)
    have hsum_nn : 0 ≤ ∑ i ∈ S, ‖f i - g i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc
      ‖(f a - g a) * (∏ i ∈ S, f i) + g a * ((∏ i ∈ S, f i) - (∏ i ∈ S, g i))‖
          ≤ ‖(f a - g a) * (∏ i ∈ S, f i)‖ + ‖g a * ((∏ i ∈ S, f i) - (∏ i ∈ S, g i))‖ :=
            norm_add_le _ _
      _ = ‖f a - g a‖ * ‖∏ i ∈ S, f i‖ + ‖g a‖ * ‖(∏ i ∈ S, f i) - (∏ i ∈ S, g i)‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ ‖f a - g a‖ * 1 + 2 * ((2 : ℝ) ^ S.card * ∑ i ∈ S, ‖f i - g i‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hprod_le1 (norm_nonneg _))
              (mul_le_mul hga hih (norm_nonneg _) zero_le_two)
      _ ≤ (2 : ℝ) ^ (S.card + 1) * ‖f a - g a‖ +
            (2 : ℝ) ^ (S.card + 1) * ∑ i ∈ S, ‖f i - g i‖ := by
            have h2mul : 2 * ((2 : ℝ) ^ S.card * ∑ i ∈ S, ‖f i - g i‖) =
                (2 : ℝ) ^ (S.card + 1) * ∑ i ∈ S, ‖f i - g i‖ := by
              rw [pow_succ']; ring
            rw [h2mul]
            nlinarith [norm_nonneg (f a - g a), h2ge1]
      _ = (2 : ℝ) ^ (S.card + 1) * (‖f a - g a‖ + ∑ i ∈ S, ‖f i - g i‖) := by ring

private lemma lp_norm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2netop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hnorm : ‖hf.toLp f‖ = (eLpNorm f 2 μ).toReal := by
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae hf.coeFn_toLp
  rw [hnorm, eLpNorm_eq_eLpNorm' h2ne0 h2netop hf.aestronglyMeasurable, eLpNorm']
  simp only [ENNReal.toReal_ofNat, one_div]
  have hint : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [← eNorm_norm (f x), Real.eNorm_eq_ofReal (norm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

private lemma integrable_finset_sum' {ι X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun x => f a x + ∑ i ∈ s, f i x) μ := h1.add h2
    simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum' {ι X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum' s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma eLpNorm_two_le_iff_integral_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) {a : ℝ} (ha : 0 ≤ a) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal a → ∫ x, ‖f x‖ ^ 2 ∂μ ≤ a ^ 2 := by
  intro h
  have hnorm : ‖hf.toLp f‖ ≤ a := by
    rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
    exact (ENNReal.toReal_le_toReal hf.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top).mpr h
      |>.trans_eq (ENNReal.toReal_ofReal ha)
  rw [← lp_norm_sq_eq_integral hf]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-! #### 3.3 Spectral `L^2`-isometry and atomic eigenfunctions `Z_θ` -/

private lemma torusChar_mul_conj {r : ℕ} (u v : Fin r → ℤ) (θ : Torus r) :
    torusChar u θ * starRingEnd ℂ (torusChar v θ) = torusChar (u - v) θ := by
  unfold torusChar
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  change AddCircle.fourier (u c) (θ c) * starRingEnd ℂ (AddCircle.fourier (v c) (θ c)) =
    AddCircle.fourier ((u - v) c) (θ c)
  rw [← AddCircle.fourier_neg, ← AddCircle.fourier_add]
  simp [sub_eq_add_neg]

private lemma norm_torusChar {r : ℕ} (w : Fin r → ℤ) (θ : Torus r) :
    ‖torusChar w θ‖ = 1 := by
  unfold torusChar
  rw [norm_prod]
  exact Finset.prod_eq_one fun c _ => Circle.norm_coe _

private lemma l2_isometry_gauss_torus {r : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {σ : Measure (Torus r)} [IsFiniteMeasure σ]
    (gauss : StationaryGaussianAction r X μ σ)
    (F : Finset (Fin r → ℤ)) (a : (Fin r → ℤ) → ℂ) :
    ∫ x, ‖∑ v ∈ F, a v * (gauss.coord v x : ℂ)‖ ^ 2 ∂μ =
      ∫ θ, ‖∑ v ∈ F, a v * torusChar v θ‖ ^ 2 ∂σ := by
  apply Complex.ofReal_injective
  have hmemX : MemLp (fun x => ∑ v ∈ F, a v * (gauss.coord v x : ℂ)) 2 μ :=
    memLp_finset_sum' F _ fun v _ =>
      ((Complex.ofRealCLM.comp_memLp' (gauss.gaussian.hasGaussianLaw_eval v).memLp_two).const_mul (a v))
  have hintX : Integrable (fun x => ‖∑ v ∈ F, a v * (gauss.coord v x : ℂ)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hmemX.aestronglyMeasurable).mp hmemX
  have hcontT : Continuous (fun θ : Torus r => ‖∑ v ∈ F, a v * torusChar v θ‖ ^ 2) := by
    have htc : ∀ v : Fin r → ℤ, Continuous (torusChar v) := fun v => by
      unfold torusChar
      exact continuous_finset_prod' _ _ fun c _ =>
        (AddCircle.fourier (v c)).continuous.comp (continuous_apply c)
    exact (continuous_finset_sum' _ _ fun v _ => continuous_const.mul (htc v)).norm.pow 2
  have hintT : Integrable (fun θ => ‖∑ v ∈ F, a v * torusChar v θ‖ ^ 2) σ :=
    hcontT.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomX := Complex.ofRealCLM.integral_comp_comm hintX
  have hcomT := Complex.ofRealCLM.integral_comp_comm hintT
  simp only [Complex.ofRealCLM_apply] at hcomX hcomT
  rw [← hcomX, ← hcomT]
  have hexpX : ∀ x : X, ((‖∑ v ∈ F, a v * (gauss.coord v x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ F, ∑ v ∈ F, (a u * starRingEnd ℂ (a v)) * ((gauss.coord u x * gauss.coord v x : ℝ) : ℂ) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  have hexpT : ∀ θ : Torus r, ((‖∑ v ∈ F, a v * torusChar v θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ F, ∑ v ∈ F, (a u * starRingEnd ℂ (a v)) * torusChar (u - v) θ := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, ← torusChar_mul_conj u v θ]; ring
  simp_rw [hexpX, hexpT]
  have hpairX : ∀ u ∈ F, ∀ v ∈ F,
      Integrable (fun x => (a u * starRingEnd ℂ (a v)) *
        ((gauss.coord u x * gauss.coord v x : ℝ) : ℂ)) μ := fun u _ v _ =>
    (Complex.ofRealCLM.integrable_comp
      ((gauss.gaussian.hasGaussianLaw_eval u).memLp_two.integrable_mul
        (gauss.gaussian.hasGaussianLaw_eval v).memLp_two)).const_mul _
  have hpairT : ∀ u ∈ F, ∀ v ∈ F,
      Integrable (fun θ : Torus r => (a u * starRingEnd ℂ (a v)) * torusChar (u - v) θ) σ := by
    intro u _ v _
    have hcont : Continuous (fun θ : Torus r => (a u * starRingEnd ℂ (a v)) * torusChar (u - v) θ) :=
      continuous_const.mul (continuous_finset_prod' _ _ fun c _ =>
        (AddCircle.fourier ((u - v) c)).continuous.comp (continuous_apply c))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum' F _ fun u hu => integrable_finset_sum' F _ fun v hv => hpairX u hu v hv,
    integral_finset_sum' F _ fun u hu => integrable_finset_sum' F _ fun v hv => hpairT u hu v hv]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [integral_finset_sum' F _ fun v hv => hpairX u hu v hv,
    integral_finset_sum' F _ fun v hv => hpairT u hu v hv]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcom := Complex.ofRealCLM.integral_comp_comm
    ((gauss.gaussian.hasGaussianLaw_eval u).memLp_two.integrable_mul
      (gauss.gaussian.hasGaussianLaw_eval v).memLp_two)
  simp only [Complex.ofRealCLM_apply, Pi.mul_apply] at hcom
  rw [integral_const_mul, integral_const_mul, hcom, gauss.cov_eq u v, fourierCoeffTorus]

private lemma exists_torusTrig_l2_approx {r : ℕ} {σ : Measure (Torus r)} [IsFiniteMeasure σ]
    {h : Torus r → ℂ} (hh : MemLp h 2 σ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset (Fin r → ℤ)) (a : (Fin r → ℤ) → ℂ),
      ∫ θ, ‖h θ - ∑ v ∈ F, a v * torusChar v θ‖ ^ 2 ∂σ < δ ^ 2 := by
  classical
  -- Step 1: Approximate `h` in `L^2(σ)` by a continuous `φ : C(Torus r, ℂ)`.
  obtain ⟨φ_fun, _, hφ_dist, hφ_cont, hφ_memLp⟩ :=
    hh.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (show 0 < δ / 3 by linarith)).ne'
  let φ : C(UnitAddTorus (Fin r), ℂ) := ⟨φ_fun, hφ_cont⟩
  -- Step 2: Approximate `φ` uniformly on `Torus r` by a finite linear combination of `mFourier`.
  have hdense := UnitAddTorus.span_mFourier_closure_eq_top (d := Fin r)
  have hmem_clos : φ ∈ closure ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin r))) :
      Submodule ℂ C(UnitAddTorus (Fin r), ℂ)) : Set C(UnitAddTorus (Fin r), ℂ)) := by
    change φ ∈ ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin r)))).topologicalClosure :
      Set C(UnitAddTorus (Fin r), ℂ))
    rw [hdense]; exact Set.mem_univ _
  let η : ℝ := δ / (3 * (Real.sqrt (σ.real Set.univ) + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨P, hP_span, hP_dist⟩ := Metric.mem_closure_iff.mp hmem_clos η hη_pos
  change P ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin r))) at hP_span
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  rcases hP_span with ⟨c, hc⟩
  refine ⟨c.support, fun v => c v, ?_⟩
  have hP_eq : ∀ θ : Torus r, (∑ v ∈ c.support, c v * torusChar v θ) = P θ := by
    intro θ
    rw [← hc]
    simp only [Finsupp.sum, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rfl
  simp_rw [hP_eq]
  have h1 : ∫ θ, ‖h θ - φ_fun θ‖ ^ 2 ∂σ ≤ (δ / 3) ^ 2 :=
    eLpNorm_two_le_iff_integral_sq_le (hh.sub hφ_memLp) (by linarith) hφ_dist
  have h2 : ∫ θ, ‖φ_fun θ - P θ‖ ^ 2 ∂σ ≤ (δ / 3) ^ 2 := by
    have hpt : ∀ θ : Torus r, ‖φ_fun θ - P θ‖ ^ 2 ≤ η ^ 2 := fun θ => by
      have hlt : ‖P - φ‖ < η := by simpa [dist_eq_norm, norm_sub_rev] using hP_dist
      have hle : ‖φ_fun θ - P θ‖ ≤ η := by
        rw [norm_sub_rev]
        exact ((P - φ).norm_coe_le_norm θ).trans hlt.le
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hcont_diff : Continuous (fun θ : Torus r => ‖φ_fun θ - P θ‖ ^ 2) :=
      (hφ_cont.sub P.continuous).norm.pow 2
    calc
      ∫ θ, ‖φ_fun θ - P θ‖ ^ 2 ∂σ
          ≤ ∫ _θ : Torus r, η ^ 2 ∂σ :=
            integral_mono (hcont_diff.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) hpt
      _ = σ.real Set.univ * η ^ 2 := by simp [Measure.real]
      _ ≤ (Real.sqrt (σ.real Set.univ) + 1) ^ 2 * η ^ 2 := by
            have hle : σ.real Set.univ ≤ (Real.sqrt (σ.real Set.univ) + 1) ^ 2 := by
              have hsq : Real.sqrt (σ.real Set.univ) ^ 2 = σ.real Set.univ :=
                Real.sq_sqrt measureReal_nonneg
              nlinarith [Real.sqrt_nonneg (σ.real Set.univ)]
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = (δ / 3) ^ 2 := by
            dsimp only [η]
            have hne : Real.sqrt (σ.real Set.univ) + 1 ≠ 0 := by positivity
            field_simp
  have hsub_eq : ∀ θ, h θ - P θ = (h θ - φ_fun θ) + (φ_fun θ - P θ) := fun θ => by ring
  simp_rw [hsub_eq]
  have hP_memLp : MemLp (fun θ : Torus r => P θ) 2 σ :=
    P.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htot := l2_integral_add_le
    ((memLp_two_iff_integrable_sq_norm (hh.sub hφ_memLp).aestronglyMeasurable).mp (hh.sub hφ_memLp))
    ((memLp_two_iff_integrable_sq_norm (hφ_memLp.sub hP_memLp).aestronglyMeasurable).mp (hφ_memLp.sub hP_memLp))
    (hh.sub hφ_memLp).aestronglyMeasurable (hφ_memLp.sub hP_memLp).aestronglyMeasurable
    (by linarith) (by linarith) h1 h2
  have hlt_sq : (δ / 3 + δ / 3) ^ 2 < δ ^ 2 := by nlinarith
  exact lt_of_le_of_lt htot hlt_sq

/-- For each `θ : Torus r`, construct the spectral eigenfunction `Z_θ ∈ L^2(X, μ)` as the `L^2`-limit
of trigonometric linear combinations of `gauss.coord` approximating `1_{θ}` in `L^2(Torus r, σ)`. -/
private lemma exists_atomic_eigenfunction {r : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {σ : Measure (Torus r)} [IsFiniteMeasure σ]
    (gauss : StationaryGaussianAction r X μ σ) (θ : Torus r) :
    ∃ (Z : X → ℂ) (Fn : ℕ → Finset (Fin r → ℤ)) (an : ℕ → (Fin r → ℤ) → ℂ),
      Measurable Z ∧ MemLp Z 2 μ ∧
      (∀ n, ∫ η, ‖({θ} : Set (Torus r)).indicator (fun _ => (1 : ℂ)) η -
          ∑ v ∈ Fn n, an n v * torusChar v η‖ ^ 2 ∂σ < ((1 / 2 : ℝ) ^ n) ^ 2) ∧
      (Tendsto (fun n => ∫ x, ‖Z x - ∑ v ∈ Fn n, an n v * (gauss.coord v x : ℂ)‖ ^ 2 ∂μ)
        atTop (nhds 0)) ∧
      (∀ w : Fin r → ℤ,
        (fun x => Z (gauss.action.act (Multiplicative.ofAdd w) x)) =ᵐ[μ]
          fun x => torusChar w θ * Z x) := by
  classical
  let indθ : Torus r → ℂ := ({θ} : Set (Torus r)).indicator (fun _ => (1 : ℂ))
  have hindθ_memLp : MemLp indθ 2 σ :=
    MemLp.of_bound (measurable_const.indicator (measurableSet_singleton θ)).aestronglyMeasurable 1
      (ae_of_all _ fun η => by by_cases hη : η = θ <;> simp [indθ, hη])
  have hex_seq : ∀ n : ℕ, ∃ (F : Finset (Fin r → ℤ)) (a : (Fin r → ℤ) → ℂ),
      ∫ η, ‖indθ η - ∑ v ∈ F, a v * torusChar v η‖ ^ 2 ∂σ < ((1 / 2 : ℝ) ^ n) ^ 2 :=
    fun n => exists_torusTrig_l2_approx hindθ_memLp (by positivity)
  choose Fn an hFn using hex_seq
  let Pn (n : ℕ) (η : Torus r) : ℂ := ∑ v ∈ Fn n, an n v * torusChar v η
  let Yn (n : ℕ) (x : X) : ℂ := ∑ v ∈ Fn n, an n v * (gauss.coord v x : ℂ)
  have hYn_memLp : ∀ n, MemLp (Yn n) 2 μ := fun n =>
    memLp_finset_sum' (Fn n) _ fun v _ =>
      ((Complex.ofRealCLM.comp_memLp' (gauss.gaussian.hasGaussianLaw_eval v).memLp_two).const_mul (an n v))
  have hPn_memLp : ∀ n, MemLp (Pn n) 2 σ := fun n =>
    (continuous_finset_sum' (Fn n) _ fun v _ =>
      continuous_const.mul (continuous_finset_prod' _ _ fun c _ =>
        (AddCircle.fourier (v c)).continuous.comp (continuous_apply c))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- `Yn` is Cauchy in `Lp ℂ 2 μ` via `l2_isometry_gauss_torus`.
  have hdiff_iso : ∀ m n : ℕ,
      ∫ x, ‖Yn m x - Yn n x‖ ^ 2 ∂μ = ∫ η, ‖Pn m η - Pn n η‖ ^ 2 ∂σ := by
    intro m n
    let F := Fn m ∪ Fn n
    let c : (Fin r → ℤ) → ℂ := fun v =>
      (if v ∈ Fn m then an m v else 0) - (if v ∈ Fn n then an n v else 0)
    have hY_eq : ∀ x, Yn m x - Yn n x = ∑ v ∈ F, c v * (gauss.coord v x : ℂ) := fun x => by
      dsimp only [Yn, F, c]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left]
        · exact Finset.sum_congr rfl fun v hv => by simp [hv]
        · intro v _ hv; simp [hv]
      · rw [← Finset.sum_subset Finset.subset_union_right]
        · exact Finset.sum_congr rfl fun v hv => by simp [hv]
        · intro v _ hv; simp [hv]
    have hP_eq : ∀ η, Pn m η - Pn n η = ∑ v ∈ F, c v * torusChar v η := fun η => by
      dsimp only [Pn, F, c]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left]
        · exact Finset.sum_congr rfl fun v hv => by simp [hv]
        · intro v _ hv; simp [hv]
      · rw [← Finset.sum_subset Finset.subset_union_right]
        · exact Finset.sum_congr rfl fun v hv => by simp [hv]
        · intro v _ hv; simp [hv]
    simp_rw [hY_eq, hP_eq]
    exact l2_isometry_gauss_torus gauss F c
  have hCauchy : CauchySeq (fun n => (hYn_memLp n).toLp (Yn n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε / 2 := by
      have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) (ε / 2) (by linarith)
      refine ⟨N, ?_⟩
      have := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hlp_sub : (hYn_memLp m).toLp (Yn m) - (hYn_memLp n).toLp (Yn n) =
        ((hYn_memLp m).sub (hYn_memLp n)).toLp (Yn m - Yn n) :=
      (MemLp.toLp_sub (hYn_memLp m) (hYn_memLp n)).symm
    have hsq : ‖(hYn_memLp m).toLp (Yn m) - (hYn_memLp n).toLp (Yn n)‖ ^ 2 ≤
        ((1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ n) ^ 2 := by
      rw [hlp_sub, lp_norm_sq_eq_integral ((hYn_memLp m).sub (hYn_memLp n))]
      change ∫ x, ‖Yn m x - Yn n x‖ ^ 2 ∂μ ≤ _
      rw [hdiff_iso m n]
      have hsplit : ∀ η, Pn m η - Pn n η = (Pn m η - indθ η) + (indθ η - Pn n η) := fun η => by ring
      simp_rw [hsplit]
      have hm_le : ∫ η, ‖Pn m η - indθ η‖ ^ 2 ∂σ ≤ ((1 / 2 : ℝ) ^ m) ^ 2 := by
        simpa only [norm_sub_rev] using (hFn m).le
      have hn_le : ∫ η, ‖indθ η - Pn n η‖ ^ 2 ∂σ ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := (hFn n).le
      exact l2_integral_add_le
        ((memLp_two_iff_integrable_sq_norm ((hPn_memLp m).sub hindθ_memLp).aestronglyMeasurable).mp
          ((hPn_memLp m).sub hindθ_memLp))
        ((memLp_two_iff_integrable_sq_norm (hindθ_memLp.sub (hPn_memLp n)).aestronglyMeasurable).mp
          (hindθ_memLp.sub (hPn_memLp n)))
        ((hPn_memLp m).sub hindθ_memLp).aestronglyMeasurable
        (hindθ_memLp.sub (hPn_memLp n)).aestronglyMeasurable
        (by positivity) (by positivity) hm_le hn_le
    have hpow_m : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hm
    have hpow_n : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    have hpm_nn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    have hpn_nn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have hpN_nn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    nlinarith [norm_nonneg ((hYn_memLp m).toLp (Yn m) - (hYn_memLp n).toLp (Yn n))]
  obtain ⟨Z_Lp, hZ_tend⟩ := cauchySeq_tendsto_of_complete hCauchy
  let Z : X → ℂ := (Lp.aestronglyMeasurable Z_Lp).mk Z_Lp
  have hZ_meas : Measurable Z := (Lp.aestronglyMeasurable Z_Lp).stronglyMeasurable_mk.measurable
  have hZ_ae : Z =ᵐ[μ] Z_Lp := (Lp.aestronglyMeasurable Z_Lp).ae_eq_mk.symm
  have hZ_memLp : MemLp Z 2 μ := (Lp.memLp Z_Lp).ae_eq hZ_ae.symm
  have hZ_toLp : hZ_memLp.toLp Z = Z_Lp := by
    apply Lp.ext
    exact hZ_memLp.coeFn_toLp.trans hZ_ae
  have hZ_l2_tend : Tendsto (fun n => ∫ x, ‖Z x - Yn n x‖ ^ 2 ∂μ) atTop (nhds 0) := by
    have hnorm_tend : Tendsto (fun n => ‖Z_Lp - (hYn_memLp n).toLp (Yn n)‖ ^ 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => ‖(hYn_memLp n).toLp (Yn n) - Z_Lp‖) atTop (nhds 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hZ_tend
      have h2 := (h1.pow 2).congr fun n => by rw [norm_sub_rev]
      simpa using h2
    refine hnorm_tend.congr fun n => ?_
    rw [← hZ_toLp, ← MemLp.toLp_sub hZ_memLp (hYn_memLp n), lp_norm_sq_eq_integral (hZ_memLp.sub (hYn_memLp n))]
    rfl
  -- Verify eigenfunction property `Z ∘ T^w =ᵐ torusChar w θ * Z`.
  have hZ_eig : ∀ w : Fin r → ℤ,
      (fun x => Z (gauss.action.act (Multiplicative.ofAdd w) x)) =ᵐ[μ]
        fun x => torusChar w θ * Z x := by
    intro w
    have hmp := gauss.action.mp (Multiplicative.ofAdd w)
    have hZshift_memLp : MemLp (fun x => Z (gauss.action.act (Multiplicative.ofAdd w) x)) 2 μ :=
      hZ_memLp.comp_measurePreserving hmp
    have hZmul_memLp : MemLp (fun x => torusChar w θ * Z x) 2 μ := hZ_memLp.const_mul _
    -- Show `∫ ‖Z (T^w x) - torusChar w θ * Z x‖^2 dμ = 0`.
    have hint_zero : ∫ x, ‖Z (gauss.action.act (Multiplicative.ofAdd w) x) - torusChar w θ * Z x‖ ^ 2 ∂μ = 0 := by
      apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
      -- Show `≤ ε^2` for every `ε > 0`.
      by_contra hpos
      push Not at hpos
      set I := ∫ x, ‖Z (gauss.action.act (Multiplicative.ofAdd w) x) - torusChar w θ * Z x‖ ^ 2 ∂μ
      have hε : 0 < Real.sqrt I / 4 := by positivity
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hZ_l2_tend) ((Real.sqrt I / 4) ^ 2) (sq_pos_of_pos hε)
      obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, (2 : ℝ) * (1 / 2 : ℝ) ^ N₂ < Real.sqrt I / 4 := by
        have h0 : Tendsto (fun n : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (2 : ℝ)
        obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp h0) (Real.sqrt I / 4) hε
        refine ⟨N₂, ?_⟩
        have := hN₂ N₂ le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      let n := max N₁ N₂
      have hZn : ∫ x, ‖Z x - Yn n x‖ ^ 2 ∂μ ≤ (Real.sqrt I / 4) ^ 2 := by
        have := hN₁ n (le_max_left _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at this
        exact this.le
      -- Term 1: `∫ ‖Z (T^w x) - Yn n (T^w x)‖^2 dμ = ∫ ‖Z x - Yn n x‖^2 dμ ≤ (√I / 4)^2`.
      have hT1 : ∫ x, ‖Z (gauss.action.act (Multiplicative.ofAdd w) x) -
          Yn n (gauss.action.act (Multiplicative.ofAdd w) x)‖ ^ 2 ∂μ ≤ (Real.sqrt I / 4) ^ 2 := by
        rw [hmp.integral_comp' (g := fun x => ‖Z x - Yn n x‖ ^ 2)]
        exact hZn
      -- Term 2: `∫ ‖Yn n (T^w x) - torusChar w θ * Yn n x‖^2 dμ = ∫ ‖(torusChar w η - torusChar w θ) * Pn n η‖^2 dσ ≤ (√I / 4)^2`.
      have hT2 : ∫ x, ‖Yn n (gauss.action.act (Multiplicative.ofAdd w) x) -
          torusChar w θ * Yn n x‖ ^ 2 ∂μ ≤ (Real.sqrt I / 4) ^ 2 := by
        let Fw := Fn n ∪ (Fn n).image (fun v => v + w)
        let cw : (Fin r → ℤ) → ℂ := fun u =>
          (if u - w ∈ Fn n then an n (u - w) else 0) -
          (if u ∈ Fn n then torusChar w θ * an n u else 0)
        have hY_eq : ∀ x, Yn n (gauss.action.act (Multiplicative.ofAdd w) x) -
            torusChar w θ * Yn n x = ∑ u ∈ Fw, cw u * (gauss.coord u x : ℂ) := fun x => by
          dsimp only [Yn, Fw, cw]
          simp_rw [gauss.shift_eq, sub_mul, Finset.sum_sub_distrib]
          congr 1
          · rw [← Finset.sum_subset Finset.subset_union_right]
            · rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
              refine Finset.sum_congr rfl fun v hv => by simp [hv]
            · intro u _ hu
              have hnot : u - w ∉ Fn n := fun h => hu (Finset.mem_image.mpr ⟨u - w, h, sub_add_cancel u w⟩)
              simp [hnot]
          · rw [Finset.mul_sum, ← Finset.sum_subset Finset.subset_union_left]
            · refine Finset.sum_congr rfl fun v hv => by simp [hv]; ring
            · intro u _ hu; simp [hu]
        have hP_eq : ∀ η, (torusChar w η - torusChar w θ) * Pn n η =
            ∑ u ∈ Fw, cw u * torusChar u η := fun η => by
          dsimp only [Pn, Fw, cw]
          rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          · rw [← Finset.sum_subset Finset.subset_union_right]
            · rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
              refine Finset.sum_congr rfl fun v hv => ?_
              simp only [add_sub_cancel_right, hv, ↓reduceIte]
              have htc : torusChar w η * torusChar v η = torusChar (v + w) η := by
                unfold torusChar
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun c _ => ?_
                change AddCircle.fourier (w c) (η c) * AddCircle.fourier (v c) (η c) =
                  AddCircle.fourier ((v + w) c) (η c)
                rw [← AddCircle.fourier_add, Pi.add_apply, add_comm]
              rw [← htc]; ring
            · intro u _ hu
              have hnot : u - w ∉ Fn n := fun h => hu (Finset.mem_image.mpr ⟨u - w, h, sub_add_cancel u w⟩)
              simp [hnot]
          · rw [← Finset.sum_subset Finset.subset_union_left]
            · refine Finset.sum_congr rfl fun v hv => by simp [hv]; ring
            · intro u _ hu; simp [hu]
        simp_rw [hY_eq]
        rw [l2_isometry_gauss_torus gauss Fw cw]
        simp_rw [← hP_eq]
        have hpt : ∀ η : Torus r,
            ‖(torusChar w η - torusChar w θ) * Pn n η‖ ^ 2 ≤ 4 * ‖indθ η - Pn n η‖ ^ 2 := by
          intro η
          by_cases hη : η = θ
          · subst hη; simp
          · have hind0 : indθ η = 0 := Set.indicator_of_notMem hη _
            rw [hind0, zero_sub, norm_neg, norm_mul, mul_pow]
            have hle2 : ‖torusChar w η - torusChar w θ‖ ≤ 2 := by
              calc ‖torusChar w η - torusChar w θ‖ ≤ ‖torusChar w η‖ + ‖torusChar w θ‖ := norm_sub_le _ _
                _ = 1 + 1 := by rw [norm_torusChar, norm_torusChar]
                _ = 2 := by norm_num
            have hsq4 : ‖torusChar w η - torusChar w θ‖ ^ 2 ≤ 4 := by
              nlinarith [norm_nonneg (torusChar w η - torusChar w θ)]
            exact mul_le_mul_of_nonneg_right hsq4 (sq_nonneg _)
        have hint_rhs : Integrable (fun η => 4 * ‖indθ η - Pn n η‖ ^ 2) σ :=
          ((memLp_two_iff_integrable_sq_norm (hindθ_memLp.sub (hPn_memLp n)).aestronglyMeasurable).mp
            (hindθ_memLp.sub (hPn_memLp n))).const_mul 4
        calc
          ∫ η, ‖(torusChar w η - torusChar w θ) * Pn n η‖ ^ 2 ∂σ
              ≤ ∫ η, 4 * ‖indθ η - Pn n η‖ ^ 2 ∂σ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint_rhs (ae_of_all _ hpt)
          _ = 4 * ∫ η, ‖indθ η - Pn n η‖ ^ 2 ∂σ := integral_const_mul _ _
          _ ≤ 4 * ((1 / 2 : ℝ) ^ n) ^ 2 := mul_le_mul_of_nonneg_left (hFn n).le (by norm_num)
          _ = (2 * (1 / 2 : ℝ) ^ n) ^ 2 := by ring
          _ ≤ (2 * (1 / 2 : ℝ) ^ N₂) ^ 2 := by
                have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₂ :=
                  pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _)
                nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
          _ ≤ (Real.sqrt I / 4) ^ 2 := pow_le_pow_left₀ (by positivity) hN₂.le 2
      -- Term 3: `∫ ‖torusChar w θ * Yn n x - torusChar w θ * Z x‖^2 dμ = ∫ ‖Z x - Yn n x‖^2 dμ ≤ (√I / 4)^2`.
      have hT3 : ∫ x, ‖torusChar w θ * Yn n x - torusChar w θ * Z x‖ ^ 2 ∂μ ≤ (Real.sqrt I / 4) ^ 2 := by
        have hEq : (fun x => ‖torusChar w θ * Yn n x - torusChar w θ * Z x‖ ^ 2) =
            fun x => ‖Z x - Yn n x‖ ^ 2 := by
          ext x
          rw [← mul_sub, norm_mul, norm_torusChar, one_mul, norm_sub_rev]
        rw [hEq]; exact hZn
      -- Combine Terms 1 + 2 + 3 via `l2_integral_add_le`: gives `I ≤ (3 * √I / 4)^2 = 9/16 * I`, contradiction!
      let f1 : X → ℂ := fun x => Z (gauss.action.act (Multiplicative.ofAdd w) x) -
        Yn n (gauss.action.act (Multiplicative.ofAdd w) x)
      let f2 : X → ℂ := fun x => Yn n (gauss.action.act (Multiplicative.ofAdd w) x) -
        torusChar w θ * Yn n x
      let f3 : X → ℂ := fun x => torusChar w θ * Yn n x - torusChar w θ * Z x
      have hf1_m : MemLp f1 2 μ := hZshift_memLp.sub ((hYn_memLp n).comp_measurePreserving hmp)
      have hf2_m : MemLp f2 2 μ := ((hYn_memLp n).comp_measurePreserving hmp).sub ((hYn_memLp n).const_mul _)
      have hf3_m : MemLp f3 2 μ := ((hYn_memLp n).const_mul _).sub hZmul_memLp
      have h12 := l2_integral_add_le
        ((memLp_two_iff_integrable_sq_norm hf1_m.aestronglyMeasurable).mp hf1_m)
        ((memLp_two_iff_integrable_sq_norm hf2_m.aestronglyMeasurable).mp hf2_m)
        hf1_m.aestronglyMeasurable hf2_m.aestronglyMeasurable hε.le hε.le hT1 hT2
      have h123 := l2_integral_add_le
        ((memLp_two_iff_integrable_sq_norm (hf1_m.add hf2_m).aestronglyMeasurable).mp (hf1_m.add hf2_m))
        ((memLp_two_iff_integrable_sq_norm hf3_m.aestronglyMeasurable).mp hf3_m)
        (hf1_m.add hf2_m).aestronglyMeasurable hf3_m.aestronglyMeasurable (by linarith) hε.le h12 hT3
      have hsum_eq : ∀ x, (f1 x + f2 x) + f3 x =
          Z (gauss.action.act (Multiplicative.ofAdd w) x) - torusChar w θ * Z x := fun x => by
        dsimp only [f1, f2, f3]; ring
      change ∫ x, ‖(f1 x + f2 x) + f3 x‖ ^ 2 ∂μ ≤ _ at h123
      simp_rw [hsum_eq] at h123
      have hsqI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hpos.le
      have hbd : I ≤ (9 / 16 : ℝ) * I := by
        calc
          I ≤ (Real.sqrt I / 4 + Real.sqrt I / 4 + Real.sqrt I / 4) ^ 2 := h123
          _ = (9 / 16 : ℝ) * Real.sqrt I ^ 2 := by ring
          _ = (9 / 16 : ℝ) * I := by rw [hsqI]
      linarith
    have hae0 : (fun x => ‖Z (gauss.action.act (Multiplicative.ofAdd w) x) - torusChar w θ * Z x‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        ((memLp_two_iff_integrable_sq_norm (hZshift_memLp.sub hZmul_memLp).aestronglyMeasurable).mp
          (hZshift_memLp.sub hZmul_memLp))).mp hint_zero
    filter_upwards [hae0] with x hx
    simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hx
    exact hx
  exact ⟨Z, Fn, an, hZ_meas, hZ_memLp, hFn, hZ_l2_tend, hZ_eig⟩

/-- `L^2`-approximation of `gauss.coord v` by finite sums `∑ θ ∈ S, torusChar v θ * Z θ`. -/
private lemma coord_sub_atomic_sum_l2_le {r : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {σ : Measure (Torus r)} [IsFiniteMeasure σ]
    (gauss : StationaryGaussianAction r X μ σ)
    (Z : Torus r → X → ℂ) (Fn : Torus r → ℕ → Finset (Fin r → ℤ))
    (an : Torus r → ℕ → (Fin r → ℤ) → ℂ)
    (hZ_memLp : ∀ θ, MemLp (Z θ) 2 μ)
    (hFn : ∀ θ n, ∫ η, ‖({θ} : Set (Torus r)).indicator (fun _ => (1 : ℂ)) η -
        ∑ u ∈ Fn θ n, an θ n u * torusChar u η‖ ^ 2 ∂σ < ((1 / 2 : ℝ) ^ n) ^ 2)
    (hZ_tend : ∀ θ, Tendsto (fun n => ∫ x, ‖Z θ x - ∑ u ∈ Fn θ n, an θ n u * (gauss.coord u x : ℂ)‖ ^ 2 ∂μ)
        atTop (nhds 0))
    (v : Fin r → ℤ) (S : Finset (Torus r)) :
    ∫ x, ‖(gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x‖ ^ 2 ∂μ ≤
      σ.real ((S : Set (Torus r))ᶜ) := by
  classical
  -- Show LHS ≤ σ.real Sᶜ + ε for every `ε > 0` by taking `n` large enough.
  apply le_of_forall_pos_le_add
  intro ε hε
  let R : ℝ := Real.sqrt (σ.real ((S : Set (Torus r))ᶜ))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = σ.real ((S : Set (Torus r))ᶜ) := Real.sq_sqrt measureReal_nonneg
  let δ : ℝ := min (ε / (8 * (R + 1) * ((S.card : ℝ) + 1)))
    (Real.sqrt ε / (4 * ((S.card : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  -- For each `θ ∈ S`, choose `N_θ` such that both `L^2(μ)` and `L^2(σ)` errors are `≤ δ`.
  have hex_n : ∀ θ : Torus r, ∃ N : ℕ, ∀ n ≥ N,
      (∫ x, ‖Z θ x - ∑ u ∈ Fn θ n, an θ n u * (gauss.coord u x : ℂ)‖ ^ 2 ∂μ) ≤ δ ^ 2 ∧
      (∫ η, ‖({θ} : Set (Torus r)).indicator (fun _ => (1 : ℂ)) η -
          ∑ u ∈ Fn θ n, an θ n u * torusChar u η‖ ^ 2 ∂σ) ≤ δ ^ 2 := by
    intro θ
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hZ_tend θ)) (δ ^ 2) (sq_pos_of_pos hδ_pos)
    obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, (1 / 2 : ℝ) ^ N₂ ≤ δ := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp h0) δ hδ_pos
      refine ⟨N₂, ?_⟩
      have := hN₂ N₂ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this.le
    refine ⟨max N₁ N₂, fun n hn => ⟨?_, ?_⟩⟩
    · have := hN₁ n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at this
      exact this.le
    · refine (hFn θ n).le.trans ?_
      have hle : (1 / 2 : ℝ) ^ n ≤ δ :=
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_trans (le_max_right _ _) hn)).trans hN₂
      exact pow_le_pow_left₀ (by positivity) hle 2
  choose Nθ hNθ using hex_n
  let n : ℕ := S.sup Nθ
  let Yθ (θ : Torus r) (x : X) : ℂ := ∑ u ∈ Fn θ n, an θ n u * (gauss.coord u x : ℂ)
  let Pθ (θ : Torus r) (η : Torus r) : ℂ := ∑ u ∈ Fn θ n, an θ n u * torusChar u η
  have hYθ_m : ∀ θ, MemLp (Yθ θ) 2 μ := fun θ =>
    memLp_finset_sum' (Fn θ n) _ fun u _ =>
      ((Complex.ofRealCLM.comp_memLp' (gauss.gaussian.hasGaussianLaw_eval u).memLp_two).const_mul _)
  have hPθ_m : ∀ θ, MemLp (Pθ θ) 2 σ := fun θ =>
    (continuous_finset_sum' (Fn θ n) _ fun u _ =>
      continuous_const.mul (continuous_finset_prod' _ _ fun c _ =>
        (AddCircle.fourier (u c)).continuous.comp (continuous_apply c))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcoord_m : MemLp (fun x => (gauss.coord v x : ℂ)) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (gauss.gaussian.hasGaussianLaw_eval v).memLp_two
  -- Step 1: `L^2(μ)` distance between `∑ θ ∈ S, torusChar v θ * Yθ θ` and `∑ θ ∈ S, torusChar v θ * Z θ` is `≤ S.card * δ`.
  have hYZ : ∫ x, ‖∑ θ ∈ S, torusChar v θ * (Yθ θ x - Z θ x)‖ ^ 2 ∂μ ≤ ((S.card : ℝ) * δ) ^ 2 := by
    have h1 := l2_integral_finset_sum_le S (fun θ x => torusChar v θ * (Yθ θ x - Z θ x)) (fun _ => δ)
      (fun θ _ => (((hYθ_m θ).sub (hZ_memLp θ)).const_mul _).aestronglyMeasurable)
      (fun θ _ => (memLp_two_iff_integrable_sq_norm
        ((((hYθ_m θ).sub (hZ_memLp θ)).const_mul _).aestronglyMeasurable)).mp
        (((hYθ_m θ).sub (hZ_memLp θ)).const_mul _))
      (fun _ _ => hδ_pos.le)
      (fun θ hθ => by
        have hEq : (fun x => ‖torusChar v θ * (Yθ θ x - Z θ x)‖ ^ 2) =
            fun x => ‖Z θ x - Yθ θ x‖ ^ 2 := by
          ext x; rw [norm_mul, norm_torusChar, one_mul, norm_sub_rev]
        rw [hEq]
        exact (hNθ θ n (Finset.le_sup hθ)).1)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  -- Step 2: By `l2_isometry_gauss_torus`, `∫ ‖coord v - ∑ θ ∈ S, torusChar v θ * Yθ θ‖^2 dμ = ∫ ‖torusChar v - ∑ θ ∈ S, torusChar v θ * Pθ θ‖^2 dσ`.
  have hiso : ∫ x, ‖(gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Yθ θ x‖ ^ 2 ∂μ =
      ∫ η, ‖torusChar v η - ∑ θ ∈ S, torusChar v θ * Pθ θ η‖ ^ 2 ∂σ := by
    let Ftot : Finset (Fin r → ℤ) := insert v (S.biUnion fun θ => Fn θ n)
    let ctot : (Fin r → ℤ) → ℂ := fun u =>
      (if u = v then 1 else 0) - ∑ θ ∈ S, torusChar v θ * (if u ∈ Fn θ n then an θ n u else 0)
    have hX_eq : ∀ x, (gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Yθ θ x =
        ∑ u ∈ Ftot, ctot u * (gauss.coord u x : ℂ) := fun x => by
      dsimp only [Yθ, Ftot, ctot]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; simp [huv]
        · intro hv; exact (hv (Finset.mem_insert_self v _)).elim
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_insert v _ |>.trans'
          (Finset.subset_biUnion_of_mem (fun θ => Fn θ n) hθ))]
        · refine Finset.sum_congr rfl fun u hu => by simp [hu]; ring
        · intro u _ hu; simp [hu]
    have hT_eq : ∀ η, torusChar v η - ∑ θ ∈ S, torusChar v θ * Pθ θ η =
        ∑ u ∈ Ftot, ctot u * torusChar u η := fun η => by
      dsimp only [Pθ, Ftot, ctot]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; simp [huv]
        · intro hv; exact (hv (Finset.mem_insert_self v _)).elim
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_insert v _ |>.trans'
          (Finset.subset_biUnion_of_mem (fun θ => Fn θ n) hθ))]
        · refine Finset.sum_congr rfl fun u hu => by simp [hu]; ring
        · intro u _ hu; simp [hu]
    simp_rw [hX_eq, hT_eq]
    exact l2_isometry_gauss_torus gauss Ftot ctot
  -- Step 3: On `Torus r`, `‖torusChar v η - ∑ θ ∈ S, torusChar v θ * 1_{θ} η‖^2` has integral `σ.real Sᶜ`.
  let indSum (η : Torus r) : ℂ := ∑ θ ∈ S, torusChar v θ * ({θ} : Set (Torus r)).indicator (fun _ => (1 : ℂ)) η
  have hindSum_m : MemLp indSum 2 σ :=
    memLp_finset_sum' S _ fun θ _ =>
      (MemLp.of_bound (measurable_const.indicator (measurableSet_singleton θ)).aestronglyMeasurable 1
        (ae_of_all _ fun η => by by_cases hη : η = θ <;> simp [hη])).const_mul _
  have htc_m : MemLp (torusChar v) 2 σ :=
    (continuous_finset_prod' _ _ fun c _ =>
      (AddCircle.fourier (v c)).continuous.comp (continuous_apply c)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcompl_eq : ∫ η, ‖torusChar v η - indSum η‖ ^ 2 ∂σ = σ.real ((S : Set (Torus r))ᶜ) := by
    have hpt : ∀ η : Torus r, ‖torusChar v η - indSum η‖ ^ 2 =
        ((S : Set (Torus r))ᶜ).indicator (fun _ => (1 : ℝ)) η := by
      intro η
      by_cases hη : η ∈ S
      · have hsum : indSum η = torusChar v η := by
          dsimp only [indSum]
          rw [Finset.sum_eq_single η]
          · simp
          · intro θ _ hθη
            simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (Ne.symm hθη))]
          · intro habs; exact (habs hη).elim
        rw [hsum, sub_self, norm_zero, zero_pow (by norm_num),
          Set.indicator_of_notMem (by simp [hη])]
      · have hsum : indSum η = 0 := by
          dsimp only [indSum]
          refine Finset.sum_eq_zero fun θ hθ => ?_
          have hne : η ≠ θ := fun heq => hη (heq ▸ hθ)
          simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne)]
        rw [hsum, sub_zero, norm_torusChar, one_pow,
          Set.indicator_of_mem (by simp [hη])]
    simp_rw [hpt]
    rw [integral_indicator_const _ (S.measurableSet.compl), smul_eq_mul, mul_one]
  -- Step 4: `L^2(σ)` error between `indSum` and `∑ θ ∈ S, torusChar v θ * Pθ θ` is `≤ S.card * δ`.
  have hIP : ∫ η, ‖indSum η - ∑ θ ∈ S, torusChar v θ * Pθ θ η‖ ^ 2 ∂σ ≤ ((S.card : ℝ) * δ) ^ 2 := by
    have hEq : ∀ η, indSum η - ∑ θ ∈ S, torusChar v θ * Pθ θ η =
        ∑ θ ∈ S, torusChar v θ *
          (({θ} : Set (Torus r)).indicator (fun _ => (1 : ℂ)) η - Pθ θ η) := by
      intro η; dsimp only [indSum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun θ _ => by ring
    simp_rw [hEq]
    have h1 := l2_integral_finset_sum_le S
      (fun θ η => torusChar v θ * (({θ} : Set (Torus r)).indicator (fun _ => (1 : ℂ)) η - Pθ θ η))
      (fun _ => δ)
      (fun θ _ => (((MemLp.of_bound (measurable_const.indicator (measurableSet_singleton θ)).aestronglyMeasurable 1
        (ae_of_all _ fun η => by by_cases hη : η = θ <;> simp [hη])).sub (hPθ_m θ)).const_mul _).aestronglyMeasurable)
      (fun θ _ => (memLp_two_iff_integrable_sq_norm
        ((((MemLp.of_bound (measurable_const.indicator (measurableSet_singleton θ)).aestronglyMeasurable 1
          (ae_of_all _ fun η => by by_cases hη : η = θ <;> simp [hη])).sub (hPθ_m θ)).const_mul _).aestronglyMeasurable)).mp
        (((MemLp.of_bound (measurable_const.indicator (measurableSet_singleton θ)).aestronglyMeasurable 1
          (ae_of_all _ fun η => by by_cases hη : η = θ <;> simp [hη])).sub (hPθ_m θ)).const_mul _))
      (fun _ _ => hδ_pos.le)
      (fun θ hθ => by
        have hEq' : (fun η => ‖torusChar v θ * (({θ} : Set (Torus r)).indicator (fun _ => (1 : ℂ)) η - Pθ θ η)‖ ^ 2) =
            fun η => ‖({θ} : Set (Torus r)).indicator (fun _ => (1 : ℂ)) η - Pθ θ η‖ ^ 2 := by
          ext η; rw [norm_mul, norm_torusChar, one_mul]
        rw [hEq']
        exact (hNθ θ n (Finset.le_sup hθ)).2)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  -- Combine Steps 1–4 via `l2_integral_add_le`!
  have hT_tot : ∫ η, ‖torusChar v η - ∑ θ ∈ S, torusChar v θ * Pθ θ η‖ ^ 2 ∂σ ≤
      (R + (S.card : ℝ) * δ) ^ 2 := by
    have hsplit : ∀ η, torusChar v η - ∑ θ ∈ S, torusChar v θ * Pθ θ η =
        (torusChar v η - indSum η) + (indSum η - ∑ θ ∈ S, torusChar v θ * Pθ θ η) := fun η => by ring
    simp_rw [hsplit]
    have hsumP_m : MemLp (fun η => ∑ θ ∈ S, torusChar v θ * Pθ θ η) 2 σ :=
      memLp_finset_sum' S _ fun θ _ => (hPθ_m θ).const_mul _
    exact l2_integral_add_le
      ((memLp_two_iff_integrable_sq_norm (htc_m.sub hindSum_m).aestronglyMeasurable).mp (htc_m.sub hindSum_m))
      ((memLp_two_iff_integrable_sq_norm (hindSum_m.sub hsumP_m).aestronglyMeasurable).mp (hindSum_m.sub hsumP_m))
      (htc_m.sub hindSum_m).aestronglyMeasurable (hindSum_m.sub hsumP_m).aestronglyMeasurable
      hR_nn (by positivity) (by change ∫ η, ‖torusChar v η - indSum η‖ ^ 2 ∂σ ≤ R ^ 2; rw [hcompl_eq, hR_sq]) hIP
  have hX_tot : ∫ x, ‖(gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x‖ ^ 2 ∂μ ≤
      (R + 2 * ((S.card : ℝ) * δ)) ^ 2 := by
    have hsplit : ∀ x, (gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x =
        ((gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Yθ θ x) +
          ∑ θ ∈ S, torusChar v θ * (Yθ θ x - Z θ x) := fun x => by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    simp_rw [hsplit]
    have hsumY_m : MemLp (fun x => ∑ θ ∈ S, torusChar v θ * Yθ θ x) 2 μ :=
      memLp_finset_sum' S _ fun θ _ => (hYθ_m θ).const_mul _
    have hdiff_m : MemLp (fun x => ∑ θ ∈ S, torusChar v θ * (Yθ θ x - Z θ x)) 2 μ :=
      memLp_finset_sum' S _ fun θ _ => ((hYθ_m θ).sub (hZ_memLp θ)).const_mul _
    have h2 := l2_integral_add_le (a := R + (S.card : ℝ) * δ) (b := (S.card : ℝ) * δ)
      ((memLp_two_iff_integrable_sq_norm (hcoord_m.sub hsumY_m).aestronglyMeasurable).mp (hcoord_m.sub hsumY_m))
      ((memLp_two_iff_integrable_sq_norm hdiff_m.aestronglyMeasurable).mp hdiff_m)
      (hcoord_m.sub hsumY_m).aestronglyMeasurable hdiff_m.aestronglyMeasurable
      (by positivity) (by positivity)
      (by change ∫ x, ‖(gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Yθ θ x‖ ^ 2 ∂μ ≤ _; rw [hiso]; exact hT_tot)
      hYZ
    simpa [show R + (S.card : ℝ) * δ + (S.card : ℝ) * δ = R + 2 * ((S.card : ℝ) * δ) by ring] using h2
  -- Show `(R + 2 * S.card * δ)^2 ≤ R^2 + ε`.
  have hS_frac : (S.card : ℝ) / ((S.card : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hSδ_le1 : (S.card : ℝ) * δ ≤ ε / (8 * (R + 1)) := by
    have h1 : δ ≤ ε / (8 * (R + 1) * ((S.card : ℝ) + 1)) := min_le_left _ _
    have hne1 : (S.card : ℝ) + 1 ≠ 0 := by positivity
    have hne2 : R + 1 ≠ 0 := by positivity
    calc
      (S.card : ℝ) * δ ≤ (S.card : ℝ) * (ε / (8 * (R + 1) * ((S.card : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = ((S.card : ℝ) / ((S.card : ℝ) + 1)) * (ε / (8 * (R + 1))) := by field_simp
      _ ≤ 1 * (ε / (8 * (R + 1))) := mul_le_mul_of_nonneg_right hS_frac (by positivity)
      _ = ε / (8 * (R + 1)) := one_mul _
  have hSδ_le2 : (S.card : ℝ) * δ ≤ Real.sqrt ε / 4 := by
    have h1 : δ ≤ Real.sqrt ε / (4 * ((S.card : ℝ) + 1)) := min_le_right _ _
    have hne1 : (S.card : ℝ) + 1 ≠ 0 := by positivity
    calc
      (S.card : ℝ) * δ ≤ (S.card : ℝ) * (Real.sqrt ε / (4 * ((S.card : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = ((S.card : ℝ) / ((S.card : ℝ) + 1)) * (Real.sqrt ε / 4) := by field_simp
      _ ≤ 1 * (Real.sqrt ε / 4) := mul_le_mul_of_nonneg_right hS_frac (by positivity)
      _ = Real.sqrt ε / 4 := one_mul _
  have hterm1 : 4 * R * ((S.card : ℝ) * δ) ≤ ε / 2 := by
    calc
      4 * R * ((S.card : ℝ) * δ) ≤ 4 * R * (ε / (8 * (R + 1))) :=
        mul_le_mul_of_nonneg_left hSδ_le1 (by positivity)
      _ = (R / (R + 1)) * (ε / 2) := by field_simp; ring
      _ ≤ 1 * (ε / 2) := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = ε / 2 := one_mul _
  have hterm2 : 4 * ((S.card : ℝ) * δ) ^ 2 ≤ ε / 4 := by
    calc
      4 * ((S.card : ℝ) * δ) ^ 2 ≤ 4 * (Real.sqrt ε / 4) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSδ_le2 2) (by norm_num)
      _ = Real.sqrt ε ^ 2 / 4 := by ring
      _ = ε / 4 := by rw [Real.sq_sqrt hε.le]
  calc
    ∫ x, ‖(gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x‖ ^ 2 ∂μ
        ≤ (R + 2 * ((S.card : ℝ) * δ)) ^ 2 := hX_tot
    _ = R ^ 2 + 4 * R * ((S.card : ℝ) * δ) + 4 * ((S.card : ℝ) * δ) ^ 2 := by ring
    _ ≤ σ.real ((S : Set (Torus r))ᶜ) + ε := by rw [hR_sq]; linarith

/-! #### 3.4 Polar decomposition + truncated Taylor series of `exp(i Re(c Z_θ))` -/

private lemma exists_purePointSum_approx_exp_eigen {r : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {σ : Measure (Torus r)}
    (gauss : StationaryGaussianAction r X μ σ)
    (θ : Torus r) (Z : X → ℂ) (hZ_meas : Measurable Z)
    (hZ_eig : ∀ w : Fin r → ℤ,
      (fun x => Z (gauss.action.act (Multiplicative.ofAdd w) x)) =ᵐ[μ]
        fun x => torusChar w θ * Z x)
    (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : PurePointSum gauss.action,
      (∀ x, ‖P.eval x‖ ≤ 2) ∧
      (∫ x, ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x‖ ^ 2 ∂μ) < ε ^ 2 := by
  classical
  -- Lift `θ : Torus r` to `θ_lift : Fin r → ℝ`.
  have hex_lift : ∀ j : Fin r, ∃ t : ℝ, (t : AddCircle (1 : ℝ)) = θ j :=
    fun j => QuotientAddGroup.mk_surjective (θ j)
  choose θ_lift hθ_lift using hex_lift
  have htorus_eq : ∀ w : Fin r → ℤ,
      torusChar w θ = ePhase (∑ j : Fin r, (w j : ℝ) * θ_lift j) := by
    intro w
    have hθ_eq : θ = fun j => (θ_lift j : AddCircle (1 : ℝ)) := funext fun j => (hθ_lift j).symm
    conv_lhs => rw [hθ_eq]
    exact torusChar_eq_ePhase w θ_lift
  -- Polar decomposition `R x = ‖Z x‖` (invariant) and `U x = Z x / ‖Z x‖` (1-bounded eigenfunction).
  let R : X → ℝ := fun x => ‖Z x‖
  let U : X → ℂ := fun x => if Z x = 0 then 0 else Z x / (‖Z x‖ : ℂ)
  have hR_meas : Measurable R := hZ_meas.norm
  have hU_meas : Measurable U :=
    Measurable.ite (hZ_meas (measurableSet_singleton 0)) measurable_const
      (hZ_meas.div (Complex.continuous_ofReal.measurable.comp hR_meas))
  have hU_bdd : ∀ x, ‖U x‖ ≤ 1 := fun x => by
    dsimp only [U]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hR_inv : ∀ w : Fin r → ℤ,
      (fun x => R (gauss.action.act (Multiplicative.ofAdd w) x)) =ᵐ[μ] R := by
    intro w
    filter_upwards [hZ_eig w] with x hx
    dsimp only [R]
    rw [hx, norm_mul, norm_torusChar, one_mul]
  have hU_eig : ∀ w : Fin r → ℤ,
      (fun x => U (gauss.action.act (Multiplicative.ofAdd w) x)) =ᵐ[μ]
        fun x => ePhase (∑ j : Fin r, (w j : ℝ) * θ_lift j) * U x := by
    intro w
    filter_upwards [hZ_eig w] with x hx
    dsimp only [U]
    rw [hx, ← htorus_eq w]
    have hne : torusChar w θ ≠ 0 := by
      intro h0
      have := norm_torusChar w θ
      rw [h0, norm_zero] at this
      norm_num at this
    by_cases hZx : Z x = 0
    · simp [hZx]
    · have hmul_ne : torusChar w θ * Z x ≠ 0 := mul_ne_zero hne hZx
      simp only [hmul_ne, hZx, ↓reduceIte, norm_mul, norm_torusChar, one_mul]
      ring
  have hRU : ∀ x, (R x : ℂ) * U x = Z x := fun x => by
    dsimp only [R, U]
    split_ifs with h0
    · simp [h0]
    · have hne : ((‖Z x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      exact mul_div_cancel₀ _ hne
  -- Choose cutoff `M : ℕ` so `μ.real {x | ¬ R x ≤ M} < (ε / 2)^2`.
  let E (M : ℕ) : Set X := {x | R x ≤ (M : ℝ)}
  have hE_meas : ∀ M, MeasurableSet (E M) := fun M =>
    measurableSet_le hR_meas measurable_const
  obtain ⟨M, hM⟩ : ∃ M : ℕ, μ.real (E M)ᶜ < (ε / 2) ^ 2 := by
    have hmono : Antitone (fun M : ℕ => (E M)ᶜ) := by
      intro a b hab x hx
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
      exact lt_of_le_of_lt (by exact_mod_cast hab) hx
    have hinter : (⋂ M : ℕ, (E M)ᶜ) = ∅ := by
      ext x
      simp only [E, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
        Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨Nat.ceil (R x), Nat.le_ceil (R x)⟩
    have htend : Tendsto (fun M : ℕ => μ (E M)ᶜ) atTop (nhds (μ (⋂ M : ℕ, (E M)ᶜ))) :=
      tendsto_measure_iInter_atTop (fun M => (hE_meas M).compl.nullMeasurableSet)
        hmono ⟨0, measure_ne_top μ _⟩
    rw [hinter, measure_empty] at htend
    have hreal : Tendsto (fun M : ℕ => μ.real (E M)ᶜ) atTop (nhds 0) := by
      have := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
      simpa [Function.comp_def, measureReal_def] using this
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hreal) ((ε / 2) ^ 2) (by positivity)
    refine ⟨M, ?_⟩
    have := hM M le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
  -- Choose Taylor degree `D` so that `∑' m ≥ D, (‖c‖ * M)^m / m! < min (ε / 2) 1`.
  let B : ℝ := ‖c‖ * (M : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖Complex.exp w - ∑ m ∈ Finset.range D, ((m.factorial : ℂ)⁻¹) * w ^ m‖ ≤ δ := by
    have hsum := Real.summable_pow_div_factorial B
    have htend : Tendsto (fun D : ℕ => ∑ m ∈ Finset.range D, B ^ m / (m.factorial : ℝ))
        atTop (nhds (∑' m : ℕ, B ^ m / (m.factorial : ℝ))) := hsum.hasSum.tendsto_sum_nat
    obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp htend) δ hδ_pos
    refine ⟨D, fun w hw => ?_⟩
    have hsum_w : Summable (fun m : ℕ => ((m.factorial : ℂ)⁻¹) * w ^ m) := by
      refine Summable.of_norm_bounded hsum fun m => ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw m) (Nat.cast_nonneg _)
    have hexp_w : Complex.exp w = ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) * w ^ m := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
      simp [smul_eq_mul]
    rw [hexp_w, ← hsum_w.sum_add_tsum_nat_add D, add_sub_cancel_left]
    calc
      ‖∑' m : ℕ, ((Nat.factorial (m + D) : ℂ)⁻¹) * w ^ (m + D)‖
          ≤ ∑' m : ℕ, ‖((Nat.factorial (m + D) : ℂ)⁻¹) * w ^ (m + D)‖ :=
            norm_tsum_le_tsum_norm (hsum_w.norm.comp_injective (add_left_injective D))
      _ ≤ ∑' m : ℕ, B ^ (m + D) / ((m + D).factorial : ℝ) := by
            refine Summable.tsum_le_tsum (fun m => ?_)
              (hsum_w.norm.comp_injective (add_left_injective D))
              (hsum.comp_injective (add_left_injective D))
            rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw _) (Nat.cast_nonneg _)
      _ = (∑' m : ℕ, B ^ m / (m.factorial : ℝ)) - ∑ m ∈ Finset.range D, B ^ m / (m.factorial : ℝ) := by
            linarith [hsum.sum_add_tsum_nat_add D]
      _ ≤ δ := by
            have := hD D le_rfl
            rw [Real.dist_eq, abs_sub_comm] at this
            exact (le_abs_self _).trans this.le
  -- Build the `PurePointSum` for `1_{E M} * ∑_{m < D} (1/m!) * (i * Re(c Z))^m`.
  have hEM_inv : ∀ w : Fin r → ℤ,
      (fun x => (E M).indicator (fun _ => (1 : ℂ)) (gauss.action.act (Multiplicative.ofAdd w) x)) =ᵐ[μ]
        (E M).indicator (fun _ => (1 : ℂ)) := by
    intro w
    filter_upwards [hR_inv w] with x hx
    change (E M).indicator (fun _ => (1 : ℂ)) (gauss.action.act (Multiplicative.ofAdd w) x) = _
    by_cases hmem : R x ≤ (M : ℝ)
    · have hmem' : R (gauss.action.act (Multiplicative.ofAdd w) x) ≤ (M : ℝ) := hx ▸ hmem
      simp [E, hmem, hmem']
    · have hmem' : ¬ R (gauss.action.act (Multiplicative.ofAdd w) x) ≤ (M : ℝ) := hx ▸ hmem
      simp [E, hmem, hmem']
  let P_ind : PurePointSum gauss.action :=
    PurePointSum.singleton ((E M).indicator (fun _ => (1 : ℂ))) (fun _ => 1) 0 1 zero_le_one
      (measurable_const.indicator (hE_meas M))
      (fun x => by by_cases hx : x ∈ E M <;> simp [hx]) hEM_inv
      measurable_const (fun _ => by simp)
      (fun _ => Filter.Eventually.of_forall fun _ => by simp [ePhase_zero])
  let ψ₁ : X → ℂ := fun x => (E M).indicator (fun y => (Complex.I / 2) * c * (R y : ℂ)) x
  let ψ₂ : X → ℂ := fun x => (E M).indicator (fun y => (Complex.I / 2) * starRingEnd ℂ c * (R y : ℂ)) x
  have hψ₁_m : Measurable ψ₁ :=
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hR_meas)).indicator (hE_meas M)
  have hψ₂_m : Measurable ψ₂ :=
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hR_meas)).indicator (hE_meas M)
  have hψ₁_b : ∀ x, ‖ψ₁ x‖ ≤ B := fun x => by
    dsimp only [ψ₁]
    by_cases hx : x ∈ E M
    · rw [Set.indicator_of_mem hx, norm_mul, norm_mul, norm_div, Complex.norm_I]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      have hle : R x ≤ (M : ℝ) := hx
      dsimp only [B]
      nlinarith [norm_nonneg c, norm_nonneg (Z x)]
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hB_nn
  have hψ₂_b : ∀ x, ‖ψ₂ x‖ ≤ B := fun x => by
    dsimp only [ψ₂]
    by_cases hx : x ∈ E M
    · rw [Set.indicator_of_mem hx, norm_mul, norm_mul, norm_div, Complex.norm_I]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      have hle : R x ≤ (M : ℝ) := hx
      dsimp only [B]
      nlinarith [norm_nonneg c, norm_nonneg (Z x)]
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hB_nn
  have hψ₁_inv : ∀ w : Fin r → ℤ,
      (fun x => ψ₁ (gauss.action.act (Multiplicative.ofAdd w) x)) =ᵐ[μ] ψ₁ := by
    intro w
    filter_upwards [hR_inv w] with x hx
    dsimp only [ψ₁]
    by_cases hmem : R x ≤ (M : ℝ)
    · simp [E, hmem, hx]
    · have hmem' : ¬ R (gauss.action.act (Multiplicative.ofAdd w) x) ≤ (M : ℝ) := hx ▸ hmem
      simp [E, hmem, hmem']
  have hψ₂_inv : ∀ w : Fin r → ℤ,
      (fun x => ψ₂ (gauss.action.act (Multiplicative.ofAdd w) x)) =ᵐ[μ] ψ₂ := by
    intro w
    filter_upwards [hR_inv w] with x hx
    dsimp only [ψ₂]
    by_cases hmem : R x ≤ (M : ℝ)
    · simp [E, hmem, hx]
    · have hmem' : ¬ R (gauss.action.act (Multiplicative.ofAdd w) x) ≤ (M : ℝ) := hx ▸ hmem
      simp [E, hmem, hmem']
  have hUconj_eig : ∀ w : Fin r → ℤ,
      (fun x => starRingEnd ℂ (U (gauss.action.act (Multiplicative.ofAdd w) x))) =ᵐ[μ]
        fun x => ePhase (∑ j : Fin r, (w j : ℝ) * (-θ_lift j)) * starRingEnd ℂ (U x) := by
    intro w
    filter_upwards [hU_eig w] with x hx
    rw [hx, map_mul, ← ePhase_neg]
    congr 2
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  let Q₁ : PurePointSum gauss.action :=
    PurePointSum.singleton ψ₁ U θ_lift B hB_nn hψ₁_m hψ₁_b hψ₁_inv hU_meas hU_bdd hU_eig
  let Q₂ : PurePointSum gauss.action :=
    PurePointSum.singleton ψ₂ (fun x => starRingEnd ℂ (U x)) (fun j => -θ_lift j) B hB_nn
      hψ₂_m hψ₂_b hψ₂_inv (Complex.continuous_conj.measurable.comp hU_meas)
      (fun x => by rw [Complex.norm_conj]; exact hU_bdd x) hUconj_eig
  let Q : PurePointSum gauss.action := Q₁.add Q₂
  have hQ_eval : ∀ x ∈ E M, Q.eval x = Complex.I * ((c * Z x).re : ℂ) := by
    intro x hx
    rw [PurePointSum.eval_add, PurePointSum.eval_singleton, PurePointSum.eval_singleton]
    dsimp only [ψ₁, ψ₂]
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    have hconj : starRingEnd ℂ (c * Z x) = starRingEnd ℂ c * ((R x : ℂ) * starRingEnd ℂ (U x)) := by
      rw [← hRU x, map_mul, map_mul, Complex.conj_ofReal]
    have hre : ((c * Z x).re : ℂ) = (c * Z x + starRingEnd ℂ (c * Z x)) / 2 := by
      rw [Complex.add_conj]; push_cast; ring
    rw [hre, hconj, ← hRU x]; ring
  obtain ⟨Psum, hPsum⟩ := PurePointSum.exists_finsetSum (Finset.range D)
    (fun m => (Q.pow m).smul ((m.factorial : ℂ)⁻¹))
  let P : PurePointSum gauss.action := P_ind.mul Psum
  have hP_ind_eval : ∀ x, P_ind.eval x = (E M).indicator (fun _ => (1 : ℂ)) x := fun x => by
    change (∑ _ : Fin 1, (E M).indicator (fun _ => (1 : ℂ)) x * 1) = (E M).indicator (fun _ => (1 : ℂ)) x
    simp
  have hP_on : ∀ x ∈ E M,
      P.eval x = ∑ m ∈ Finset.range D, ((m.factorial : ℂ)⁻¹) * (Complex.I * ((c * Z x).re : ℂ)) ^ m := by
    intro x hx
    dsimp only [P]
    rw [PurePointSum.eval_mul, hP_ind_eval x, Set.indicator_of_mem hx, one_mul, hPsum x]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PurePointSum.eval_smul, PurePointSum.eval_pow, hQ_eval x hx]
  have hP_off : ∀ x ∉ E M, P.eval x = 0 := by
    intro x hx
    dsimp only [P]
    rw [PurePointSum.eval_mul, hP_ind_eval x, Set.indicator_of_notMem hx, zero_mul]
  have hP_close_on : ∀ x ∈ E M,
      ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x‖ ≤ δ := by
    intro x hx
    rw [hP_on x hx]
    refine hD (Complex.I * ((c * Z x).re : ℂ)) ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |(c * Z x).re| ≤ ‖c * Z x‖ := Complex.abs_re_le_norm _
      _ = ‖c‖ * R x := norm_mul c (Z x)
      _ ≤ ‖c‖ * (M : ℝ) := mul_le_mul_of_nonneg_left hx (norm_nonneg c)
  refine ⟨P, ?_, ?_⟩
  · -- Uniform bound `‖P.eval x‖ ≤ 2`.
    intro x
    by_cases hx : x ∈ E M
    · have h1 := hP_close_on x hx
      have h2 : ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have hδ1 : δ ≤ 1 := min_le_right _ _
      have hsplit : P.eval x = Complex.exp (Complex.I * ((c * Z x).re : ℂ)) -
          (Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x) := by ring
      rw [hsplit]
      calc ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ)) -
              (Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x)‖
          ≤ ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ))‖ +
              ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    · rw [hP_off x hx, norm_zero]; norm_num
  · -- `L^2` error `< ε ^ 2`.
    have hint_diff : Integrable (fun x => ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x‖ ^ 2) μ := by
      refine Integrable.of_bound
        (((Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (Complex.measurable_re.comp (measurable_const.mul hZ_meas))))).sub P.eval_meas).norm.pow_const 2).aestronglyMeasurable
        9 (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖P.eval x‖ ≤ 2 := by
        by_cases hx : x ∈ E M
        · have hle := hP_close_on x hx
          have hδ1 : δ ≤ 1 := min_le_right _ _
          have hsplit : P.eval x = Complex.exp (Complex.I * ((c * Z x).re : ℂ)) -
              (Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x) := by ring
          rw [hsplit]
          exact (norm_sub_le _ _).trans (by linarith)
        · rw [hP_off x hx, norm_zero]; norm_num
      have hsub : ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x‖ ≤ 3 :=
        (norm_sub_le _ _).trans (by linarith)
      nlinarith [norm_nonneg (Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x)]
    rw [← integral_add_compl (hE_meas M) hint_diff]
    have hon : ∫ x in E M, ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x‖ ^ 2 ∂μ ≤
        (ε / 2) ^ 2 := by
      calc
        ∫ x in E M, ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x‖ ^ 2 ∂μ
            ≤ ∫ _x in E M, (ε / 2) ^ 2 ∂μ :=
              setIntegral_mono_on hint_diff.integrableOn (integrable_const _).integrableOn
                (hE_meas M) fun x hx =>
                  pow_le_pow_left₀ (norm_nonneg _) ((hP_close_on x hx).trans (min_le_left _ _)) 2
        _ = μ.real (E M) * (ε / 2) ^ 2 := by simp [Measure.real]
        _ ≤ 1 * (ε / 2) ^ 2 := by
              gcongr
              rw [← probReal_univ (μ := μ)]
              exact measureReal_mono (Set.subset_univ _)
        _ = (ε / 2) ^ 2 := one_mul _
    have hoff : ∫ x in (E M)ᶜ, ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x‖ ^ 2 ∂μ <
        (ε / 2) ^ 2 := by
      calc
        ∫ x in (E M)ᶜ, ‖Complex.exp (Complex.I * ((c * Z x).re : ℂ)) - P.eval x‖ ^ 2 ∂μ
            = ∫ _x in (E M)ᶜ, (1 : ℝ) ∂μ := by
              refine setIntegral_congr_fun (hE_meas M).compl fun x hx => ?_
              rw [hP_off x hx, sub_zero, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow]
        _ = μ.real (E M)ᶜ := by simp [Measure.real]
        _ < (ε / 2) ^ 2 := hM
    nlinarith

/-! #### 3.5 Pure-point approximation of `exp(i * ∑_{v ∈ F} t_v * gauss.coord v x)` -/

private lemma exists_purePointSum_approx_gaussExp {r : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {σ : Measure (Torus r)} [IsFiniteMeasure σ]
    (hσ_at : ∃ A : Set (Torus r), A.Countable ∧ σ Aᶜ = 0)
    (gauss : StationaryGaussianAction r X μ σ)
    (F : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : PurePointSum gauss.action,
      ∫ x, ‖Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ)) - P.eval x‖ ^ 2 ∂μ < ε ^ 2 := by
  classical
  -- Step 1: Construct `Z θ` for every `θ : Torus r`.
  have hexZ := fun θ => exists_atomic_eigenfunction gauss θ
  choose Z Fn an hZ_meas hZ_memLp hFn hZ_tend hZ_eig using hexZ
  -- Step 2: Exhaust the countable support `A` by a finite `S : Finset (Torus r)` so that
  -- `σ.real Sᶜ` is small enough for `W - W_S` to have `L^2`-norm `< ε / 2`.
  rcases hσ_at with ⟨A, hA_count, hA_compl⟩
  let TF : ℝ := ∑ v ∈ F, |t v|
  have hTF_nn : 0 ≤ TF := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨S, hS_small⟩ : ∃ S : Finset (Torus r),
      TF ^ 2 * σ.real ((S : Set (Torus r))ᶜ) < (ε / 2) ^ 2 := by
    by_cases hA_empty : A = ∅
    · refine ⟨∅, ?_⟩
      have h0 : σ Set.univ = 0 := by simpa [hA_empty] using hA_compl
      simp [Measure.real, h0]; positivity
    · have hA_nonempty : A.Nonempty := Set.ne_empty_iff_nonempty.mp hA_empty
      obtain ⟨enum, henum⟩ := hA_count.exists_eq_range hA_nonempty
      let SN (N : ℕ) : Finset (Torus r) := (Finset.range N).image enum
      have hmono : Antitone (fun N : ℕ => ((SN N : Set (Torus r))ᶜ)) := by
        intro a b hab
        apply Set.compl_subset_compl.mpr
        intro θ hθ
        simp only [SN, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hθ ⊢
        rcases hθ with ⟨m, hm, rfl⟩
        exact ⟨m, lt_of_lt_of_le hm hab, rfl⟩
      have hinter : (⋂ N : ℕ, ((SN N : Set (Torus r))ᶜ)) = Aᶜ := by
        ext θ
        simp only [SN, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image,
          Finset.mem_range, not_exists, not_and, henum, Set.mem_range]
        constructor
        · intro h n hn; exact h (n + 1) n (Nat.lt_succ_self n) hn
        · intro h N n _ hn; exact h n hn
      have htend : Tendsto (fun N : ℕ => σ ((SN N : Set (Torus r))ᶜ)) atTop (nhds (σ Aᶜ)) := by
        rw [← hinter]
        exact tendsto_measure_iInter_atTop (fun N => (SN N).measurableSet.compl.nullMeasurableSet)
          hmono ⟨0, measure_ne_top σ _⟩
      rw [hA_compl] at htend
      have hreal : Tendsto (fun N : ℕ => TF ^ 2 * σ.real ((SN N : Set (Torus r))ᶜ)) atTop (nhds 0) := by
        have h1 := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend).const_mul (TF ^ 2)
        simpa [Function.comp_def, measureReal_def] using h1
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hreal) ((ε / 2) ^ 2) (by positivity)
      refine ⟨SN N, ?_⟩
      have := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg)] at this
  -- Step 3: Define `c_θ = ∑ v ∈ F, t v * torusChar v θ` and `W_S x = ∑ θ ∈ S, (c_θ * Z θ x).re`.
  let cθ (θ : Torus r) : ℂ := ∑ v ∈ F, (t v : ℂ) * torusChar v θ
  let WS (x : X) : ℝ := ∑ θ ∈ S, (cθ θ * Z θ x).re
  have hWS_meas : Measurable WS :=
    Finset.measurable_sum S fun θ _ => Complex.measurable_re.comp (measurable_const.mul (hZ_meas θ))
  have hW_WS : ∫ x, ‖Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ)) -
      Complex.exp (Complex.I * (WS x : ℂ))‖ ^ 2 ∂μ ≤ (ε / 2) ^ 2 := by
    have hpt : ∀ x, ‖Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ)) -
        Complex.exp (Complex.I * (WS x : ℂ))‖ ^ 2 ≤
        ‖∑ v ∈ F, (t v : ℂ) * ((gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x)‖ ^ 2 := by
      intro x
      have h1 := norm_exp_I_sub_exp_I_le (gaussLinComb gauss F t x) (WS x)
      have hre : gaussLinComb gauss F t x - WS x =
          (∑ v ∈ F, (t v : ℂ) * ((gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x)).re := by
        dsimp only [gaussLinComb, WS, cθ]
        rw [Complex.re_sum]
        simp_rw [mul_sub, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
        rw [Finset.sum_sub_distrib]
        congr 1
        simp_rw [Complex.re_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun v _ => by
          rw [← Complex.re_ofReal_mul]; congr 1; ring
      have h2 : |gaussLinComb gauss F t x - WS x| ≤
          ‖∑ v ∈ F, (t v : ℂ) * ((gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x)‖ := by
        rw [hre]; exact Complex.abs_re_le_norm _
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    have hterm_m : ∀ v ∈ F,
        MemLp (fun x => (t v : ℂ) * ((gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x)) 2 μ :=
      fun v _ => ((Complex.ofRealCLM.comp_memLp' (gauss.gaussian.hasGaussianLaw_eval v).memLp_two).sub
        (memLp_finset_sum' S _ fun θ _ => (hZ_memLp θ).const_mul _)).const_mul _
    have hsum_m : MemLp (fun x => ∑ v ∈ F, (t v : ℂ) * ((gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x)) 2 μ :=
      memLp_finset_sum' F _ hterm_m
    have hsum_int : Integrable (fun x => ‖∑ v ∈ F, (t v : ℂ) * ((gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x)‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hsum_m.aestronglyMeasurable).mp hsum_m
    calc
      ∫ x, ‖Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ)) -
            Complex.exp (Complex.I * (WS x : ℂ))‖ ^ 2 ∂μ
          ≤ ∫ x, ‖∑ v ∈ F, (t v : ℂ) * ((gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x)‖ ^ 2 ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hsum_int (ae_of_all _ hpt)
      _ ≤ (∑ v ∈ F, |t v| * Real.sqrt (σ.real ((S : Set (Torus r))ᶜ))) ^ 2 := by
            refine l2_integral_finset_sum_le F _ (fun v => |t v| * Real.sqrt (σ.real ((S : Set (Torus r))ᶜ)))
              (fun v hv => (hterm_m v hv).aestronglyMeasurable)
              (fun v hv => (memLp_two_iff_integrable_sq_norm (hterm_m v hv).aestronglyMeasurable).mp (hterm_m v hv))
              (fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
              (fun v _ => ?_)
            have hEq : (fun x => ‖(t v : ℂ) * ((gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x)‖ ^ 2) =
                fun x => |t v| ^ 2 * ‖(gauss.coord v x : ℂ) - ∑ θ ∈ S, torusChar v θ * Z θ x‖ ^ 2 := by
              ext x; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
            rw [hEq, integral_const_mul, mul_pow, Real.sq_sqrt measureReal_nonneg]
            exact mul_le_mul_of_nonneg_left
              (coord_sub_atomic_sum_l2_le gauss Z Fn an hZ_memLp hFn hZ_tend v S) (sq_nonneg _)
      _ = TF ^ 2 * σ.real ((S : Set (Torus r))ᶜ) := by
            rw [← Finset.sum_mul, mul_pow, Real.sq_sqrt measureReal_nonneg]
      _ ≤ (ε / 2) ^ 2 := hS_small.le
  -- Step 4: Approximate each factor `exp(i * (c_θ * Z θ x).re)` by a 2-bounded `PurePointSum` `Pθ`.
  let η : ℝ := ε / (2 * (2 : ℝ) ^ S.card * ((S.card : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  have hexP : ∀ θ : Torus r, ∃ P : PurePointSum gauss.action,
      (∀ x, ‖P.eval x‖ ≤ 2) ∧
      (∫ x, ‖Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)) - P.eval x‖ ^ 2 ∂μ) < η ^ 2 :=
    fun θ => exists_purePointSum_approx_exp_eigen gauss θ (Z θ) (hZ_meas θ) (hZ_eig θ) (cθ θ) hη_pos
  choose Pθ hPθ_bdd hPθ_err using hexP
  obtain ⟨P, hP_eval⟩ := PurePointSum.exists_finsetProd S Pθ
  refine ⟨P, ?_⟩
  have hexp_prod : ∀ x, Complex.exp (Complex.I * (WS x : ℂ)) =
      ∏ θ ∈ S, Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)) := fun x => by
    dsimp only [WS]
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  have hWS_P : ∫ x, ‖Complex.exp (Complex.I * (WS x : ℂ)) - P.eval x‖ ^ 2 ∂μ < (ε / 2) ^ 2 := by
    have hpt : ∀ x, ‖Complex.exp (Complex.I * (WS x : ℂ)) - P.eval x‖ ^ 2 ≤
        ((2 : ℝ) ^ S.card) ^ 2 *
          ‖∑ θ ∈ S, ((‖Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)) - (Pθ θ).eval x‖ : ℝ) : ℂ)‖ ^ 2 := by
      intro x
      rw [hexp_prod x, hP_eval x]
      have h1 := norm_finset_prod_sub_le_two_pow S
        (fun θ => Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)))
        (fun θ => (Pθ θ).eval x)
        (fun θ _ => by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
        (fun θ _ => hPθ_bdd θ x)
      have hnorm_sum : ‖∑ θ ∈ S, ((‖Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)) -
          (Pθ θ).eval x‖ : ℝ) : ℂ)‖ =
          ∑ θ ∈ S, ‖Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)) - (Pθ θ).eval x‖ := by
        rw [← Complex.ofReal_sum, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      rw [hnorm_sum, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hterm_m : ∀ θ ∈ S,
        MemLp (fun x => ((‖Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)) - (Pθ θ).eval x‖ : ℝ) : ℂ)) 2 μ :=
      fun θ _ => MemLp.of_bound
        (Complex.continuous_ofReal.measurable.comp
          (((Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (Complex.measurable_re.comp (measurable_const.mul (hZ_meas θ)))))).sub
            (Pθ θ).eval_meas).norm)).aestronglyMeasurable
        3 (ae_of_all _ fun x => by
          rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
          have h1 : ‖Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ))‖ = 1 := by
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
          exact (norm_sub_le _ _).trans (by linarith [hPθ_bdd θ x]))
    have hsum_m := memLp_finset_sum' S _ hterm_m
    have hsum_int : Integrable (fun x => ((2 : ℝ) ^ S.card) ^ 2 *
        ‖∑ θ ∈ S, ((‖Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)) - (Pθ θ).eval x‖ : ℝ) : ℂ)‖ ^ 2) μ :=
      ((memLp_two_iff_integrable_sq_norm hsum_m.aestronglyMeasurable).mp hsum_m).const_mul _
    calc
      ∫ x, ‖Complex.exp (Complex.I * (WS x : ℂ)) - P.eval x‖ ^ 2 ∂μ
          ≤ ∫ x, ((2 : ℝ) ^ S.card) ^ 2 *
              ‖∑ θ ∈ S, ((‖Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)) - (Pθ θ).eval x‖ : ℝ) : ℂ)‖ ^ 2 ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hsum_int (ae_of_all _ hpt)
      _ = ((2 : ℝ) ^ S.card) ^ 2 *
            ∫ x, ‖∑ θ ∈ S, ((‖Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)) - (Pθ θ).eval x‖ : ℝ) : ℂ)‖ ^ 2 ∂μ :=
            integral_const_mul _ _
      _ ≤ ((2 : ℝ) ^ S.card) ^ 2 * (∑ _θ ∈ S, η) ^ 2 := by
            gcongr
            refine l2_integral_finset_sum_le S _ (fun _ => η)
              (fun θ hθ => (hterm_m θ hθ).aestronglyMeasurable)
              (fun θ hθ => (memLp_two_iff_integrable_sq_norm (hterm_m θ hθ).aestronglyMeasurable).mp (hterm_m θ hθ))
              (fun _ _ => hη_pos.le)
              (fun θ _ => by
                have hEq : (fun x => ‖((‖Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)) - (Pθ θ).eval x‖ : ℝ) : ℂ)‖ ^ 2) =
                    fun x => ‖Complex.exp (Complex.I * ((cθ θ * Z θ x).re : ℂ)) - (Pθ θ).eval x‖ ^ 2 := by
                  ext x; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
                rw [hEq]; exact (hPθ_err θ).le)
      _ = ((2 : ℝ) ^ S.card * ((S.card : ℝ) * η)) ^ 2 := by simp [mul_pow]
      _ < (ε / 2) ^ 2 := by
            have hlt : (2 : ℝ) ^ S.card * ((S.card : ℝ) * η) < ε / 2 := by
              dsimp only [η]
              have hlt1 : (S.card : ℝ) / ((S.card : ℝ) + 1) < 1 := by
                rw [div_lt_one (by positivity)]; linarith
              calc
                (2 : ℝ) ^ S.card * ((S.card : ℝ) * (ε / (2 * (2 : ℝ) ^ S.card * ((S.card : ℝ) + 1))))
                    = ((S.card : ℝ) / ((S.card : ℝ) + 1)) * (ε / 2) := by
                      have h2ne : (2 : ℝ) ^ S.card ≠ 0 := by positivity
                      field_simp
                _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right hlt1 (by linarith)
                _ = ε / 2 := one_mul _
            exact pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  -- Combine `hW_WS` and `hWS_P` via `l2_integral_add_le`!
  have hf1_m : MemLp (fun x => Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ)) -
      Complex.exp (Complex.I * (WS x : ℂ))) 2 μ :=
    MemLp.of_bound
      ((Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum F fun p _ =>
          measurable_const.mul (gauss.coord_meas p))))).sub
        (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp hWS_meas)))).aestronglyMeasurable
      2 (ae_of_all _ fun x => (norm_sub_le _ _).trans (by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; norm_num))
  have hf2_m : MemLp (fun x => Complex.exp (Complex.I * (WS x : ℂ)) - P.eval x) 2 μ :=
    MemLp.of_bound
      ((Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp hWS_meas))).sub P.eval_meas).aestronglyMeasurable
      (1 + P.bound) (ae_of_all _ fun x => (norm_sub_le _ _).trans (add_le_add
        (by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]) (P.eval_bdd x)))
  have hsplit : ∀ x, Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ)) - P.eval x =
      (Complex.exp (Complex.I * (gaussLinComb gauss F t x : ℂ)) -
        Complex.exp (Complex.I * (WS x : ℂ))) + (Complex.exp (Complex.I * (WS x : ℂ)) - P.eval x) := fun x => by ring
  simp_rw [hsplit]
  -- Pick `b < ε / 2` with `hWS_P ≤ b^2` so `(ε / 2 + b)^2 < ε^2`!
  set b : ℝ := Real.sqrt (∫ x, ‖Complex.exp (Complex.I * (WS x : ℂ)) - P.eval x‖ ^ 2 ∂μ)
  have hb_lt : b < ε / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    exact hWS_P
  have htot := l2_integral_add_le
    ((memLp_two_iff_integrable_sq_norm hf1_m.aestronglyMeasurable).mp hf1_m)
    ((memLp_two_iff_integrable_sq_norm hf2_m.aestronglyMeasurable).mp hf2_m)
    hf1_m.aestronglyMeasurable hf2_m.aestronglyMeasurable
    (by linarith) (Real.sqrt_nonneg _) hW_WS (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).ge
  exact lt_of_le_of_lt htot (pow_lt_pow_left₀ (by linarith) (by linarith [Real.sqrt_nonneg (∫ x, ‖Complex.exp (Complex.I * (WS x : ℂ)) - P.eval x‖ ^ 2 ∂μ)]) (by norm_num))

/-! #### 3.6 `L^2`-density of coordinate trigonometric polynomials and `HasPurePointSpectrum` -/

/-- `L^2`-approximation of a compactly supported continuous function `φ : (ι → ℝ) → ℂ`
by a finite linear combination of exponentials `c * exp(i * ∑_j t_j u_j)`. -/
private lemma exists_trigPoly_l2_approx_of_hasCompactSupport {ι : Type*} [Fintype ι]
    (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ]
    {φ : (ι → ℝ) → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (ℂ × (ι → ℝ)),
      ∫ u, ‖φ u - (L.map fun p => p.1 * Complex.exp (Complex.I * ((∑ i : ι, p.2 i * u i : ℝ) : ℂ))).sum‖ ^ 2 ∂ρ <
        ε ^ 2 := by
  classical
  have hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u, ‖φ u‖ ≤ M := by
    obtain ⟨M, hM⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_cont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
    by_cases hu : u ∈ tsupport φ
    · exact (hM u hu).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hu, norm_zero]; exact le_max_right _ _
  rcases hφ_bdd with ⟨M, hM_nn, hφ_le⟩
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : ι → ℝ)
  let cube (N : ℕ) : Set (ι → ℝ) := Set.univ.pi fun _ : ι => Set.Ioc (-(2 * ((N : ℝ) + 1))) (2 * ((N : ℝ) + 1))
  obtain ⟨N_pick, hN_ge, htail⟩ : ∃ N : ℕ, R₀ < (N : ℝ) + 1 ∧
      ρ.real (cube N)ᶜ < (ε / (4 * (M + 1))) ^ 2 := by
    have hmono : Antitone (fun N : ℕ => (cube N)ᶜ) := by
      intro a b hab
      apply Set.compl_subset_compl.mpr
      intro u hu i _
      have hi := hu i (Set.mem_univ i)
      have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hinter : (⋂ N : ℕ, (cube N)ᶜ) = ∅ := by
      ext u
      simp only [cube, Set.mem_iInter, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      push Not
      obtain ⟨N, hN⟩ := exists_nat_gt ‖u‖
      refine ⟨N, fun i => ?_⟩
      have hi : |u i| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
      have h1 := abs_le.mp hi
      constructor <;> linarith
    have htend : Tendsto (fun N : ℕ => ρ (cube N)ᶜ) atTop (nhds (ρ (⋂ N : ℕ, (cube N)ᶜ))) :=
      tendsto_measure_iInter_atTop
        (fun N => (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).compl.nullMeasurableSet)
        hmono ⟨0, measure_ne_top ρ _⟩
    rw [hinter, measure_empty] at htend
    have hreal : Tendsto (fun N : ℕ => ρ.real (cube N)ᶜ) atTop (nhds 0) := by
      have := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
      simpa [Function.comp_def, measureReal_def] using this
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hreal) ((ε / (4 * (M + 1))) ^ 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt R₀
    have hN2_le : (N₂ : ℝ) ≤ ((max N₁ N₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right N₁ N₂
    refine ⟨max N₁ N₂, by linarith, ?_⟩
    have := hN₁ (max N₁ N₂) (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
  let R : ℝ := (N_pick : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let liftCoord : UnitAddCircle → ℝ := fun z => (4 * R) * (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) z).1
  let ψ_fun : UnitAddTorus ι → ℂ := fun θ => φ (fun i => liftCoord (θ i))
  have hq_quot : Topology.IsQuotientMap (fun x : ι → ℝ => (fun i => (x i : UnitAddCircle))) := by
    let q1 : ℝ → UnitAddCircle := QuotientAddGroup.mk
    have hopen : IsOpenMap (fun x : ι → ℝ => (fun i => q1 (x i))) := by
      intro U hU
      rw [isOpen_pi_iff] at hU ⊢
      intro y hy
      rcases hy with ⟨x, hxU, rfl⟩
      obtain ⟨I, V, hV_open, hV_sub⟩ := hU x hxU
      refine ⟨I, fun i => q1 '' V i, fun i hi => ⟨(QuotientAddGroup.isOpenMap_coe _ (hV_open i hi).1),
        Set.mem_image_of_mem q1 (hV_open i hi).2⟩, ?_⟩
      intro z hz
      have hex : ∀ i : ι, ∃ x' : ℝ, q1 x' = z i ∧ (i ∈ I → x' ∈ V i) := by
        intro i
        by_cases hi : i ∈ I
        · rcases hz i hi with ⟨x', hx', hq'⟩
          exact ⟨x', hq', fun _ => hx'⟩
        · rcases QuotientAddGroup.mk_surjective (z i) with ⟨x', hq'⟩
          exact ⟨x', hq', fun h => (hi h).elim⟩
      choose x' hx'q hx'V using hex
      exact ⟨x', hV_sub fun i hi => hx'V i hi, funext hx'q⟩
    exact hopen.isQuotientMap
      (continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i))
      (fun y => by
        choose x hx using fun i => QuotientAddGroup.mk_surjective (y i)
        exact ⟨x, funext hx⟩)
  have hψ_comp_cont : Continuous (fun x : ι → ℝ => ψ_fun (fun i => (x i : UnitAddCircle))) := by
    rw [continuous_iff_continuousAt]
    intro x
    let k : ι → ℤ := fun i => ⌊x i + 1 / 2⌋
    by_cases hgood : ∀ i : ι, x i - (k i : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
    · let U : Set (ι → ℝ) := Set.univ.pi fun i => Set.Ioo ((k i : ℝ) - 1 / 2) ((k i : ℝ) + 1 / 2)
      have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
      have hxU : x ∈ U := fun i _ => by
        have hi := hgood i; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      have hagree : ∀ x' ∈ U, ψ_fun (fun i => (x' i : UnitAddCircle)) =
          φ (fun i => (4 * R) * (x' i - (k i : ℝ))) := by
        intro x' hx'
        dsimp only [ψ_fun, liftCoord]
        congr 1; funext i
        have hi := hx' i (Set.mem_univ i)
        have hmem : x' i - (k i : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
          ⟨by linarith [hi.1], by linarith [hi.2]⟩
        have hcoe : ((x' i : ℝ) : UnitAddCircle) = ((x' i - (k i : ℝ) : ℝ) : UnitAddCircle) := by
          rw [QuotientAddGroup.eq]
          refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-(k i), ?_⟩
          simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; ring
        rw [hcoe, AddCircle.equivIoc_coe_eq hmem]
      have hcont_loc : ContinuousAt (fun x' : ι → ℝ => φ (fun i => (4 * R) * (x' i - (k i : ℝ)))) x :=
        (hφ_cont.comp (continuous_pi fun i =>
          continuous_const.mul ((continuous_apply i).sub continuous_const))).continuousAt
      exact hcont_loc.congr (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) fun x' hx' =>
        (hagree x' hx').symm)
    · push Not at hgood
      rcases hgood with ⟨i₀, hi₀⟩
      have hhalf : x i₀ - (k i₀ : ℝ) = -(1 / 2 : ℝ) := by
        have h1 : (k i₀ : ℝ) ≤ x i₀ + 1 / 2 := Int.floor_le _
        have h2 : x i₀ + 1 / 2 < (k i₀ : ℝ) + 1 := Int.lt_floor_add_one _
        by_contra hne
        exact hi₀ ⟨lt_of_le_of_ne (by linarith) (Ne.symm hne), by linarith⟩
      let U : Set (ι → ℝ) := {x' : ι → ℝ | |x' i₀ - x i₀| < 1 / 8}
      have hU_open : IsOpen U := isOpen_lt
        (continuous_abs.comp ((continuous_apply i₀).sub continuous_const)) continuous_const
      have hxU : x ∈ U := by simp [U]
      have hzero_on : ∀ x' ∈ U, ψ_fun (fun i => (x' i : UnitAddCircle)) = 0 := by
        intro x' hx'
        have hx'i : |x' i₀ - x i₀| < 1 / 8 := hx'
        have habs : |x' i₀ - ((k i₀ : ℝ) - 1 / 2)| < 1 / 8 := by
          have : x' i₀ - ((k i₀ : ℝ) - 1 / 2) = x' i₀ - x i₀ := by linarith
          rwa [this]
        have hbig : (3 / 8 : ℝ) < |((AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ))
            (x' i₀ : UnitAddCircle)).1 : ℝ)| := by
          have h1 := (abs_lt.mp habs).1
          have h2 := (abs_lt.mp habs).2
          by_cases hle : (k i₀ : ℝ) - 1 / 2 < x' i₀
          · have hmem : x' i₀ - (k i₀ : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
              ⟨by linarith, by linarith⟩
            have hcoe : ((x' i₀ : ℝ) : UnitAddCircle) = ((x' i₀ - (k i₀ : ℝ) : ℝ) : UnitAddCircle) := by
              rw [QuotientAddGroup.eq]
              refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-(k i₀), ?_⟩
              simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; ring
            rw [hcoe, AddCircle.equivIoc_coe_eq hmem, abs_of_neg (by linarith)]; linarith
          · push Not at hle
            have hmem : x' i₀ - ((k i₀ - 1 : ℤ) : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
              push_cast; exact ⟨by linarith, by linarith⟩
            have hcoe : ((x' i₀ : ℝ) : UnitAddCircle) =
                ((x' i₀ - ((k i₀ - 1 : ℤ) : ℝ) : ℝ) : UnitAddCircle) := by
              rw [QuotientAddGroup.eq]
              refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-(k i₀ - 1), ?_⟩
              simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_sub, Int.cast_one]; ring
            rw [hcoe, AddCircle.equivIoc_coe_eq hmem]
            push_cast
            rw [abs_of_pos (by linarith)]; linarith
        have hnot_supp : (fun i => liftCoord (x' i : UnitAddCircle)) ∉ tsupport φ := by
          intro hmem
          have hball := hR₀ hmem
          rw [Metric.mem_closedBall, dist_zero_right] at hball
          have hle_R0 : ‖liftCoord (x' i₀ : UnitAddCircle)‖ ≤ R₀ :=
            (norm_le_pi_norm (fun i => liftCoord (x' i : UnitAddCircle)) i₀).trans hball
          dsimp only [liftCoord] at hle_R0
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * R)] at hle_R0
          nlinarith
        dsimp only [ψ_fun]
        exact image_eq_zero_of_notMem_tsupport hnot_supp
      exact continuousAt_const.congr (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) fun x' hx' =>
        (hzero_on x' hx').symm)
  let ψ : C(UnitAddTorus ι, ℂ) := ⟨ψ_fun, hq_quot.continuous_iff.mpr hψ_comp_cont⟩
  have hdense := UnitAddTorus.span_mFourier_closure_eq_top (d := ι)
  have hmem_clos : ψ ∈ closure ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))) :
      Submodule ℂ C(UnitAddTorus ι, ℂ)) : Set C(UnitAddTorus ι, ℂ)) := by
    change ψ ∈ ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι)))).topologicalClosure :
      Set C(UnitAddTorus ι, ℂ))
    rw [hdense]; exact Set.mem_univ _
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  obtain ⟨P, hP_span, hP_dist⟩ := Metric.mem_closure_iff.mp hmem_clos δ hδ_pos
  change P ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))) at hP_span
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
    have hlist : ∀ (s : Finset (ι → ℤ)) (g : (ι → ℤ) → ℂ),
        (s.toList.map g).sum = ∑ n ∈ s, g n := fun s g => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hlist]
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
  have hcube_meas : MeasurableSet (cube N_pick) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hP_pull_cont : Continuous P_pull :=
    P.continuous.comp (continuous_pi fun i =>
      QuotientAddGroup.continuous_mk.comp ((continuous_apply i).div continuous_const fun _ => by positivity))
  have hP_bdd : ∀ u : ι → ℝ, ‖P_pull u‖ ≤ M + 1 := fun u => by
    let θ : UnitAddTorus ι := fun i => ((u i / (4 * R) : ℝ) : UnitAddCircle)
    have hdist_u : ‖P θ - ψ θ‖ < δ := by
      have h1 : ‖P - ψ‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hP_dist
      exact lt_of_le_of_lt ((P - ψ).norm_coe_le_norm θ) h1
    have hψ_u : ‖ψ θ‖ ≤ M := hφ_le _
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hsplit : P θ = (P θ - ψ θ) + ψ θ := by ring
    change ‖P θ‖ ≤ M + 1
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hint_diff : Integrable (fun u => ‖φ u - P_pull u‖ ^ 2) ρ :=
    Integrable.of_bound ((hφ_cont.sub hP_pull_cont).norm.pow 2).aestronglyMeasurable
      ((2 * (M + 1)) ^ 2) (ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖φ u - P_pull u‖ ≤ 2 * (M + 1) :=
          (norm_sub_le _ _).trans (by linarith [hφ_le u, hP_bdd u])
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
  rw [← integral_add_compl hcube_meas hint_diff]
  have hon_cube : ∫ u in cube N_pick, ‖φ u - P_pull u‖ ^ 2 ∂ρ ≤ (ε / 2) ^ 2 := by
    calc
      ∫ u in cube N_pick, ‖φ u - P_pull u‖ ^ 2 ∂ρ
          ≤ ∫ _u in cube N_pick, (ε / 2) ^ 2 ∂ρ := by
            refine setIntegral_mono_on hint_diff.integrableOn (integrable_const _).integrableOn
              hcube_meas fun u hu => ?_
            have hψ_eq : ψ (fun i => ((u i / (4 * R) : ℝ) : UnitAddCircle)) = φ u := by
              dsimp only [ψ, ContinuousMap.coe_mk, ψ_fun, liftCoord]
              congr 1; funext i
              have hi := hu i (Set.mem_univ i)
              have hmem : u i / (4 * R) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
                refine ⟨?_, ?_⟩
                · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * R)]; dsimp only [R]; linarith [hi.1]
                · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * R)]; dsimp only [R]; linarith [hi.2]
              rw [AddCircle.equivIoc_coe_eq hmem]; field_simp
            have h1 : ‖P - ψ‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hP_dist
            have h2 := ((P - ψ).norm_coe_le_norm
              (fun i => ((u i / (4 * R) : ℝ) : UnitAddCircle))).trans h1.le
            dsimp only [P_pull]
            rw [norm_sub_rev, ← hψ_eq]
            exact pow_le_pow_left₀ (norm_nonneg _) (h2.trans (min_le_left _ _)) 2
      _ = ρ.real (cube N_pick) * (ε / 2) ^ 2 := by simp [Measure.real]
      _ ≤ 1 * (ε / 2) ^ 2 := by
            gcongr; rw [← probReal_univ (μ := ρ)]; exact measureReal_mono (Set.subset_univ _)
      _ = (ε / 2) ^ 2 := one_mul _
  have hoff_cube : ∫ u in (cube N_pick)ᶜ, ‖φ u - P_pull u‖ ^ 2 ∂ρ < (ε / 2) ^ 2 := by
    calc
      ∫ u in (cube N_pick)ᶜ, ‖φ u - P_pull u‖ ^ 2 ∂ρ
          ≤ ∫ _u in (cube N_pick)ᶜ, (2 * (M + 1)) ^ 2 ∂ρ :=
            setIntegral_mono_on hint_diff.integrableOn (integrable_const _).integrableOn
              hcube_meas.compl fun u _ =>
                pow_le_pow_left₀ (norm_nonneg _)
                  ((norm_sub_le _ _).trans (by linarith [hφ_le u, hP_bdd u])) 2
      _ = ρ.real (cube N_pick)ᶜ * (2 * (M + 1)) ^ 2 := by simp [Measure.real]
      _ < (ε / (4 * (M + 1))) ^ 2 * (2 * (M + 1)) ^ 2 :=
            mul_lt_mul_of_pos_right htail (by positivity)
      _ = (ε / 2) ^ 2 := by
            have hne : M + 1 ≠ 0 := by positivity
            field_simp; ring
  nlinarith

/-- **Pure-point spectrum of ANY stationary Gaussian `ℤ^r`-action with purely atomic spectral
measure `σ_at`** (`∃ A, A.Countable ∧ σ_at Aᶜ = 0`). -/
theorem stationaryGaussian_hasPurePointSpectrum_of_atomic
    {r : ℕ} {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {σ_at : Measure (Torus r)} [IsFiniteMeasure σ_at]
    (hσ_at : ∃ A : Set (Torus r), A.Countable ∧ σ_at Aᶜ = 0)
    (gauss : StationaryGaussianAction r X μ σ_at) :
    HasPurePointSpectrum gauss.action := by
  classical
  -- Step 1: Every measurable indicator `1_E` is in the `L^2(μ)`-closure of `PurePointSum gauss.action`.
  have hind : ∀ (E : Set X), MeasurableSet E → ∀ ε : ℝ, 0 < ε →
      ∃ P : PurePointSum gauss.action,
        ∫ x, ‖E.indicator (fun _ => (1 : ℂ)) x - P.eval x‖ ^ 2 ∂μ < ε ^ 2 := by
    let C : Set (Set X) :=
      { S | ∃ (F : Finset (Fin r → ℤ)) (B : Set (F → ℝ)) (_ : MeasurableSet B),
        S = (fun x (p : F) => gauss.coord p.1 x) ⁻¹' B }
    have hC_pi : IsPiSystem C := by
      rintro S₁ ⟨F₁, B₁, hB₁, rfl⟩ S₂ ⟨F₂, B₂, hB₂, rfl⟩ _
      refine ⟨F₁ ∪ F₂,
        ((fun u : (F₁ ∪ F₂ : Finset _) → ℝ => fun p : F₁ => u ⟨p.1, Finset.mem_union_left F₂ p.2⟩) ⁻¹' B₁) ∩
        ((fun u : (F₁ ∪ F₂ : Finset _) → ℝ => fun p : F₂ => u ⟨p.1, Finset.mem_union_right F₁ p.2⟩) ⁻¹' B₂),
        ((measurable_pi_iff.mpr fun p => measurable_pi_apply _) hB₁).inter
          ((measurable_pi_iff.mpr fun p => measurable_pi_apply _) hB₂), ?_⟩
      ext x; simp
    have hC_gen : mX = MeasurableSpace.generateFrom C := by
      refine le_antisymm ?_ ?_
      · rw [← gauss.generates]
        refine iSup_le fun v => ?_
        intro S hS
        rcases hS with ⟨U, hU, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ?_
        refine ⟨{v}, (fun u : ({v} : Finset _) → ℝ => u ⟨v, Finset.mem_singleton_self v⟩) ⁻¹' U,
          hU.preimage (measurable_pi_apply _), ?_⟩
        ext x; simp
      · refine MeasurableSpace.generateFrom_le ?_
        rintro S ⟨F, B, hB, rfl⟩
        exact (measurable_pi_iff.mpr fun p : F => gauss.coord_meas p.1) hB
    intro E hE
    refine MeasurableSpace.induction_on_inter hC_gen hC_pi ?_ ?_ ?_ ?_ E hE
    · -- Empty set
      intro ε hε
      exact ⟨PurePointSum.zero gauss.action, by simpa [PurePointSum.eval_zero] using sq_pos_of_pos hε⟩
    · -- Cylinder `coordF ⁻¹' B`
      rintro _ ⟨F, B, hB, rfl⟩ ε hε
      let coordF : X → (F → ℝ) := fun x p => gauss.coord p.1 x
      have hcoordF_meas : Measurable coordF := measurable_pi_iff.mpr fun p => gauss.coord_meas p.1
      let ρ : Measure (F → ℝ) := μ.map coordF
      have : IsProbabilityMeasure ρ :=
        ⟨by rw [Measure.map_apply hcoordF_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hB_memLp : MemLp (B.indicator (fun _ => (1 : ℂ))) 2 ρ :=
        MemLp.of_bound (measurable_const.indicator hB).aestronglyMeasurable 1
          (ae_of_all _ fun u => by by_cases hu : u ∈ B <;> simp [hu])
      obtain ⟨φ, hφ_supp, hφ_dist, hφ_cont, hφ_memLp⟩ :=
        hB_memLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
          (ENNReal.ofReal_pos.mpr (show 0 < ε / 3 by linarith)).ne'
      obtain ⟨L, hL⟩ := exists_trigPoly_l2_approx_of_hasCompactSupport ρ hφ_cont hφ_supp (ε := ε / 3) (by linarith)
      let len := L.length
      -- Approximate each exponential term in `L` by a `PurePointSum`.
      let termCoeff (i : Fin len) : ℂ := (L.get i).1
      let termT (i : Fin len) : (Fin r → ℤ) → ℝ := fun v =>
        if hv : v ∈ F then (L.get i).2 ⟨v, hv⟩ else 0
      let Ctot : ℝ := ∑ i : Fin len, ‖termCoeff i‖ + 1
      have hCtot_pos : 0 < Ctot := by positivity
      have hex_i : ∀ i : Fin len, ∃ P : PurePointSum gauss.action,
          ∫ x, ‖Complex.exp (Complex.I * (gaussLinComb gauss F (termT i) x : ℂ)) - P.eval x‖ ^ 2 ∂μ <
            (ε / (3 * Ctot)) ^ 2 :=
        fun i => exists_purePointSum_approx_gaussExp hσ_at gauss F (termT i) (by positivity)
      choose Pi hPi using hex_i
      obtain ⟨P, hP_eval⟩ := PurePointSum.exists_finsetSum Finset.univ (fun i => (Pi i).smul (termCoeff i))
      refine ⟨P, ?_⟩
      let poly : (F → ℝ) → ℂ := fun u =>
        (L.map fun p => p.1 * Complex.exp (Complex.I * ((∑ j : F, p.2 j * u j : ℝ) : ℂ))).sum
      have hlist : ∀ (l : List (ℂ × (F → ℝ))) (g : ℂ × (F → ℝ) → ℂ),
          (l.map g).sum = ∑ i : Fin l.length, g (l.get i) := by
        intro l g
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
          rw [Fin.sum_univ_succ]; rfl
      have hpoly_eq_fin : ∀ x : X, poly (coordF x) =
          ∑ i : Fin len, termCoeff i * Complex.exp (Complex.I * (gaussLinComb gauss F (termT i) x : ℂ)) := by
        intro x
        dsimp only [poly]
        rw [hlist]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [termCoeff, gaussLinComb, coordF]
        have hsum : (∑ j : F, (L.get i).2 j * gauss.coord j.1 x) =
            ∑ v ∈ F, termT i v * gauss.coord v x := by
          rw [← Finset.sum_attach F (fun v => termT i v * gauss.coord v x)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [termT, j.2, ↓reduceDIte]
        rw [hsum]
      have hpoly_cont : Continuous poly := by
        dsimp only [poly]
        have : ∀ l : List (ℂ × (F → ℝ)),
            Continuous (fun u : F → ℝ =>
              (l.map fun p => p.1 * Complex.exp (Complex.I * ((∑ i : F, p.2 i * u i : ℝ) : ℂ))).sum) := by
          intro l
          induction l with
          | nil => simpa using continuous_const
          | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; exact Continuous.add (by fun_prop) ih
        exact this L
      have hpoly_memLp : MemLp poly 2 ρ := by
        refine MemLp.of_bound hpoly_cont.measurable.aestronglyMeasurable (∑ i : Fin len, ‖termCoeff i‖)
          (ae_of_all _ fun u => ?_)
        dsimp only [poly]
        rw [hlist]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      -- Bound 1: `∫ ‖1_{coordF⁻¹ B} - poly ∘ coordF‖^2 dμ = ∫ ‖1_B - poly‖^2 dρ ≤ (2 * ε / 3)^2`.
      have h1_rho : ∫ u, ‖B.indicator (fun _ => (1 : ℂ)) u - poly u‖ ^ 2 ∂ρ ≤ (2 * ε / 3) ^ 2 := by
        have h1a : ∫ u, ‖B.indicator (fun _ => (1 : ℂ)) u - φ u‖ ^ 2 ∂ρ ≤ (ε / 3) ^ 2 :=
          eLpNorm_two_le_iff_integral_sq_le (hB_memLp.sub hφ_memLp) (by linarith) hφ_dist
        have hsplit : ∀ u, B.indicator (fun _ => (1 : ℂ)) u - poly u =
            (B.indicator (fun _ => (1 : ℂ)) u - φ u) + (φ u - poly u) := fun u => by ring
        simp_rw [hsplit]
        have h := l2_integral_add_le
          ((memLp_two_iff_integrable_sq_norm (hB_memLp.sub hφ_memLp).aestronglyMeasurable).mp (hB_memLp.sub hφ_memLp))
          ((memLp_two_iff_integrable_sq_norm (hφ_memLp.sub hpoly_memLp).aestronglyMeasurable).mp (hφ_memLp.sub hpoly_memLp))
          (hB_memLp.sub hφ_memLp).aestronglyMeasurable (hφ_memLp.sub hpoly_memLp).aestronglyMeasurable
          (by linarith) (by linarith) h1a hL.le
        simpa [show ε / 3 + ε / 3 = 2 * ε / 3 by ring] using h
      have h1_X : ∫ x, ‖(coordF ⁻¹' B).indicator (fun _ => (1 : ℂ)) x - poly (coordF x)‖ ^ 2 ∂μ ≤
          (2 * ε / 3) ^ 2 := by
        have heq_ind : ∀ x, (coordF ⁻¹' B).indicator (fun _ => (1 : ℂ)) x =
            B.indicator (fun _ => (1 : ℂ)) (coordF x) := fun x => by
          by_cases hx : coordF x ∈ B <;> simp [hx]
        simp_rw [heq_ind]
        have hmap := integral_map (μ := μ) (φ := coordF)
          (f := fun u => ‖B.indicator (fun _ => (1 : ℂ)) u - poly u‖ ^ 2)
          hcoordF_meas.aemeasurable
          ((((measurable_const.indicator hB).sub hpoly_cont.measurable).norm.pow_const 2).aestronglyMeasurable)
        rw [← hmap]
        exact h1_rho
      -- Bound 2: `∫ ‖poly (coordF x) - P.eval x‖^2 dμ < (ε / 3)^2`.
      have h2_X : ∫ x, ‖poly (coordF x) - P.eval x‖ ^ 2 ∂μ < (ε / 3) ^ 2 := by
        have hEq : ∀ x, poly (coordF x) - P.eval x =
            ∑ i : Fin len, termCoeff i *
              (Complex.exp (Complex.I * (gaussLinComb gauss F (termT i) x : ℂ)) - (Pi i).eval x) := by
          intro x
          rw [hpoly_eq_fin x, hP_eval x, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [PurePointSum.eval_smul]; ring
        simp_rw [hEq]
        have hterm_m : ∀ i : Fin len,
            MemLp (fun x => termCoeff i *
              (Complex.exp (Complex.I * (gaussLinComb gauss F (termT i) x : ℂ)) - (Pi i).eval x)) 2 μ :=
          fun i => MemLp.of_bound
            ((measurable_const.mul ((Complex.continuous_exp.measurable.comp
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                (Finset.measurable_sum F fun p _ => measurable_const.mul (gauss.coord_meas p))))).sub
              (Pi i).eval_meas))).aestronglyMeasurable
            (‖termCoeff i‖ * (1 + (Pi i).bound)) (ae_of_all _ fun x => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
                (by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]) ((Pi i).eval_bdd x))) (norm_nonneg _))
        have hle := l2_integral_finset_sum_le Finset.univ
          (fun i x => termCoeff i * (Complex.exp (Complex.I * (gaussLinComb gauss F (termT i) x : ℂ)) - (Pi i).eval x))
          (fun i => ‖termCoeff i‖ * (ε / (3 * Ctot)))
          (fun i _ => (hterm_m i).aestronglyMeasurable)
          (fun i _ => (memLp_two_iff_integrable_sq_norm (hterm_m i).aestronglyMeasurable).mp (hterm_m i))
          (fun i _ => mul_nonneg (norm_nonneg _) (by positivity))
          (fun i _ => by
            have hEq' : ∀ x, ‖termCoeff i * (Complex.exp (Complex.I * (gaussLinComb gauss F (termT i) x : ℂ)) - (Pi i).eval x)‖ ^ 2 =
                ‖termCoeff i‖ ^ 2 * ‖Complex.exp (Complex.I * (gaussLinComb gauss F (termT i) x : ℂ)) - (Pi i).eval x‖ ^ 2 := fun x => by
              rw [norm_mul, mul_pow]
            simp_rw [hEq']
            rw [integral_const_mul, mul_pow]
            exact mul_le_mul_of_nonneg_left (hPi i).le (sq_nonneg _))
        refine lt_of_le_of_lt hle ?_
        rw [← Finset.sum_mul]
        have hlt : (∑ i : Fin len, ‖termCoeff i‖) * (ε / (3 * Ctot)) < ε / 3 := by
          have hfrac : (∑ i : Fin len, ‖termCoeff i‖) / Ctot < 1 := by
            rw [div_lt_one hCtot_pos]; dsimp only [Ctot]; linarith
          calc
            (∑ i : Fin len, ‖termCoeff i‖) * (ε / (3 * Ctot))
                = ((∑ i : Fin len, ‖termCoeff i‖) / Ctot) * (ε / 3) := by
                  have hne := hCtot_pos.ne'
                  field_simp
            _ < 1 * (ε / 3) := mul_lt_mul_of_pos_right hfrac (by linarith)
            _ = ε / 3 := one_mul _
        exact pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      -- Combine Bound 1 + Bound 2.
      have hf1_m : MemLp (fun x => (coordF ⁻¹' B).indicator (fun _ => (1 : ℂ)) x - poly (coordF x)) 2 μ :=
        (MemLp.of_bound (measurable_const.indicator (hcoordF_meas hB)).aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            by_cases hx : x ∈ coordF ⁻¹' B
            · rw [Set.indicator_of_mem hx]; simp
            · rw [Set.indicator_of_notMem hx]; simp)).sub
          (hpoly_memLp.comp_measurePreserving ⟨hcoordF_meas, rfl⟩)
      have hf2_m : MemLp (fun x => poly (coordF x) - P.eval x) 2 μ :=
        (hpoly_memLp.comp_measurePreserving ⟨hcoordF_meas, rfl⟩).sub
          (MemLp.of_bound P.eval_meas.aestronglyMeasurable P.bound (ae_of_all _ P.eval_bdd))
      have hsplit : ∀ x, (coordF ⁻¹' B).indicator (fun _ => (1 : ℂ)) x - P.eval x =
          ((coordF ⁻¹' B).indicator (fun _ => (1 : ℂ)) x - poly (coordF x)) +
            (poly (coordF x) - P.eval x) := fun x => by ring
      change ∫ x, ‖(coordF ⁻¹' B).indicator (fun _ => (1 : ℂ)) x - P.eval x‖ ^ 2 ∂μ < ε ^ 2
      simp_rw [hsplit]
      set b : ℝ := Real.sqrt (∫ x, ‖poly (coordF x) - P.eval x‖ ^ 2 ∂μ)
      have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
      have hb_lt : b < ε / 3 := (Real.sqrt_lt' (by linarith)).mpr h2_X
      have htot := l2_integral_add_le (a := 2 * ε / 3) (b := b)
        ((memLp_two_iff_integrable_sq_norm hf1_m.aestronglyMeasurable).mp hf1_m)
        ((memLp_two_iff_integrable_sq_norm hf2_m.aestronglyMeasurable).mp hf2_m)
        hf1_m.aestronglyMeasurable hf2_m.aestronglyMeasurable
        (by linarith) hb_nn h1_X
        (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).ge
      exact lt_of_le_of_lt htot (pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num))
    · -- Complements: `1_{Sᶜ} = 1 - 1_S`
      intro S _ ih ε hε
      obtain ⟨P, hP⟩ := ih ε hε
      refine ⟨(PurePointSum.const gauss.action 1).add (P.smul (-1)), ?_⟩
      have heq : ∀ x, Sᶜ.indicator (fun _ => (1 : ℂ)) x -
          ((PurePointSum.const gauss.action 1).add (P.smul (-1))).eval x =
          -(S.indicator (fun _ => (1 : ℂ)) x - P.eval x) := fun x => by
        rw [PurePointSum.eval_add, PurePointSum.eval_const, PurePointSum.eval_smul]
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]; ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]; ring
      simp_rw [heq, norm_neg]
      exact hP
    · -- Disjoint countable union `⋃ n, f n`
      intro f hdisj hf ih ε hε
      obtain ⟨N, hN⟩ : ∃ N : ℕ, μ.real (⋃ n ≥ N, f n) < (ε / 2) ^ 2 := by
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
        have htend : Tendsto (fun N : ℕ => μ (⋃ n ≥ N, f n)) atTop (nhds (μ (⋂ N : ℕ, ⋃ n ≥ N, f n))) :=
          tendsto_measure_iInter_atTop
            (fun N => (MeasurableSet.biUnion (Set.to_countable _) fun n _ => hf n).nullMeasurableSet)
            hmono ⟨0, measure_ne_top μ _⟩
        rw [hinter, measure_empty] at htend
        have hreal : Tendsto (fun N : ℕ => μ.real (⋃ n ≥ N, f n)) atTop (nhds 0) := by
          have := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
          simpa [Function.comp_def, measureReal_def] using this
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hreal) ((ε / 2) ^ 2) (by positivity)
        refine ⟨N, ?_⟩
        have := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
      have hex_i : ∀ i : Fin N, ∃ P : PurePointSum gauss.action,
          ∫ x, ‖(f i.1).indicator (fun _ => (1 : ℂ)) x - P.eval x‖ ^ 2 ∂μ <
            (ε / (2 * ((N : ℝ) + 1))) ^ 2 :=
        fun i => ih i.1 (ε / (2 * ((N : ℝ) + 1))) (by positivity)
      choose Pi hPi using hex_i
      obtain ⟨P, hP_eval⟩ := PurePointSum.exists_finsetSum Finset.univ Pi
      refine ⟨P, ?_⟩
      have hdecomp : ∀ x, (⋃ n, f n).indicator (fun _ => (1 : ℂ)) x - P.eval x =
          (⋃ n ≥ N, f n).indicator (fun _ => (1 : ℂ)) x +
            ∑ i : Fin N, ((f i.1).indicator (fun _ => (1 : ℂ)) x - (Pi i).eval x) := by
        intro x
        rw [hP_eval x, Finset.sum_sub_distrib, ← add_sub_assoc]
        congr 1
        by_cases hx : x ∈ ⋃ n, f n
        · rcases Set.mem_iUnion.mp hx with ⟨n₀, hn₀⟩
          rw [Set.indicator_of_mem hx]
          by_cases hlt : n₀ < N
          · have hnot : x ∉ ⋃ n ≥ N, f n := by
              intro hmem; rcases Set.mem_iUnion₂.mp hmem with ⟨n₁, hn₁, hx1⟩
              exact Set.disjoint_left.mp (hdisj (by omega : n₀ ≠ n₁)) hn₀ hx1
            rw [Set.indicator_of_notMem hnot, zero_add, Finset.sum_eq_single (⟨n₀, hlt⟩ : Fin N)]
            · simp [hn₀]
            · intro i _ hi
              exact Set.indicator_of_notMem
                (Set.disjoint_left.mp (hdisj (fun h => hi (Fin.ext h.symm))) hn₀) _
            · intro habs; exact (habs (Finset.mem_univ _)).elim
          · rw [Set.indicator_of_mem (Set.mem_iUnion₂.mpr ⟨n₀, by omega, hn₀⟩)]
            have h0 : ∑ i : Fin N, (f i.1).indicator (fun _ => (1 : ℂ)) x = 0 :=
              Finset.sum_eq_zero fun i _ =>
                Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj (by omega : n₀ ≠ i.1)) hn₀) _
            rw [h0, add_zero]
        · rw [Set.indicator_of_notMem hx]
          have hnot : x ∉ ⋃ n ≥ N, f n := fun h =>
            hx (let ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp h; Set.mem_iUnion.mpr ⟨n, hn⟩)
          rw [Set.indicator_of_notMem hnot, zero_add]
          symm
          exact Finset.sum_eq_zero fun i _ =>
            Set.indicator_of_notMem (fun hi => hx (Set.mem_iUnion.mpr ⟨i.1, hi⟩)) _
      simp_rw [hdecomp]
      have htail_m : MemLp ((⋃ n ≥ N, f n).indicator (fun _ => (1 : ℂ))) 2 μ :=
        MemLp.of_bound
          (measurable_const.indicator (MeasurableSet.biUnion (Set.to_countable _) fun n _ => hf n)).aestronglyMeasurable
          1 (ae_of_all _ fun x => by by_cases hx : x ∈ ⋃ n ≥ N, f n <;> simp [hx])
      have hterm_m : ∀ i : Fin N, MemLp (fun x => (f i.1).indicator (fun _ => (1 : ℂ)) x - (Pi i).eval x) 2 μ :=
        fun i => (MemLp.of_bound (measurable_const.indicator (hf i.1)).aestronglyMeasurable 1
          (ae_of_all _ fun x => by by_cases hx : x ∈ f i.1 <;> simp [hx])).sub
          (MemLp.of_bound (Pi i).eval_meas.aestronglyMeasurable (Pi i).bound (ae_of_all _ (Pi i).eval_bdd))
      have hsum_m := memLp_finset_sum' Finset.univ _ fun i _ => hterm_m i
      have htail_int : ∫ x, ‖(⋃ n ≥ N, f n).indicator (fun _ => (1 : ℂ)) x‖ ^ 2 ∂μ < (ε / 2) ^ 2 := by
        have hEq : (fun x => ‖(⋃ n ≥ N, f n).indicator (fun _ => (1 : ℂ)) x‖ ^ 2) =
            (⋃ n ≥ N, f n).indicator (fun _ => (1 : ℝ)) := by
          ext x; by_cases hx : x ∈ ⋃ n ≥ N, f n <;> simp [hx]
        rw [hEq, integral_indicator_const _ (MeasurableSet.biUnion (Set.to_countable _) fun n _ => hf n),
          smul_eq_mul, mul_one]
        exact hN
      have hsum_le : ∫ x, ‖∑ i : Fin N, ((f i.1).indicator (fun _ => (1 : ℂ)) x - (Pi i).eval x)‖ ^ 2 ∂μ ≤
          (ε / 2) ^ 2 := by
        have h1 := l2_integral_finset_sum_le Finset.univ
          (fun i x => (f i.1).indicator (fun _ => (1 : ℂ)) x - (Pi i).eval x)
          (fun _ => ε / (2 * ((N : ℝ) + 1)))
          (fun i _ => (hterm_m i).aestronglyMeasurable)
          (fun i _ => (memLp_two_iff_integrable_sq_norm (hterm_m i).aestronglyMeasurable).mp (hterm_m i))
          (fun _ _ => by positivity)
          (fun i _ => (hPi i).le)
        refine h1.trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hle : (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) ≤ ε / 2 := by
          have hfrac : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          have hne : (N : ℝ) + 1 ≠ 0 := by positivity
          calc (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) = ((N : ℝ) / ((N : ℝ) + 1)) * (ε / 2) := by field_simp
            _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hfrac (by linarith)
            _ = ε / 2 := one_mul _
        exact pow_le_pow_left₀ (by positivity) hle 2
      set a : ℝ := Real.sqrt (∫ x, ‖(⋃ n ≥ N, f n).indicator (fun _ => (1 : ℂ)) x‖ ^ 2 ∂μ)
      have ha_lt : a < ε / 2 := (Real.sqrt_lt' (by linarith)).mpr htail_int
      have htot := l2_integral_add_le
        ((memLp_two_iff_integrable_sq_norm htail_m.aestronglyMeasurable).mp htail_m)
        ((memLp_two_iff_integrable_sq_norm hsum_m.aestronglyMeasurable).mp hsum_m)
        htail_m.aestronglyMeasurable hsum_m.aestronglyMeasurable
        (Real.sqrt_nonneg _) (by linarith)
        (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).ge hsum_le
      exact lt_of_le_of_lt htot (pow_lt_pow_left₀ (by linarith)
        (by linarith [Real.sqrt_nonneg (∫ x, ‖(⋃ n ≥ N, f n).indicator (fun _ => (1 : ℂ)) x‖ ^ 2 ∂μ)])
        (by norm_num))
  -- Step 2: Approximate any bounded measurable `g : X → ℂ` uniformly by a finite grid simple function,
  -- then approximate each grid cell indicator in `L^2(μ)` by a `PurePointSum`!
  intro g hg_meas hg_bdd ε hε
  rcases hg_bdd with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := by positivity
  have hg_le : ∀ x, ‖g x‖ ≤ M := fun x => (hM₀ x).trans (le_max_left _ _)
  -- Partition `[-M, M] × [-M, M]` into `K × K` grid boxes with diameter `< ε / 2`.
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * M / ε)
  have hK_pos : 1 ≤ K := by
    have hgt : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK.le
    exact_mod_cast Nat.pos_of_ne_zero (by intro h0; subst h0; simp at hgt)
  let step : ℝ := (2 * M) / (K : ℝ)
  have hstep_pos : 0 < step := by positivity
  have hstep_small : 2 * step < ε / 2 := by
    have h1 := (div_lt_iff₀ hε).mp hK
    dsimp only [step]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ))]
    linarith
  let cell (ij : Fin K × Fin K) : Set X :=
    {x | (-(M) + (ij.1 : ℝ) * step ≤ (g x).re ∧
            (if ij.1.1 + 1 = K then (g x).re ≤ M else (g x).re < -(M) + ((ij.1 : ℝ) + 1) * step)) ∧
         (-(M) + (ij.2 : ℝ) * step ≤ (g x).im ∧
            (if ij.2.1 + 1 = K then (g x).im ≤ M else (g x).im < -(M) + ((ij.2 : ℝ) + 1) * step))}
  let val (ij : Fin K × Fin K) : ℂ :=
    ⟨-M + (ij.1 : ℝ) * step, -M + (ij.2 : ℝ) * step⟩
  have hcell_meas : ∀ ij, MeasurableSet (cell ij) := by
    intro ij
    have hre : Measurable (fun x => (g x).re) := Complex.measurable_re.comp hg_meas
    have him : Measurable (fun x => (g x).im) := Complex.measurable_im.comp hg_meas
    have h1 : MeasurableSet {x | -M + (ij.1 : ℝ) * step ≤ (g x).re} :=
      measurableSet_le measurable_const hre
    have h2 : MeasurableSet {x | if ij.1.1 + 1 = K then (g x).re ≤ M else (g x).re < -M + ((ij.1 : ℝ) + 1) * step} := by
      split_ifs
      · exact measurableSet_le hre measurable_const
      · exact measurableSet_lt hre measurable_const
    have h3 : MeasurableSet {x | -M + (ij.2 : ℝ) * step ≤ (g x).im} :=
      measurableSet_le measurable_const him
    have h4 : MeasurableSet {x | if ij.2.1 + 1 = K then (g x).im ≤ M else (g x).im < -M + ((ij.2 : ℝ) + 1) * step} := by
      split_ifs
      · exact measurableSet_le him measurable_const
      · exact measurableSet_lt him measurable_const
    exact (h1.inter h2).inter (h3.inter h4)
  -- Show every `x : X` belongs to a UNIQUE `cell ij`, and on that cell `‖g x - val ij‖ < ε / 2`.
  have hcoord_bin : ∀ y : ℝ, -M ≤ y → y ≤ M →
      ∃! i : Fin K, -M + (i : ℝ) * step ≤ y ∧
        (if i.1 + 1 = K then y ≤ M else y < -M + ((i : ℝ) + 1) * step) := by
    intro y hlo hhi
    let idx : ℕ := min (K - 1) (Nat.floor ((y + M) / step))
    have hidx_le_sub : idx ≤ K - 1 := Nat.min_le_left _ _
    have hidx_lt : idx < K := by omega
    refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
    · constructor
      · have hle_fl : (idx : ℝ) ≤ (y + M) / step :=
          le_trans (by exact_mod_cast Nat.min_le_right _ _)
            (Nat.floor_le (div_nonneg (by linarith) hstep_pos.le))
        have := (le_div_iff₀ hstep_pos).mp hle_fl
        linarith
      · split_ifs with hlast
        · exact hhi
        · have hlast' : idx + 1 ≠ K := hlast
          have hidx_lt_sub : idx < K - 1 := by omega
          have hfl_lt : Nat.floor ((y + M) / step) < K - 1 := by
            by_contra hge
            push Not at hge
            have : idx = K - 1 := Nat.min_eq_left hge
            omega
          have hidx_eq : idx = Nat.floor ((y + M) / step) := Nat.min_eq_right hfl_lt.le
          have hlt : (y + M) / step < (idx : ℝ) + 1 := by
            rw [hidx_eq]; exact Nat.lt_floor_add_one _
          have := (div_lt_iff₀ hstep_pos).mp hlt
          linarith
    · intro j ⟨hj_lo, hj_hi⟩
      apply Fin.ext
      by_contra hne
      have hj_lt : j.1 < K := j.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hj_not_last : j.1 + 1 ≠ K := by omega
        simp only [hj_not_last, ↓reduceIte] at hj_hi
        have hidx_le : (j.1 + 1 : ℝ) ≤ (idx : ℝ) := by exact_mod_cast hlt
        have hle_fl : (idx : ℝ) ≤ (y + M) / step :=
          le_trans (by exact_mod_cast Nat.min_le_right _ _)
            (Nat.floor_le (div_nonneg (by linarith) hstep_pos.le))
        have h1 := (le_div_iff₀ hstep_pos).mp hle_fl
        nlinarith
      · have hlt' : idx < j.1 := hgt
        have hidx_lt_sub : idx < K - 1 := by omega
        have hfl_lt : Nat.floor ((y + M) / step) < K - 1 := by
          by_contra hge
          push Not at hge
          have : idx = K - 1 := Nat.min_eq_left hge
          omega
        have hidx_eq : idx = Nat.floor ((y + M) / step) := Nat.min_eq_right hfl_lt.le
        have hlt_fl : (y + M) / step < (idx : ℝ) + 1 := by
          rw [hidx_eq]; exact Nat.lt_floor_add_one _
        have h1 := (div_lt_iff₀ hstep_pos).mp hlt_fl
        have hj_ge : (idx : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        nlinarith
  let simpG (x : X) : ℂ := ∑ ij : Fin K × Fin K, val ij * (cell ij).indicator (fun _ => (1 : ℂ)) x
  have hg_simpG : ∀ x, ‖g x - simpG x‖ ≤ ε / 2 := by
    intro x
    have hre_bd : |(g x).re| ≤ M := (Complex.abs_re_le_norm (g x)).trans (hg_le x)
    have him_bd : |(g x).im| ≤ M := (Complex.abs_im_le_norm (g x)).trans (hg_le x)
    obtain ⟨i₀, hi₀, hi₀_uniq⟩ := hcoord_bin (g x).re (abs_le.mp hre_bd).1 (abs_le.mp hre_bd).2
    obtain ⟨j₀, hj₀, hj₀_uniq⟩ := hcoord_bin (g x).im (abs_le.mp him_bd).1 (abs_le.mp him_bd).2
    have hmem : x ∈ cell (i₀, j₀) := ⟨hi₀, hj₀⟩
    have hsimp_eq : simpG x = val (i₀, j₀) := by
      dsimp only [simpG]
      rw [Finset.sum_eq_single (i₀, j₀)]
      · simp [hmem]
      · intro ij _ hij
        have hnot : x ∉ cell ij := fun h => hij (Prod.ext (hi₀_uniq ij.1 h.1) (hj₀_uniq ij.2 h.2))
        simp [hnot]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    rw [hsimp_eq]
    have hre_diff : |(g x).re - (val (i₀, j₀)).re| ≤ step := by
      dsimp only [val]
      have h1 : -M + (i₀ : ℝ) * step ≤ (g x).re := hi₀.1
      have h2 : (g x).re ≤ -M + ((i₀ : ℝ) + 1) * step := by
        have hhi := hi₀.2
        split_ifs at hhi with hlast
        · have : -M + ((i₀ : ℝ) + 1) * step = M := by
            dsimp only [step]
            have hKeq : ((i₀ : ℝ) + 1) = (K : ℝ) := by exact_mod_cast hlast
            rw [hKeq, mul_div_cancel₀ _ (by positivity)]; ring
          linarith
        · exact hhi.le
      rw [abs_le]; constructor <;> linarith
    have him_diff : |(g x).im - (val (i₀, j₀)).im| ≤ step := by
      dsimp only [val]
      have h1 : -M + (j₀ : ℝ) * step ≤ (g x).im := hj₀.1
      have h2 : (g x).im ≤ -M + ((j₀ : ℝ) + 1) * step := by
        have hhi := hj₀.2
        split_ifs at hhi with hlast
        · have : -M + ((j₀ : ℝ) + 1) * step = M := by
            dsimp only [step]
            have hKeq : ((j₀ : ℝ) + 1) = (K : ℝ) := by exact_mod_cast hlast
            rw [hKeq, mul_div_cancel₀ _ (by positivity)]; ring
          linarith
        · exact hhi.le
      rw [abs_le]; constructor <;> linarith
    calc
      ‖g x - val (i₀, j₀)‖ ≤ |(g x - val (i₀, j₀)).re| + |(g x - val (i₀, j₀)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = |(g x).re - (val (i₀, j₀)).re| + |(g x).im - (val (i₀, j₀)).im| := by simp
      _ ≤ step + step := add_le_add hre_diff him_diff
      _ ≤ ε / 2 := by linarith
  -- Approximate each `cell ij` indicator in `L^2(μ)` by a `PurePointSum`.
  let Cval : ℝ := ∑ ij : Fin K × Fin K, ‖val ij‖ + 1
  have hCval_pos : 0 < Cval := by positivity
  have hex_ij : ∀ ij : Fin K × Fin K, ∃ P : PurePointSum gauss.action,
      ∫ x, ‖(cell ij).indicator (fun _ => (1 : ℂ)) x - P.eval x‖ ^ 2 ∂μ < (ε / (2 * Cval)) ^ 2 :=
    fun ij => hind (cell ij) (hcell_meas ij) (ε / (2 * Cval)) (by positivity)
  choose Pij hPij using hex_ij
  obtain ⟨P, hP_eval⟩ := PurePointSum.exists_finsetSum Finset.univ (fun ij => (Pij ij).smul (val ij))
  refine ⟨P.n, P.ψ, P.χ, P.θ, P.ψ_meas, P.ψ_bdd, P.ψ_inv, P.χ_meas, P.χ_bdd, P.χ_eig, ?_⟩
  change ∫ x, ‖g x - P.eval x‖ ^ 2 ∂μ < ε ^ 2
  have h1 : ∫ x, ‖g x - simpG x‖ ^ 2 ∂μ ≤ (ε / 2) ^ 2 := by
    have hsimpG_m : Measurable simpG :=
      Finset.measurable_sum _ fun ij _ => measurable_const.mul (measurable_const.indicator (hcell_meas ij))
    have hint1 : Integrable (fun x => ‖g x - simpG x‖ ^ 2) μ :=
      Integrable.of_bound (((hg_meas.sub hsimpG_m).norm.pow_const 2).aestronglyMeasurable)
        ((ε / 2) ^ 2) (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hg_simpG x) 2)
    calc
      ∫ x, ‖g x - simpG x‖ ^ 2 ∂μ ≤ ∫ _x, (ε / 2) ^ 2 ∂μ :=
        integral_mono hint1 (integrable_const _) fun x => pow_le_pow_left₀ (norm_nonneg _) (hg_simpG x) 2
      _ = (ε / 2) ^ 2 := by simp
  have h2 : ∫ x, ‖simpG x - P.eval x‖ ^ 2 ∂μ < (ε / 2) ^ 2 := by
    have hEq : ∀ x, simpG x - P.eval x =
        ∑ ij : Fin K × Fin K, val ij * ((cell ij).indicator (fun _ => (1 : ℂ)) x - (Pij ij).eval x) := by
      intro x; dsimp only [simpG]; rw [hP_eval x, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ij _ => by rw [PurePointSum.eval_smul]; ring
    simp_rw [hEq]
    have hterm_m : ∀ ij : Fin K × Fin K,
        MemLp (fun x => val ij * ((cell ij).indicator (fun _ => (1 : ℂ)) x - (Pij ij).eval x)) 2 μ :=
      fun ij => ((MemLp.of_bound (measurable_const.indicator (hcell_meas ij)).aestronglyMeasurable 1
        (ae_of_all _ fun x => by by_cases hx : x ∈ cell ij <;> simp [hx])).sub
        (MemLp.of_bound (Pij ij).eval_meas.aestronglyMeasurable (Pij ij).bound
          (ae_of_all _ (Pij ij).eval_bdd))).const_mul _
    have hle := l2_integral_finset_sum_le Finset.univ
      (fun ij x => val ij * ((cell ij).indicator (fun _ => (1 : ℂ)) x - (Pij ij).eval x))
      (fun ij => ‖val ij‖ * (ε / (2 * Cval)))
      (fun ij _ => (hterm_m ij).aestronglyMeasurable)
      (fun ij _ => (memLp_two_iff_integrable_sq_norm (hterm_m ij).aestronglyMeasurable).mp (hterm_m ij))
      (fun ij _ => mul_nonneg (norm_nonneg _) (by positivity))
      (fun ij _ => by
        have hEq' : ∀ x, ‖val ij * ((cell ij).indicator (fun _ => (1 : ℂ)) x - (Pij ij).eval x)‖ ^ 2 =
            ‖val ij‖ ^ 2 * ‖(cell ij).indicator (fun _ => (1 : ℂ)) x - (Pij ij).eval x‖ ^ 2 := fun x => by
          rw [norm_mul, mul_pow]
        simp_rw [hEq']
        rw [integral_const_mul, mul_pow]
        exact mul_le_mul_of_nonneg_left (hPij ij).le (sq_nonneg _))
    refine lt_of_le_of_lt hle ?_
    rw [← Finset.sum_mul]
    have hlt : (∑ ij : Fin K × Fin K, ‖val ij‖) * (ε / (2 * Cval)) < ε / 2 := by
      have hfrac : (∑ ij : Fin K × Fin K, ‖val ij‖) / Cval < 1 := by
        rw [div_lt_one hCval_pos]; dsimp only [Cval]; linarith
      calc
        (∑ ij : Fin K × Fin K, ‖val ij‖) * (ε / (2 * Cval))
            = ((∑ ij : Fin K × Fin K, ‖val ij‖) / Cval) * (ε / 2) := by
              have hne := hCval_pos.ne'
              field_simp
        _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right hfrac (by linarith)
        _ = ε / 2 := one_mul _
    exact pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have hsimpG_m : MemLp simpG 2 μ :=
    memLp_finset_sum' Finset.univ _ fun ij _ =>
      (MemLp.of_bound (measurable_const.indicator (hcell_meas ij)).aestronglyMeasurable 1
        (ae_of_all _ fun x => by by_cases hx : x ∈ cell ij <;> simp [hx])).const_mul _
  have hg_m : MemLp g 2 μ := MemLp.of_bound hg_meas.aestronglyMeasurable M (ae_of_all _ hg_le)
  have hP_m : MemLp P.eval 2 μ := MemLp.of_bound P.eval_meas.aestronglyMeasurable P.bound (ae_of_all _ P.eval_bdd)
  have hsplit : ∀ x, g x - P.eval x = (g x - simpG x) + (simpG x - P.eval x) := fun x => by ring
  simp_rw [hsplit]
  set b : ℝ := Real.sqrt (∫ x, ‖simpG x - P.eval x‖ ^ 2 ∂μ)
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hb_lt : b < ε / 2 := (Real.sqrt_lt' (by linarith)).mpr h2
  have htot := l2_integral_add_le (a := ε / 2) (b := b)
    ((memLp_two_iff_integrable_sq_norm (hg_m.sub hsimpG_m).aestronglyMeasurable).mp (hg_m.sub hsimpG_m))
    ((memLp_two_iff_integrable_sq_norm (hsimpG_m.sub hP_m).aestronglyMeasurable).mp (hsimpG_m.sub hP_m))
    (hg_m.sub hsimpG_m).aestronglyMeasurable (hsimpG_m.sub hP_m).aestronglyMeasurable
    (by linarith) hb_nn h1
    (by change ∫ x, ‖simpG x - P.eval x‖ ^ 2 ∂μ ≤ b ^ 2; exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).ge)
  exact lt_of_le_of_lt htot (pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num))

/-- **Atomic Gaussian `ℤ^r`-system witness with pure point spectrum:**
for every purely atomic symmetric finite Borel measure `σ_at` on `Torus r`, the canonical
stationary Gaussian `ℤ^r`-action `mkStationaryGaussianAction hσ_symm` has pure point spectrum. -/
theorem atomicGaussian_hasPurePointSpectrum {r : ℕ} {σ_at : Measure (Torus r)}
    [IsFiniteMeasure σ_at]
    (hσ_at : ∃ A : Set (Torus r), A.Countable ∧ σ_at Aᶜ = 0)
    (hσ_symm : σ_at.map Neg.neg = σ_at) :
    HasPurePointSpectrum (mkStationaryGaussianAction hσ_symm).action :=
  stationaryGaussian_hasPurePointSpectrum_of_atomic hσ_at (mkStationaryGaussianAction hσ_symm)

/-! ### Section 4: Theorem 5(b) — Complete Statements (`thm:gaussian`(b)) -/

/-- Conditional expectation of a bounded measurable `f : Z × X_dec → ℂ` given `Z` equals the
fiberwise integral `g z = ∫ x, f (z, x) ∂μ_dec`, so `f (z, x) - g z` has conditional expectation `0`. -/
private lemma condExp_sub_fiberIntegral_eq_zero {Z X_dec : Type*}
    [MeasurableSpace Z] [MeasurableSpace X_dec]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ_dec : Measure X_dec} [IsProbabilityMeasure μ_dec]
    {f : Z × X_dec → ℂ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ p, ‖f p‖ ≤ M) :
    let g : Z → ℂ := fun z => ∫ x, f (z, x) ∂μ_dec
    (ν.prod μ_dec)[(fun p : Z × X_dec => f p - g p.1) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ν.prod μ_dec] 0 := by
  intro g
  rcases hf_bdd with ⟨M, hM⟩
  have hf_int : Integrable f (ν.prod μ_dec) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (max M 0)
      (ae_of_all _ fun p => (hM p).trans (le_max_left _ _))
  have hg_meas : Measurable g := hf_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hg_bdd : ∀ z, ‖g z‖ ≤ max M 0 := fun z => by
    dsimp only [g]
    calc ‖∫ x, f (z, x) ∂μ_dec‖ ≤ ∫ x, ‖f (z, x)‖ ∂μ_dec := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, max M 0 ∂μ_dec :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun x => (hM (z, x)).trans (le_max_left _ _))
      _ = max M 0 := by simp
  have hg_int : Integrable (fun p : Z × X_dec => g p.1) (ν.prod μ_dec) :=
    Integrable.of_bound (hg_meas.comp measurable_fst).aestronglyMeasurable (max M 0)
      (ae_of_all _ fun p => hg_bdd p.1)
  have hm : MeasurableSpace.comap (Prod.fst : Z × X_dec → Z) inferInstance ≤ Prod.instMeasurableSpace :=
    measurable_fst.comap_le
  have : SigmaFinite ((ν.prod μ_dec).trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hf_int.sub hg_int)
    (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  rcases hs with ⟨A, hA, rfl⟩
  have hset : (Prod.fst : Z × X_dec → Z) ⁻¹' A = A ×ˢ (Set.univ : Set X_dec) := by ext ⟨z, x⟩; simp
  rw [hset, integral_zero]
  change (0 : ℂ) = ∫ p in A ×ˢ (Set.univ : Set X_dec), (f p - g p.1) ∂(ν.prod μ_dec)
  rw [← Measure.prod_restrict]
  have hint_res : Integrable (fun p : Z × X_dec => f p - g p.1)
      ((ν.restrict A).prod (μ_dec.restrict Set.univ)) := by
    rw [Measure.prod_restrict]; exact (hf_int.sub hg_int).integrableOn
  rw [integral_prod _ hint_res, Measure.restrict_univ]
  symm
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  have hf_z : Integrable (fun x => f (z, x)) μ_dec :=
    Integrable.of_bound (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (max M 0) (ae_of_all _ fun x => (hM (z, x)).trans (le_max_left _ _))
  dsimp only
  rw [integral_sub hf_z (integrable_const (g z)), integral_const, probReal_univ, one_smul]
  exact sub_self (g z)

/-- **Theorem 5(b) (`thm:gaussian`(b)) — Full convergence for mixed pure-point-plus-decaying
Gaussian `ℤ^r`-actions:**
on the product `X_σ = Z × X_dec` (`μ_σ = ν.prod μ_dec`) of any pure-point-spectrum `ℤ^r`-system
`(Z, ν, actZ)` and any stationary Gaussian `ℤ^r`-action `(X_dec, μ_dec, gauss_dec)` with
logarithmic spectral decay `HasLogSpectralDecay σ_dec C₀ α` (`α > 0`), for pairwise distinct
nonzero directions `v : Fin (k + 1) → Fin r → ℤ` and bounded measurable functions
`f : Fin (k + 1) → (Z × X_dec) → ℂ`, on a single `μ_σ`-conull set, simultaneously for every
nilsequence `w : ℤ → ℂ`, both the full averages of `f` and the projected averages of
`g m z = ∫ x, f m (z, x) ∂μ_dec` converge to the exact same limit. -/
theorem theorem5b_mixed_gaussian_convergence
    {k r : ℕ} (hr : 1 ≤ r)
    {Z X_dec : Type*} [MeasurableSpace Z] [MeasurableSpace X_dec]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ_dec : Measure X_dec} [IsProbabilityMeasure μ_dec]
    {σ_dec : Measure (Torus r)} {C₀ α : ℝ}
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    (hPPS : HasPurePointSpectrum actZ)
    (gauss_dec : StationaryGaussianAction r X_dec μ_dec σ_dec)
    (hdecay : HasLogSpectralDecay σ_dec C₀ α)
    (v : Fin (k + 1) → Fin r → ℤ)
    (hv0 : ∀ m : Fin (k + 1), v m ≠ 0)
    (hv_inj : Function.Injective v)
    (f : Fin (k + 1) → (Z × X_dec) → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ M : ℝ, ∀ p, ‖f m p‖ ≤ M)
    (hHK : HostKraLocalCriterion)
    (hLeib : LeibmanNilsequenceConvergence) :
    let T : Fin (k + 1) → (Z × X_dec) ≃ᵐ (Z × X_dec) := fun m =>
      (actZ.act (Multiplicative.ofAdd (v m))).prodCongr
        (gauss_dec.action.act (Multiplicative.ofAdd (v m)))
    let T_Z : Fin (k + 1) → Z ≃ᵐ Z := fun m => actZ.act (Multiplicative.ofAdd (v m))
    let g : Fin (k + 1) → Z → ℂ := fun m z => ∫ x, f m (z, x) ∂μ_dec
    ∀ᵐ p ∂(ν.prod μ_dec), ∀ w : ℤ → ℂ, IsNilsequence w →
      ∃ L : ℂ,
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq T f p) N) atTop (nhds L) ∧
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq T_Z g p.1) N) atTop (nhds L) := by
  intro T T_Z g
  -- Build the `CommutingMPS` structure on `Z × X_dec`.
  let sys : CommutingMPS (Z × X_dec) (ν.prod μ_dec) (k + 1) :=
    { T := T
      mp := fun m => (actZ.mp (Multiplicative.ofAdd (v m))).prod
        (gauss_dec.action.mp (Multiplicative.ofAdd (v m)))
      comm := fun i j => by
        ext ⟨z, x⟩
        · change actZ.act (Multiplicative.ofAdd (v i)) (actZ.act (Multiplicative.ofAdd (v j)) z) =
            actZ.act (Multiplicative.ofAdd (v j)) (actZ.act (Multiplicative.ofAdd (v i)) z)
          rw [← actZ.act_mul, ← actZ.act_mul, mul_comm]
        · change gauss_dec.action.act (Multiplicative.ofAdd (v i))
              (gauss_dec.action.act (Multiplicative.ofAdd (v j)) x) =
            gauss_dec.action.act (Multiplicative.ofAdd (v j))
              (gauss_dec.action.act (Multiplicative.ofAdd (v i)) x)
          rw [← gauss_dec.action.act_mul, ← gauss_dec.action.act_mul, mul_comm] }
  -- Measurability & boundedness of projected functions `g m`.
  have hg_meas : ∀ m, Measurable (g m) := fun m =>
    (hf_meas m).stronglyMeasurable.integral_prod_right'.measurable
  have hg_bdd : ∀ m, ∃ M : ℝ, ∀ z, ‖g m z‖ ≤ M := fun m => by
    rcases hf_bdd m with ⟨M, hM⟩
    refine ⟨max M 0, fun z => ?_⟩
    dsimp only [g]
    calc ‖∫ x, f m (z, x) ∂μ_dec‖ ≤ ∫ x, ‖f m (z, x)‖ ∂μ_dec := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, max M 0 ∂μ_dec :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun x => (hM (z, x)).trans (le_max_left _ _))
      _ = max M 0 := by simp
  let g_lift : Fin (k + 1) → (Z × X_dec) → ℂ := fun m p => g m p.1
  -- Step 1: By Theorem 5(a), each telescoping term `l : Fin (k + 1)` vanishes a.e. for all nilsequences `w`.
  let f_tel (l : Fin (k + 1)) (m : Fin (k + 1)) (p : Z × X_dec) : ℂ :=
    if m < l then g_lift m p else if m = l then f l p - g_lift l p else f m p
  have hae_tel : ∀ l : Fin (k + 1), ∀ᵐ p ∂(ν.prod μ_dec),
      ∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq T (f_tel l) p) N)
          atTop (nhds 0) := by
    intro l
    have hfl_meas : Measurable (fun p : Z × X_dec => f l p - g_lift l p) :=
      (hf_meas l).sub ((hg_meas l).comp measurable_fst)
    have hfl_bdd : ∃ M : ℝ, ∀ p, ‖f l p - g_lift l p‖ ≤ M := by
      rcases hf_bdd l with ⟨M₁, hM₁⟩
      rcases hg_bdd l with ⟨M₂, hM₂⟩
      exact ⟨M₁ + M₂, fun p => (norm_sub_le _ _).trans (add_le_add (hM₁ p) (hM₂ p.1))⟩
    have hres := (theorem5a_gaussian_reduction_untwisted hr gauss_dec hdecay actZ
      (MeasurePreserving.id (ν.prod μ_dec)) sys v l (fun _ _ => rfl) (hv0 l)
      (fun m hm hEq => hm (hv_inj hEq.symm))
      (fun p => f l p - g_lift l p) hfl_meas hfl_bdd
      (condExp_sub_fiberIntegral_eq_zero (hf_meas l) (hf_bdd l))
      (f_tel l)
      (fun m hm => by
        dsimp only [f_tel]
        by_cases hlt : m < l
        · simp only [hlt, ↓reduceIte]; exact (hg_meas m).comp measurable_fst
        · simp only [hlt, hm, ↓reduceIte]; exact hf_meas m)
      (fun m hm => by
        dsimp only [f_tel]
        by_cases hlt : m < l
        · simp only [hlt, ↓reduceIte]; rcases hg_bdd m with ⟨M, hM⟩; exact ⟨M, fun p => hM p.1⟩
        · simp only [hlt, hm, ↓reduceIte]; exact hf_bdd m)
      (fun p => by simp [f_tel]) hHK).1
    filter_upwards [hres] with p hp
    exact hp.2
  have hae_tel_all : ∀ᵐ p ∂(ν.prod μ_dec), ∀ l : Fin (k + 1), ∀ w : ℤ → ℂ, IsNilsequence w →
      Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq T (f_tel l) p) N)
        atTop (nhds 0) :=
    ae_all_iff.mpr hae_tel
  -- Step 2: By `purePointSpectrum_simultaneous_nilsequence_convergence`, the projected averages on `Z`
  -- converge a.e. simultaneously for all nilsequences `w`; lift this conull set to `Z × X_dec`.
  have hae_Z : ∀ᵐ z ∂ν, ∀ w : ℤ → ℂ, IsNilsequence w →
      ∃ L : ℂ, Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq T_Z g z) N)
        atTop (nhds L) :=
    purePointSpectrum_simultaneous_nilsequence_convergence hPPS v g hg_meas hg_bdd hLeib
  have hae_Z_prod : ∀ᵐ p ∂(ν.prod μ_dec), ∀ w : ℤ → ℂ, IsNilsequence w →
      ∃ L : ℂ, Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq T_Z g p.1) N)
        atTop (nhds L) :=
    Measure.quasiMeasurePreserving_fst.ae hae_Z
  -- Step 3: Combine on the single conull set!
  have hzpow_fst : ∀ (m : Fin (k + 1)) (n : ℤ) (p : Z × X_dec),
      (zpowMap (T m) n p).1 = zpowMap (T_Z m) n p.1 := by
    intro m n p
    have hnat : ∀ (k' : ℕ) (q : Z × X_dec), ((T m).toEquiv ^ k' <| q).1 = ((T_Z m).toEquiv ^ k') q.1 := by
      intro k'
      induction k' with
      | zero => intro q; rfl
      | succ k' ih =>
        intro q
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        change T_Z m (((T m).toEquiv ^ k' <| q).1) = T_Z m (((T_Z m).toEquiv ^ k') q.1)
        rw [ih]
    have hinv_nat : ∀ (k' : ℕ) (q : Z × X_dec),
        (((T m).symm.toEquiv ^ k') q).1 = ((T_Z m).symm.toEquiv ^ k') q.1 := by
      intro k'
      induction k' with
      | zero => intro q; rfl
      | succ k' ih =>
        intro q
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        change (T_Z m).symm ((((T m).symm.toEquiv ^ k') q).1) =
          (T_Z m).symm (((T_Z m).symm.toEquiv ^ k') q.1)
        rw [ih]
    unfold zpowMap
    cases n with
    | ofNat k' => exact hnat k' p
    | negSucc k' =>
      change (((T m).toEquiv ^ (k' + 1))⁻¹ p).1 = ((T_Z m).toEquiv ^ (k' + 1))⁻¹ p.1
      rw [← inv_pow, ← inv_pow]
      exact hinv_nat (k' + 1) p
  filter_upwards [hae_tel_all, hae_Z_prod] with p hp_tel hp_Z
  intro w hw
  obtain ⟨L, hL⟩ := hp_Z w hw
  refine ⟨L, ?_, hL⟩
  have hdiff_zero : Tendsto (fun N : ℕ =>
      ∑ l : Fin (k + 1), multAvg (fun n => w (n : ℤ)) (prodSeq T (f_tel l) p) N)
      atTop (nhds 0) := by
    simpa using tendsto_finset_sum_nhds Finset.univ fun l _ => hp_tel l w hw
  have hadd := hL.add hdiff_zero
  rw [add_zero] at hadd
  refine hadd.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  have hN0 : N ≠ 0 := by omega
  simp only [multAvg, hN0, ↓reduceIte]
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  rw [← Finset.mul_sum, ← mul_add]
  congr 1
  simp only [prodSeq, hn1, ↓reduceIte]
  have hgl_eq : (∏ m : Fin (k + 1), g m (zpowMap (T_Z m) (n : ℤ) p.1)) =
      ∏ m : Fin (k + 1), g_lift m (zpowMap (T m) (n : ℤ) p) :=
    Finset.prod_congr rfl fun m _ => by simp only [g_lift, hzpow_fst]
  have htel_eq :
      (∑ l : Fin (k + 1), ∏ m : Fin (k + 1), f_tel l m (zpowMap (T m) (n : ℤ) p)) =
      (∏ m : Fin (k + 1), f m (zpowMap (T m) (n : ℤ) p)) -
        (∏ m : Fin (k + 1), g_lift m (zpowMap (T m) (n : ℤ) p)) := by
    rw [fin_prod_sub_prod_telescope]
    refine Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun m _ => ?_
    dsimp only [f_tel]
    split_ifs with hlt heq
    · rfl
    · subst heq; rfl
    · rfl
  rw [hgl_eq, htel_eq]
  ring

/-- **Theorem 5(b) instantiated directly for an atomic Gaussian factor `X_{σ_at}`:**
combines `stationaryGaussian_hasPurePointSpectrum_of_atomic` with `theorem5b_mixed_gaussian_convergence`. -/
theorem theorem5b_mixed_atomic_gaussian_convergence
    {k r : ℕ} (hr : 1 ≤ r)
    {X_at X_dec : Type*} [MeasurableSpace X_at] [MeasurableSpace X_dec]
    {μ_at : Measure X_at} [IsProbabilityMeasure μ_at]
    {μ_dec : Measure X_dec} [IsProbabilityMeasure μ_dec]
    {σ_at σ_dec : Measure (Torus r)} [IsFiniteMeasure σ_at] {C₀ α : ℝ}
    (hσ_at : ∃ A : Set (Torus r), A.Countable ∧ σ_at Aᶜ = 0)
    (gauss_at : StationaryGaussianAction r X_at μ_at σ_at)
    (gauss_dec : StationaryGaussianAction r X_dec μ_dec σ_dec)
    (hdecay : HasLogSpectralDecay σ_dec C₀ α)
    (v : Fin (k + 1) → Fin r → ℤ)
    (hv0 : ∀ m : Fin (k + 1), v m ≠ 0)
    (hv_inj : Function.Injective v)
    (f : Fin (k + 1) → (X_at × X_dec) → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ M : ℝ, ∀ p, ‖f m p‖ ≤ M)
    (hHK : HostKraLocalCriterion)
    (hLeib : LeibmanNilsequenceConvergence) :
    let T : Fin (k + 1) → (X_at × X_dec) ≃ᵐ (X_at × X_dec) := fun m =>
      (gauss_at.action.act (Multiplicative.ofAdd (v m))).prodCongr
        (gauss_dec.action.act (Multiplicative.ofAdd (v m)))
    let T_at : Fin (k + 1) → X_at ≃ᵐ X_at := fun m =>
      gauss_at.action.act (Multiplicative.ofAdd (v m))
    let g : Fin (k + 1) → X_at → ℂ := fun m z => ∫ x, f m (z, x) ∂μ_dec
    ∀ᵐ p ∂(μ_at.prod μ_dec), ∀ w : ℤ → ℂ, IsNilsequence w →
      ∃ L : ℂ,
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq T f p) N) atTop (nhds L) ∧
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq T_at g p.1) N) atTop (nhds L) :=
  theorem5b_mixed_gaussian_convergence hr gauss_at.action
    (stationaryGaussian_hasPurePointSpectrum_of_atomic hσ_at gauss_at)
    gauss_dec hdecay v hv0 hv_inj f hf_meas hf_bdd hHK hLeib

/-- **Theorem 5(b) Riesz-product separation witness:**
for every `0 < α < 1 / 2` and every `d : ℕ` (dimension `r = d + 1 ≥ 1`), the explicit Riesz
product spectral measure `σ_dec = rieszProductMeasure α hα0 (d + 1)` on `Torus (d + 1)` satisfies:
1. `σ_dec ⟂ₘ volume` (purely singular with respect to normalized Haar measure on `𝕋^{d+1}`),
   symmetry `σ_dec.map Neg.neg = σ_dec`, and logarithmic Fourier decay
   `HasLogSpectralDecay σ_dec (max 1 ((2 * Real.log 3) ^ α)) α`;
2. `G := mkStationaryGaussianAction (rieszProductMeasure_map_neg α hα0 (d + 1))` is a genuine
   stationary Gaussian `ℤ^{d+1}`-action with `dynEntropyZr G.action P = 0` for EVERY finite
   measurable partition `P`;
3. For `r = 1`, `G₁ := mkStationaryGaussianAction (rieszProductMeasure_map_neg α hα0 1)` has
   zero directional entropy `dirEntropy1D G₁.action v P = 0` for every nonzero `v : Fin 1 → ℤ`
   and full finite-partition half-space tail modulo null sets for every finite measurable partition
   `P` and every nonzero homomorphism `φ : GroupHomZ (Multiplicative (Fin 1 → ℤ))`. -/
theorem theorem5b_riesz_separation_witness {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (d : ℕ) :
    let σ_dec := rieszProductMeasure α hα0 (d + 1)
    let G := mkStationaryGaussianAction (rieszProductMeasure_map_neg α hα0 (d + 1))
    let G₁ := mkStationaryGaussianAction (rieszProductMeasure_map_neg α hα0 1)
    (σ_dec ⟂ₘ volume) ∧
    (σ_dec.map Neg.neg = σ_dec) ∧
    HasLogSpectralDecay σ_dec (max 1 ((2 * Real.log 3) ^ α)) α ∧
    (∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
        (P : ((Fin (d + 1) → ℤ) → ℝ) → ι), Measurable P → dynEntropyZr G.action P = 0) ∧
    (∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
        (P : ((Fin 1 → ℤ) → ℝ) → ι), Measurable P →
        (∀ v : Fin 1 → ℤ, v ≠ 0 → dirEntropy1D G₁.action v P = 0) ∧
        (∀ (φ : GroupHomZ (Multiplicative (Fin 1 → ℤ))), (∃ g, φ g ≠ 0) →
          ∀ A : Set ((Fin 1 → ℤ) → ℝ),
            MeasurableSet[⨆ g : Multiplicative (Fin 1 → ℤ),
              MeasurableSpace.comap (fun x => P (G₁.action.act g x)) inferInstance] A →
            ∃ B : Set ((Fin 1 → ℤ) → ℝ),
              MeasurableSet[halfSpaceTail G₁.action φ P] B ∧
              (stationaryGaussianMeasure (rieszProductMeasure_map_neg α hα0 1)) (symmDiff A B) = 0)) := by
  refine ⟨rieszProductMeasure_mutuallySingular_volume hα0 hα1 (Nat.succ_pos d),
    rieszProductMeasure_map_neg α hα0 (d + 1),
    rieszProductMeasure_hasLogSpectralDecay hα0 (d + 1),
    fun ι _ _ _ P hP => dynEntropyZr_eq_zero_of_riesz hα0 hα1
      (mkStationaryGaussianAction (rieszProductMeasure_map_neg α hα0 (d + 1))) hP,
    fun ι _ _ _ P hP => ⟨fun v hv =>
      dirEntropy1D_eq_zero_of_dynEntropyZr_eq_zero _ hP
        (dynEntropyZr_eq_zero_of_riesz hα0 hα1
          (mkStationaryGaussianAction (rieszProductMeasure_map_neg α hα0 1)) hP) hv,
      fun φ hφ => halfSpaceTail_full_mod_null_of_riesz_1D hα0 hα1
        (mkStationaryGaussianAction (rieszProductMeasure_map_neg α hα0 1)) hP φ hφ⟩⟩

end BoxGowers
