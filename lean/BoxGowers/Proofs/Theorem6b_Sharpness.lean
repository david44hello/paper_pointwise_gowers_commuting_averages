/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.ZeroOne

/-!
# BoxGowers.Proofs.Theorem6b_Sharpness — Sharpness of `l`-transversality (Theorem 6(b))

Constructs the explicit counterexample of Theorem 6(b) (`thm:mixing`(b)):
- `X = (ℤ → Bool) × (ℤ → Bool)` with product of fair Bernoulli product measures;
- commuting `ℤ^2`-action `T₁ = S × id`, `T₂ = id × Q`, `T₃ = S × Q`;
- homomorphism `φ(a, b) = b`, showing `¬IsLTransverse ![T₁, T₂, T₃] 2 φ` (fails only at index `1`);
- full `ℤ^2`-covariant `φ`-filtration `F_m = B(X₁) ∨ σ((x₂)_n : n ≤ m)` with tail
  `F_{-∞} = B(X₁)` (modulo null sets, via Kolmogorov's 0-1 law);
- functions `f₁(x₁, x₂) = sign (x₁ 0)`, `f₂(x₁, x₂) = sign (x₂ 0)`,
  `f₃(x₁, x₂) = sign (x₁ 0) * sign (x₂ 0)` satisfying:
  1. `μ[f₃ | F_{-∞}] =ᵐ[μ] 0`,
  2. `μ[f₃ | pinskerFactor (T₃ action)] =ᵐ[μ] 0` (by a direct self-contained proof that the
     one-dimensional Bernoulli shift `T₃` has trivial Pinsker factor), and
  3. `∀ n : ℤ, ∀ x : X, f₁ (T₁^n x) * f₂ (T₂^n x) * f₃ (T₃^n x) = 1`.
-/

@[expose] public section

open scoped BigOperators ENNReal symmDiff
open MeasureTheory ProbabilityTheory Filter Topology

set_option warn.classDefReducibility false

namespace BoxGowers

/-! ### 1. Probability space, fair Bernoulli measure, and commuting `ℤ^2`-action -/

/-- One-dimensional two-sided Bernoulli shift space `{false, true}^ℤ`. -/
abbrev ShiftSpace := ℤ → Bool

/-- Product space `X = X₁ × X₂ = Bool^ℤ × Bool^ℤ` for Theorem 6(b). -/
abbrev SharpnessSpace := ShiftSpace × ShiftSpace

/-- Fair Bernoulli probability measure on `Bool` (`1/2` on `true`, `1/2` on `false`). -/
noncomputable def boolUnif : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.count

lemma boolUnif_singleton (b : Bool) : boolUnif {b} = (2⁻¹ : ℝ≥0∞) := by
  simp [boolUnif]

lemma boolUnif_univ : boolUnif Set.univ = 1 := by
  have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by
    ext b; cases b <;> simp
  rw [huniv, measure_union (by simp) (measurableSet_singleton _),
    boolUnif_singleton, boolUnif_singleton]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

instance instIsProbabilityMeasureBoolUnif : IsProbabilityMeasure boolUnif :=
  ⟨boolUnif_univ⟩

/-- Fair Bernoulli product measure `m^{\otimes ℤ}` on `ShiftSpace = ℤ → Bool`. -/
noncomputable def sharpnessBernoulliMeasure : Measure ShiftSpace :=
  Measure.infinitePi (fun _ : ℤ => boolUnif)

instance instIsProbabilityMeasureBernoulli : IsProbabilityMeasure sharpnessBernoulliMeasure := by
  unfold sharpnessBernoulliMeasure
  infer_instance

/-- Product measure `μ = m^{\otimes ℤ} × m^{\otimes ℤ}` on `SharpnessSpace`. -/
noncomputable def sharpnessMeasure : Measure SharpnessSpace :=
  sharpnessBernoulliMeasure.prod sharpnessBernoulliMeasure

instance instIsProbabilityMeasureSharpness : IsProbabilityMeasure sharpnessMeasure := by
  unfold sharpnessMeasure
  infer_instance

/-- Coordinate shift `(σ^k x)_n = x_{n + k}` as a measurable equivalence of `ShiftSpace`. -/
def shiftZPowEquiv (k : ℤ) : ShiftSpace ≃ᵐ ShiftSpace where
  toFun x n := x (n + k)
  invFun x n := x (n - k)
  left_inv x := by funext n; simp
  right_inv x := by funext n; simp
  measurable_toFun := measurable_pi_iff.mpr fun n => measurable_pi_apply (n + k)
  measurable_invFun := measurable_pi_iff.mpr fun n => measurable_pi_apply (n - k)

/-- Left shift `S = σ^1` on `ShiftSpace`. -/
def shiftMeasEquiv : ShiftSpace ≃ᵐ ShiftSpace :=
  shiftZPowEquiv 1

lemma shiftZPowEquiv_apply (k : ℤ) (x : ShiftSpace) (n : ℤ) :
    shiftZPowEquiv k x n = x (n + k) := rfl

lemma measurePreserving_shiftZPowEquiv (k : ℤ) :
    MeasurePreserving (shiftZPowEquiv k) sharpnessBernoulliMeasure sharpnessBernoulliMeasure := by
  have heq : (shiftZPowEquiv k : ShiftSpace → ShiftSpace) =
      MeasurableEquiv.piCongrLeft (fun _ : ℤ => Bool) (Equiv.subRight k) := by
    funext x n
    simp [shiftZPowEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.subRight]
  refine ⟨(shiftZPowEquiv k).measurable, ?_⟩
  rw [heq]
  exact Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ => boolUnif) (Equiv.subRight k)

/-- `T₁ = S × id` on `SharpnessSpace`. -/
def sharpnessT1 : SharpnessSpace ≃ᵐ SharpnessSpace :=
  shiftMeasEquiv.prodCongr (MeasurableEquiv.refl ShiftSpace)

/-- `T₂ = id × Q` on `SharpnessSpace`. -/
def sharpnessT2 : SharpnessSpace ≃ᵐ SharpnessSpace :=
  (MeasurableEquiv.refl ShiftSpace).prodCongr shiftMeasEquiv

/-- `T₃ = S × Q` on `SharpnessSpace`. -/
def sharpnessT3 : SharpnessSpace ≃ᵐ SharpnessSpace :=
  shiftMeasEquiv.prodCongr shiftMeasEquiv

/-- Action of `v ∈ ℤ^2` on `SharpnessSpace`: `(x₁, x₂) ↦ (S^{v_0} x₁, Q^{v_1} x₂)`. -/
def sharpnessActEquiv (v : Fin 2 → ℤ) : SharpnessSpace ≃ᵐ SharpnessSpace :=
  (shiftZPowEquiv (v 0)).prodCongr (shiftZPowEquiv (v 1))

lemma sharpnessActEquiv_apply (v : Fin 2 → ℤ) (x : SharpnessSpace) :
    sharpnessActEquiv v x = (fun n => x.1 (n + v 0), fun n => x.2 (n + v 1)) := rfl

/-- The commuting `ℤ^2`-action on `(SharpnessSpace, sharpnessMeasure)`. -/
noncomputable def sharpnessAction :
    AbelianMPS (Multiplicative (Fin 2 → ℤ)) SharpnessSpace sharpnessMeasure where
  act g := sharpnessActEquiv (Multiplicative.toAdd g)
  act_one x := by
    apply Prod.ext
    · funext n; change x.1 (n + 0) = x.1 n; simp
    · funext n; change x.2 (n + 0) = x.2 n; simp
  act_mul g h x := by
    apply Prod.ext
    · funext n
      change x.1 (n + ((Multiplicative.toAdd g) 0 + (Multiplicative.toAdd h) 0)) =
        x.1 (n + (Multiplicative.toAdd g) 0 + (Multiplicative.toAdd h) 0)
      rw [add_assoc]
    · funext n
      change x.2 (n + ((Multiplicative.toAdd g) 1 + (Multiplicative.toAdd h) 1)) =
        x.2 (n + (Multiplicative.toAdd g) 1 + (Multiplicative.toAdd h) 1)
      rw [add_assoc]
  mp g :=
    (measurePreserving_shiftZPowEquiv _).prod (measurePreserving_shiftZPowEquiv _)

/-- The commuting 3-tuple `(T₁, T₂, T₃)` as a `CommutingMPS`. -/
noncomputable def sharpnessCommutingMPS : CommutingMPS SharpnessSpace sharpnessMeasure 3 where
  T := ![sharpnessT1, sharpnessT2, sharpnessT3]
  mp i := by
    fin_cases i
    · exact (measurePreserving_shiftZPowEquiv 1).prod (MeasurePreserving.id _)
    · exact (MeasurePreserving.id _).prod (measurePreserving_shiftZPowEquiv 1)
    · exact (measurePreserving_shiftZPowEquiv 1).prod (measurePreserving_shiftZPowEquiv 1)
  comm i j := by
    ext ⟨x₁, x₂⟩ <;> (fin_cases i <;> fin_cases j <;> rfl)

/-- The one-dimensional `ℤ`-action generated by `T₃ = S × Q`. -/
noncomputable def sharpnessT3Action :
    AbelianMPS (Multiplicative ℤ) SharpnessSpace sharpnessMeasure where
  act g := (shiftZPowEquiv (Multiplicative.toAdd g)).prodCongr
    (shiftZPowEquiv (Multiplicative.toAdd g))
  act_one x := by
    apply Prod.ext
    · funext n; change x.1 (n + 0) = x.1 n; simp
    · funext n; change x.2 (n + 0) = x.2 n; simp
  act_mul g h x := by
    apply Prod.ext
    · funext n
      change x.1 (n + (Multiplicative.toAdd g + Multiplicative.toAdd h)) =
        x.1 (n + Multiplicative.toAdd g + Multiplicative.toAdd h)
      rw [add_assoc]
    · funext n
      change x.2 (n + (Multiplicative.toAdd g + Multiplicative.toAdd h)) =
        x.2 (n + Multiplicative.toAdd g + Multiplicative.toAdd h)
      rw [add_assoc]
  mp g :=
    (measurePreserving_shiftZPowEquiv _).prod (measurePreserving_shiftZPowEquiv _)

lemma zpowMap_sharpnessT1 (n : ℤ) (x : SharpnessSpace) :
    zpowMap sharpnessT1 n x = (fun k => x.1 (k + n), x.2) := by
  unfold zpowMap
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, ih]
    apply Prod.ext
    · funext k
      change x.1 (k + 1 + (m : ℤ)) = x.1 (k + (1 + (m : ℤ)))
      rw [add_assoc]
    · rfl
  | pred m ih =>
    have hsub : -(m : ℤ) - 1 = (-1 : ℤ) + (-(m : ℤ)) := by ring
    rw [hsub, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    apply Prod.ext
    · funext k
      change x.1 (k - 1 + -(m : ℤ)) = x.1 (k + ((-1 : ℤ) + -(m : ℤ)))
      rw [sub_eq_add_neg, add_assoc]
    · rfl

lemma zpowMap_sharpnessT2 (n : ℤ) (x : SharpnessSpace) :
    zpowMap sharpnessT2 n x = (x.1, fun k => x.2 (k + n)) := by
  unfold zpowMap
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, ih]
    apply Prod.ext
    · rfl
    · funext k
      change x.2 (k + 1 + (m : ℤ)) = x.2 (k + (1 + (m : ℤ)))
      rw [add_assoc]
  | pred m ih =>
    have hsub : -(m : ℤ) - 1 = (-1 : ℤ) + (-(m : ℤ)) := by ring
    rw [hsub, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    apply Prod.ext
    · rfl
    · funext k
      change x.2 (k - 1 + -(m : ℤ)) = x.2 (k + ((-1 : ℤ) + -(m : ℤ)))
      rw [sub_eq_add_neg, add_assoc]

lemma zpowMap_sharpnessT3 (n : ℤ) (x : SharpnessSpace) :
    zpowMap sharpnessT3 n x = (fun k => x.1 (k + n), fun k => x.2 (k + n)) := by
  unfold zpowMap
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, ih]
    apply Prod.ext
    · funext k
      change x.1 (k + 1 + (m : ℤ)) = x.1 (k + (1 + (m : ℤ)))
      rw [add_assoc]
    · funext k
      change x.2 (k + 1 + (m : ℤ)) = x.2 (k + (1 + (m : ℤ)))
      rw [add_assoc]
  | pred m ih =>
    have hsub : -(m : ℤ) - 1 = (-1 : ℤ) + (-(m : ℤ)) := by ring
    rw [hsub, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    apply Prod.ext
    · funext k
      change x.1 (k - 1 + -(m : ℤ)) = x.1 (k + ((-1 : ℤ) + -(m : ℤ)))
      rw [sub_eq_add_neg, add_assoc]
    · funext k
      change x.2 (k - 1 + -(m : ℤ)) = x.2 (k + ((-1 : ℤ) + -(m : ℤ)))
      rw [sub_eq_add_neg, add_assoc]

/-! ### 2. Homomorphism `φ(a, b) = b` and single-index failure of `l`-transversality -/

/-- The group homomorphism `φ : ℤ^2 → ℤ`, `φ(a, b) = b`. -/
def sharpnessPhi : GroupHomZ (Multiplicative (Fin 2 → ℤ)) where
  toFun g := (Multiplicative.toAdd g) 1
  map_mul' g h := by simp

/-- Generators `T₁ = (1, 0)`, `T₂ = (0, 1)`, `T₃ = (1, 1)` in `Multiplicative (Fin 2 → ℤ)`. -/
def sharpnessGens : Fin 3 → Multiplicative (Fin 2 → ℤ) :=
  ![Multiplicative.ofAdd ![1, 0],
    Multiplicative.ofAdd ![0, 1],
    Multiplicative.ofAdd ![1, 1]]

/-- `φ(T₁) = 0`, `φ(T₂) = 1`, `φ(T₃) = 1`. -/
lemma sharpnessPhi_gens :
    sharpnessPhi (sharpnessGens 0) = 0 ∧
    sharpnessPhi (sharpnessGens 1) = 1 ∧
    sharpnessPhi (sharpnessGens 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- `l`-transversality at slot `l = 2` (i.e. `T₃`) fails for `φ`, and fails solely at index `1`. -/
theorem sharpness_not_isLTransverse :
    ¬ IsLTransverse sharpnessGens 2 sharpnessPhi := by
  intro h
  have h1 := h.2 1 (by decide)
  exact h1 rfl

theorem sharpness_transverse_except_index_one :
    sharpnessPhi (sharpnessGens 2) ≠ 0 ∧
    sharpnessPhi (sharpnessGens 2) ≠ sharpnessPhi (sharpnessGens 0) ∧
    sharpnessPhi (sharpnessGens 2) = sharpnessPhi (sharpnessGens 1) := by
  refine ⟨by decide, by decide, rfl⟩

/-! ### 3. Full covariant `φ`-filtration and Kolmogorov 0-1 tail `F_{-∞} = B(X₁)` -/

/-- The filtration σ-algebra `F_m = B(X₁) ∨ σ((x₂)_n : n ≤ m)` on `SharpnessSpace`. -/
def sharpnessF (m : ℤ) : MeasurableSpace SharpnessSpace :=
  MeasurableSpace.comap Prod.fst inferInstance ⊔
    ⨆ (n : ℤ) (_ : n ≤ m), MeasurableSpace.comap (fun x : SharpnessSpace => x.2 n) inferInstance

lemma sharpnessF_le (m : ℤ) : sharpnessF m ≤ (inferInstance : MeasurableSpace SharpnessSpace) := by
  refine sup_le ?_ (iSup₂_le fun n _ => ?_)
  · exact measurable_fst.comap_le
  · exact ((measurable_pi_apply n).comp measurable_snd).comap_le

lemma sharpnessF_mono : Monotone sharpnessF := by
  intro m₁ m₂ h
  refine sup_le_sup_left ?_ _
  refine iSup₂_le fun n hn => ?_
  exact le_iSup₂_of_le n (hn.trans h) le_rfl

lemma comap_shiftZPow_eq (k : ℤ) :
    MeasurableSpace.comap (shiftZPowEquiv k) inferInstance =
      (inferInstance : MeasurableSpace ShiftSpace) := by
  apply le_antisymm
  · exact (shiftZPowEquiv k).measurable.comap_le
  · intro s hs
    refine ⟨(shiftZPowEquiv k).symm ⁻¹' s, (shiftZPowEquiv k).measurable_invFun hs, ?_⟩
    ext x; simp

lemma sharpnessF_covariant (g : Multiplicative (Fin 2 → ℤ)) (m : ℤ) :
    MeasurableSpace.comap (sharpnessAction.act g) (sharpnessF m) =
      sharpnessF (m + sharpnessPhi g) := by
  set v := Multiplicative.toAdd g
  have h1 : MeasurableSpace.comap (sharpnessAction.act g)
      (MeasurableSpace.comap Prod.fst inferInstance) =
      MeasurableSpace.comap Prod.fst inferInstance := by
    rw [MeasurableSpace.comap_comp]
    have hcomp : Prod.fst ∘ sharpnessAction.act g = shiftZPowEquiv (v 0) ∘ Prod.fst := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp, comap_shiftZPow_eq]
  have h2 : MeasurableSpace.comap (sharpnessAction.act g)
      (⨆ (n : ℤ) (_ : n ≤ m),
        MeasurableSpace.comap (fun x : SharpnessSpace => x.2 n) inferInstance) =
      ⨆ (k : ℤ) (_ : k ≤ m + v 1),
        MeasurableSpace.comap (fun x : SharpnessSpace => x.2 k) inferInstance := by
    rw [MeasurableSpace.comap_iSup]
    apply le_antisymm
    · refine iSup_le fun n => ?_
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun hn => ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup₂_of_le (n + v 1) (by omega) le_rfl
    · refine iSup₂_le fun k hk => ?_
      refine le_iSup_of_le (k - v 1) ?_
      rw [MeasurableSpace.comap_iSup]
      refine le_iSup_of_le (by omega : k - v 1 ≤ m) ?_
      rw [MeasurableSpace.comap_comp]
      have hfun : (fun x : SharpnessSpace => x.2 (k - v 1)) ∘ (sharpnessAction.act g) =
          (fun x : SharpnessSpace => x.2 k) := by
        funext x
        change x.2 (k - v 1 + v 1) = x.2 k
        rw [sub_add_cancel]
      rw [hfun]
  unfold sharpnessF
  rw [MeasurableSpace.comap_sup, h1, h2]
  rfl

/-- The full `ℤ^2`-covariant `φ`-filtration `(F_m)_{m ∈ ℤ}` on `SharpnessSpace`. -/
noncomputable def sharpnessFiltration :
    CovariantFiltration sharpnessAction sharpnessPhi where
  F := sharpnessF
  F_le := sharpnessF_le
  mono := sharpnessF_mono
  covariant := sharpnessF_covariant

/-- The filtration is full: `F_∞ = B(X₁ × X₂)`. -/
theorem sharpnessFiltration_join_eq_top :
    sharpnessFiltration.join = (inferInstance : MeasurableSpace SharpnessSpace) := by
  unfold CovariantFiltration.join sharpnessFiltration
  dsimp only
  apply le_antisymm
  · exact iSup_le sharpnessF_le
  · have hprod : (inferInstance : MeasurableSpace SharpnessSpace) =
        MeasurableSpace.comap Prod.fst inferInstance ⊔
          MeasurableSpace.comap Prod.snd inferInstance := rfl
    rw [hprod]
    refine sup_le ?_ ?_
    · exact le_iSup_of_le (0 : ℤ) le_sup_left
    · have hpi : (inferInstance : MeasurableSpace ShiftSpace) =
          ⨆ n : ℤ, MeasurableSpace.comap (fun y : ShiftSpace => y n) inferInstance := rfl
      rw [hpi, MeasurableSpace.comap_iSup]
      refine iSup_le fun n => ?_
      rw [MeasurableSpace.comap_comp]
      have hle_n : MeasurableSpace.comap (fun x : SharpnessSpace => x.2 n) inferInstance ≤
          sharpnessF n := by
        unfold sharpnessF
        exact le_trans
          (le_iSup₂_of_le (f := fun k (_ : k ≤ n) =>
            MeasurableSpace.comap (fun x : SharpnessSpace => x.2 k) inferInstance)
            n le_rfl le_rfl)
          le_sup_right
      exact le_iSup_of_le n hle_n

/-- Slice measurability: for any fixed `x₁`, the `x₁`-slice of an `F_{-∞}`-measurable set lies
in the `atBot` tail σ-algebra of the coordinate process on `X₂`. -/
lemma slice_measurableSet_limsup_atBot (x₁ : ShiftSpace) {s : Set SharpnessSpace}
    (hs : MeasurableSet[sharpnessFiltration.tail] s) :
    MeasurableSet[limsup (fun n : ℤ =>
      MeasurableSpace.comap (fun y : ShiftSpace => y n) inferInstance) atBot]
      (Prod.mk x₁ ⁻¹' s) := by
  set t : ℤ → MeasurableSpace ShiftSpace :=
    fun n => MeasurableSpace.comap (fun y : ShiftSpace => y n) inferInstance
  have hlimsup : limsup t atBot = ⨅ m : ℤ, ⨆ n ≤ m, t n := by
    rw [Filter.limsup_eq]
    apply le_antisymm
    · refine le_iInf fun m => ?_
      exact sInf_le (Filter.eventually_atBot.mpr ⟨m, fun n hn => le_iSup₂_of_le n hn le_rfl⟩)
    · refine le_sInf fun a ha => ?_
      change ∀ᶠ n : ℤ in atBot, t n ≤ a at ha
      rw [Filter.eventually_atBot] at ha
      obtain ⟨m, hm⟩ := ha
      exact iInf_le_of_le m (iSup₂_le fun n hn => hm n hn)
  rw [hlimsup]
  refine MeasurableSpace.measurableSet_iInf.mpr fun m => ?_
  have hsm : MeasurableSet[sharpnessF m] s :=
    (iInf_le sharpnessF m) s hs
  have hcomap : MeasurableSpace.comap (Prod.mk x₁) (sharpnessF m) ≤ ⨆ n ≤ m, t n := by
    unfold sharpnessF
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    refine sup_le ?_ ?_
    · have hconst : Prod.fst ∘ Prod.mk x₁ = fun _ : ShiftSpace => x₁ := rfl
      rw [hconst, MeasurableSpace.comap_const]
      exact bot_le
    · rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun n => ?_
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun hn => ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup₂_of_le n hn le_rfl
  exact hcomap _ ⟨s, hsm, rfl⟩

/-- By Kolmogorov's 0-1 law, every `x₁`-slice of an `F_{-∞}`-measurable set has measure `0` or `1`. -/
lemma bernoulliMeasure_slice_zero_or_one (x₁ : ShiftSpace) {s : Set SharpnessSpace}
    (hs : MeasurableSet[sharpnessFiltration.tail] s) :
    sharpnessBernoulliMeasure (Prod.mk x₁ ⁻¹' s) = 0 ∨ sharpnessBernoulliMeasure (Prod.mk x₁ ⁻¹' s) = 1 := by
  have hind : iIndep (fun n : ℤ =>
      MeasurableSpace.comap (fun y : ShiftSpace => y n) inferInstance) sharpnessBernoulliMeasure :=
    iIndepFun_infinitePi (fun _ : ℤ => measurable_id)
  exact measure_zero_or_one_of_measurableSet_limsup_atBot
    (fun n => (measurable_pi_apply n).comap_le)
    hind
    (slice_measurableSet_limsup_atBot x₁ hs)

/-- The tail σ-algebra `F_{-∞}` equals `B(X₁)` modulo `sharpnessMeasure`-null sets. -/
theorem sharpnessFiltration_tail_eq_fst_ae {s : Set SharpnessSpace}
    (hs : MeasurableSet[sharpnessFiltration.tail] s) :
    ∃ A : Set ShiftSpace, MeasurableSet A ∧ s =ᵐ[sharpnessMeasure] Prod.fst ⁻¹' A := by
  have hs_meas : MeasurableSet s :=
    (le_trans (iInf_le sharpnessF 0) (sharpnessF_le 0)) s hs
  let A : Set ShiftSpace := {x₁ : ShiftSpace | sharpnessBernoulliMeasure (Prod.mk x₁ ⁻¹' s) = 1}
  have hA : MeasurableSet A :=
    (measurable_measure_prodMk_left hs_meas) (measurableSet_singleton 1)
  refine ⟨A, hA, ?_⟩
  rw [MeasureTheory.ae_eq_set]
  have hdiff1 : sharpnessMeasure (s \ Prod.fst ⁻¹' A) = 0 := by
    rw [sharpnessMeasure, Measure.prod_apply (hs_meas.diff (measurable_fst hA))]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left
      (hs_meas.diff (measurable_fst hA)))).mpr ?_
    refine Filter.Eventually.of_forall fun x₁ => ?_
    change sharpnessBernoulliMeasure (Prod.mk x₁ ⁻¹' (s \ Prod.fst ⁻¹' A)) = 0
    have hpre : Prod.mk x₁ ⁻¹' (s \ Prod.fst ⁻¹' A) =
        if x₁ ∈ A then ∅ else Prod.mk x₁ ⁻¹' s := by
      ext x₂; by_cases hx : x₁ ∈ A <;> simp [hx]
    rw [hpre]
    split_ifs with hx
    · simp
    · rcases bernoulliMeasure_slice_zero_or_one x₁ hs with h0 | h1
      · exact h0
      · exact absurd h1 hx
  have hdiff2 : sharpnessMeasure (Prod.fst ⁻¹' A \ s) = 0 := by
    rw [sharpnessMeasure, Measure.prod_apply ((measurable_fst hA).diff hs_meas)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left
      ((measurable_fst hA).diff hs_meas))).mpr ?_
    refine Filter.Eventually.of_forall fun x₁ => ?_
    change sharpnessBernoulliMeasure (Prod.mk x₁ ⁻¹' (Prod.fst ⁻¹' A \ s)) = 0
    have hpre : Prod.mk x₁ ⁻¹' (Prod.fst ⁻¹' A \ s) =
        if x₁ ∈ A then (Prod.mk x₁ ⁻¹' s)ᶜ else ∅ := by
      ext x₂; by_cases hx : x₁ ∈ A <;> simp [hx]
    rw [hpre]
    split_ifs with hx
    · rw [measure_compl (measurable_prodMk_left hs_meas) (measure_ne_top _ _), measure_univ, hx]
      simp
    · simp
  exact ⟨hdiff1, hdiff2⟩

/-! ### 4. The three sign functions and conditional expectation given `F_{-∞}` -/

/-- Sign map `Bool → ℂ`: `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℂ :=
  if b then 1 else -1

lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

lemma integral_boolSign : ∫ b : Bool, boolSign b ∂boolUnif = 0 := by
  rw [integral_fintype Integrable.of_finite]
  simp [boolUnif_singleton, boolSign, Measure.real]

lemma integral_eval_boolSign (k : ℤ) :
    ∫ x : ShiftSpace, boolSign (x k) ∂sharpnessBernoulliMeasure = 0 := by
  have hmp : MeasurePreserving (fun x : ShiftSpace => x k) sharpnessBernoulliMeasure boolUnif :=
    measurePreserving_eval_infinitePi (μ := fun _ : ℤ => boolUnif) k
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    (measurable_of_finite boolSign).aestronglyMeasurable, hmp.map_eq]
  exact integral_boolSign

/-- `f₁(x₁, x₂) = sign((x₁)_0)`. -/
def sharpnessF1 (x : SharpnessSpace) : ℂ :=
  boolSign (x.1 0)

/-- `f₂(x₁, x₂) = sign((x₂)_0)`. -/
def sharpnessF2 (x : SharpnessSpace) : ℂ :=
  boolSign (x.2 0)

/-- `f₃(x₁, x₂) = sign((x₁)_0) * sign((x₂)_0)`. -/
def sharpnessF3 (x : SharpnessSpace) : ℂ :=
  boolSign (x.1 0) * boolSign (x.2 0)

lemma measurable_sharpnessF1 : Measurable sharpnessF1 :=
  measurable_of_countable _ |>.comp ((measurable_pi_apply 0).comp measurable_fst)

lemma measurable_sharpnessF2 : Measurable sharpnessF2 :=
  measurable_of_countable _ |>.comp ((measurable_pi_apply 0).comp measurable_snd)

lemma measurable_sharpnessF3 : Measurable sharpnessF3 :=
  measurable_sharpnessF1.mul measurable_sharpnessF2

lemma integrable_sharpnessF3 : Integrable sharpnessF3 sharpnessMeasure := by
  refine Integrable.of_bound measurable_sharpnessF3.aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [sharpnessF3, norm_mul]
  cases x.1 0 <;> cases x.2 0 <;> simp [boolSign]

lemma integral_sharpnessF3 : ∫ x : SharpnessSpace, sharpnessF3 x ∂sharpnessMeasure = 0 := by
  change ∫ x : ShiftSpace × ShiftSpace, boolSign (x.1 0) * boolSign (x.2 0) ∂(sharpnessBernoulliMeasure.prod sharpnessBernoulliMeasure) = 0
  rw [integral_prod_mul (f := fun x₁ : ShiftSpace => boolSign (x₁ 0))
    (g := fun x₂ : ShiftSpace => boolSign (x₂ 0)), integral_eval_boolSign, mul_zero]

/-- Identical cancellation failure: `f₁(T₁^n x) f₂(T₂^n x) f₃(T₃^n x) = 1` for all `n, x`. -/
theorem sharpness_prod_eq_one (n : ℤ) (x : SharpnessSpace) :
    sharpnessF1 (zpowMap sharpnessT1 n x) *
      sharpnessF2 (zpowMap sharpnessT2 n x) *
      sharpnessF3 (zpowMap sharpnessT3 n x) = 1 := by
  rw [zpowMap_sharpnessT1, zpowMap_sharpnessT2, zpowMap_sharpnessT3]
  simp only [sharpnessF1, sharpnessF2, sharpnessF3, zero_add]
  calc
    boolSign (x.1 n) * boolSign (x.2 n) * (boolSign (x.1 n) * boolSign (x.2 n))
        = (boolSign (x.1 n) * boolSign (x.1 n)) * (boolSign (x.2 n) * boolSign (x.2 n)) := by
          ring
    _ = 1 * 1 := by rw [boolSign_mul_self, boolSign_mul_self]
    _ = 1 := mul_one 1

/-- Conditional expectation of `f₃` given the half-space tail `F_{-∞}` vanishes a.e. -/
theorem sharpness_condExp_tail_eq_zero :
    sharpnessMeasure[sharpnessF3 | sharpnessFiltration.tail] =ᵐ[sharpnessMeasure] 0 := by
  have hle : sharpnessFiltration.tail ≤ (inferInstance : MeasurableSpace SharpnessSpace) :=
    le_trans (iInf_le sharpnessF 0) (sharpnessF_le 0)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle integrable_sharpnessF3
    (fun _ _ _ => integrableOn_zero) ?_ stronglyMeasurable_zero.aestronglyMeasurable).symm
  intro s hs _
  obtain ⟨A, hA, hsA⟩ := sharpnessFiltration_tail_eq_fst_ae hs
  rw [integral_zero, setIntegral_congr_set hsA]
  have hset : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set ShiftSpace) := by
    ext ⟨x₁, x₂⟩; simp
  rw [hset]
  change (0 : ℂ) = ∫ x in A ×ˢ (Set.univ : Set ShiftSpace),
    boolSign (x.1 0) * boolSign (x.2 0) ∂(sharpnessBernoulliMeasure.prod sharpnessBernoulliMeasure)
  rw [setIntegral_prod_mul (f := fun x₁ : ShiftSpace => boolSign (x₁ 0))
    (g := fun x₂ : ShiftSpace => boolSign (x₂ 0)), setIntegral_univ, integral_eval_boolSign,
    mul_zero]

/-! ### 5. Self-contained information-theoretic proof that `pinskerFactor sharpnessT3Action` is trivial -/

section PinskerTriviality

/-- Finite-partition conditional entropy `H(B | A) = H(A, B) - H(A)`. -/
noncomputable def finCondEntropy {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) (B : X → β) (A : X → α) : ℝ :=
  shannonEntropy μ (fun x => (A x, B x)) - shannonEntropy μ A

private lemma measureReal_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Set X) :
    μ.real s ≤ 1 := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))

private lemma shannonEntropy_nonneg {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : X → α) :
    0 ≤ shannonEntropy μ A := by
  refine Finset.sum_nonneg fun i _ => ?_
  exact Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one μ _)

private lemma shannonEntropy_comp_equiv {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) (A : X → α) (e : α ≃ β) :
    shannonEntropy μ (e ∘ A) = shannonEntropy μ A := by
  unfold shannonEntropy
  refine Fintype.sum_equiv e.symm _ _ fun b => ?_
  congr 2
  ext x
  simp [Equiv.eq_symm_apply]

private lemma shannonEntropy_comp_mp {X Y α : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype α] {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT : MeasurePreserving T μ ν) {A : Y → α} (hA : ∀ a, MeasurableSet (A ⁻¹' {a})) :
    shannonEntropy μ (A ∘ T) = shannonEntropy ν A := by
  unfold shannonEntropy
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hpre : (A ∘ T) ⁻¹' {i} = T ⁻¹' (A ⁻¹' {i}) := rfl
  rw [hpre, Measure.real, Measure.real, hT.measure_preimage (hA i).nullMeasurableSet]

/-- Fundamental KL-divergence inequality for nonnegative finite matrices summing to `1`:
`H(p) ≤ H(p_row) + H(p_col)`, with equality iff `p i j = p_row i * p_col j` for all `i, j`. -/
private lemma kl_subadditivity_and_eq {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (hp : ∀ i j, 0 ≤ p i j) (hsum : ∑ i, ∑ j, p i j = 1) :
    (∑ i, ∑ j, Real.negMulLog (p i j) ≤
      ∑ i, Real.negMulLog (∑ j, p i j) + ∑ j, Real.negMulLog (∑ i, p i j)) ∧
    ((∑ i, ∑ j, Real.negMulLog (p i j) =
      ∑ i, Real.negMulLog (∑ j, p i j) + ∑ j, Real.negMulLog (∑ i, p i j)) →
      ∀ i j, p i j = (∑ j', p i j') * (∑ i', p i' j)) := by
  set r : α → ℝ := fun i => ∑ j, p i j
  set c : β → ℝ := fun j => ∑ i, p i j
  have hr : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun j _ => hp i j
  have hc : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg fun i _ => hp i j
  have hple_r : ∀ i j, p i j ≤ r i := fun i j =>
    Finset.single_le_sum (fun j' _ => hp i j') (Finset.mem_univ j)
  have hple_c : ∀ i j, p i j ≤ c j := fun i j =>
    Finset.single_le_sum (fun i' _ => hp i' j) (Finset.mem_univ i)
  have hterm : ∀ i j,
      Real.negMulLog (p i j) - (-(p i j * Real.log (r i)) + -(p i j * Real.log (c j))) ≤
        r i * c j - p i j := by
    intro i j
    by_cases h0 : p i j = 0
    · simp only [h0, Real.negMulLog_zero, zero_mul, neg_zero, add_zero, sub_zero]
      exact mul_nonneg (hr i) (hc j)
    · have hp_pos : 0 < p i j := lt_of_le_of_ne (hp i j) (Ne.symm h0)
      have hr_pos : 0 < r i := lt_of_lt_of_le hp_pos (hple_r i j)
      have hc_pos : 0 < c j := lt_of_lt_of_le hp_pos (hple_c i j)
      have hratio_pos : 0 < r i * c j / p i j :=
        div_pos (mul_pos hr_pos hc_pos) hp_pos
      have hlog : Real.log (r i * c j / p i j) ≤ r i * c j / p i j - 1 :=
        Real.log_le_sub_one_of_pos hratio_pos
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [Real.log_div (mul_pos hr_pos hc_pos).ne' hp_pos.ne',
        Real.log_mul hr_pos.ne' hc_pos.ne'] at hmul
      have hmul_rhs : p i j * (r i * c j / p i j - 1) = r i * c j - p i j := by
        field_simp [hp_pos.ne']
      rw [hmul_rhs] at hmul
      unfold Real.negMulLog
      linarith
  have hsum_r : ∑ i, ∑ j, -(p i j * Real.log (r i)) = ∑ i, Real.negMulLog (r i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.negMulLog, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
  have hsum_c : ∑ i, ∑ j, -(p i j * Real.log (c j)) = ∑ j, Real.negMulLog (c j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.negMulLog, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
  have hsum_rc : ∑ i, ∑ j, r i * c j = 1 := by
    calc ∑ i, ∑ j, r i * c j
        = (∑ i, r i) * (∑ j, c j) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 1 * 1 := by
          have h1 : ∑ i, r i = 1 := hsum
          have h2 : ∑ j, c j = 1 := by rw [Finset.sum_comm]; exact hsum
          rw [h1, h2]
      _ = 1 := mul_one 1
  have hineq :
      ∑ i, ∑ j, Real.negMulLog (p i j) -
        (∑ i, Real.negMulLog (r i) + ∑ j, Real.negMulLog (c j)) ≤ 0 := by
    calc ∑ i, ∑ j, Real.negMulLog (p i j) -
          (∑ i, Real.negMulLog (r i) + ∑ j, Real.negMulLog (c j))
        = ∑ i, ∑ j, (Real.negMulLog (p i j) -
            (-(p i j * Real.log (r i)) + -(p i j * Real.log (c j)))) := by
          rw [← hsum_r, ← hsum_c]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ ≤ ∑ i, ∑ j, (r i * c j - p i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (∑ i, ∑ j, r i * c j) - (∑ i, ∑ j, p i j) := by
          simp only [Finset.sum_sub_distrib]
      _ = 0 := by rw [hsum_rc, hsum, sub_self]
  refine ⟨by linarith, fun heq => ?_⟩
  have hdiff_zero :
      ∑ i, ∑ j, ((r i * c j - p i j) -
        (Real.negMulLog (p i j) -
          (-(p i j * Real.log (r i)) + -(p i j * Real.log (c j))))) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsum_rc, hsum, hsum_r, hsum_c]
    linarith
  have hnonneg : ∀ i ∈ (Finset.univ : Finset α), ∀ j ∈ (Finset.univ : Finset β),
      0 ≤ (r i * c j - p i j) -
        (Real.negMulLog (p i j) -
          (-(p i j * Real.log (r i)) + -(p i j * Real.log (c j)))) :=
    fun i _ j _ => sub_nonneg.mpr (hterm i j)
  have hall_eq : ∀ i j,
      Real.negMulLog (p i j) - (-(p i j * Real.log (r i)) + -(p i j * Real.log (c j))) =
        r i * c j - p i j := by
    intro i j
    have houter := Finset.sum_eq_zero_iff_of_nonneg
      (fun i' hi' => Finset.sum_nonneg fun j' hj' => hnonneg i' hi' j' hj') |>.mp hdiff_zero
      i (Finset.mem_univ i)
    have hinner := Finset.sum_eq_zero_iff_of_nonneg
      (fun j' hj' => hnonneg i (Finset.mem_univ i) j' hj') |>.mp houter
      j (Finset.mem_univ j)
    linarith
  intro i j
  have hij := hall_eq i j
  by_cases h0 : p i j = 0
  · simp only [h0, Real.negMulLog_zero, zero_mul, neg_zero, add_zero, sub_zero] at hij
    linarith
  · have hp_pos : 0 < p i j := lt_of_le_of_ne (hp i j) (Ne.symm h0)
    have hr_pos : 0 < r i := lt_of_lt_of_le hp_pos (hple_r i j)
    have hc_pos : 0 < c j := lt_of_lt_of_le hp_pos (hple_c i j)
    have hratio_pos : 0 < r i * c j / p i j :=
      div_pos (mul_pos hr_pos hc_pos) hp_pos
    have hlog_eq : Real.log (r i * c j / p i j) = r i * c j / p i j - 1 := by
      rw [Real.log_div (mul_pos hr_pos hc_pos).ne' hp_pos.ne',
        Real.log_mul hr_pos.ne' hc_pos.ne']
      unfold Real.negMulLog at hij
      have hmul : p i j * (Real.log (r i) + Real.log (c j) - Real.log (p i j)) =
          p i j * (r i * c j / p i j - 1) := by
        have h1 : p i j * (r i * c j / p i j - 1) = r i * c j - p i j := by
          field_simp [hp_pos.ne']
        rw [h1]; linarith
      exact mul_left_cancel₀ hp_pos.ne' hmul
    have h1 : r i * c j / p i j = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos hratio_pos hne).ne hlog_eq
    have h2 := (div_eq_one_iff_eq hp_pos.ne').mp h1
    exact h2.symm

private lemma shannonEntropy_pair_le_add {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : X → α} {B : X → β}
    (hA : ∀ a, MeasurableSet (A ⁻¹' {a})) (hB : ∀ b, MeasurableSet (B ⁻¹' {b})) :
    shannonEntropy μ (fun x => (A x, B x)) ≤ shannonEntropy μ A + shannonEntropy μ B := by
  have hAB : ∀ a b, MeasurableSet ((fun x => (A x, B x)) ⁻¹' {(a, b)}) := fun a b => by
    have : (fun x => (A x, B x)) ⁻¹' {(a, b)} = A ⁻¹' {a} ∩ B ⁻¹' {b} := by ext x; simp
    rw [this]; exact (hA a).inter (hB b)
  let p : α → β → ℝ := fun a b => μ.real ((fun x => (A x, B x)) ⁻¹' {(a, b)})
  have hp : ∀ a b, 0 ≤ p a b := fun a b => measureReal_nonneg
  have hrow : ∀ a, ∑ b, p a b = μ.real (A ⁻¹' {a}) := by
    intro a
    rw [← measureReal_biUnion_finset (fun b₁ _ b₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hx₁ hx₂
      exact h (hx₁.2.symm.trans hx₂.2))
      (fun b _ => hAB a b)]
    congr 1; ext x; simp
  have hcol : ∀ b, ∑ a, p a b = μ.real (B ⁻¹' {b}) := by
    intro b
    rw [← measureReal_biUnion_finset (fun a₁ _ a₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hx₁ hx₂
      exact h (hx₁.1.symm.trans hx₂.1))
      (fun a _ => hAB a b)]
    congr 1; ext x; simp
  have hsum : ∑ a, ∑ b, p a b = 1 := by
    simp_rw [hrow]
    rw [← measureReal_biUnion_finset (fun a₁ _ a₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂
      exact h (hx₁.symm.trans hx₂))
      (fun a _ => hA a)]
    have huniv : (⋃ a ∈ (Finset.univ : Finset α), A ⁻¹' {a}) = Set.univ := by ext x; simp
    rw [huniv, probReal_univ]
  have hkl := (kl_subadditivity_and_eq p hp hsum).1
  simpa only [shannonEntropy, Fintype.sum_prod_type, hrow, hcol] using hkl

private lemma indep_of_shannonEntropy_pair_eq_add {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : X → α} {B : X → β}
    (hA : ∀ a, MeasurableSet (A ⁻¹' {a})) (hB : ∀ b, MeasurableSet (B ⁻¹' {b}))
    (heq : shannonEntropy μ (fun x => (A x, B x)) = shannonEntropy μ A + shannonEntropy μ B) :
    ∀ a b, μ.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) = μ.real (A ⁻¹' {a}) * μ.real (B ⁻¹' {b}) := by
  have hAB : ∀ a b, MeasurableSet ((fun x => (A x, B x)) ⁻¹' {(a, b)}) := fun a b => by
    have : (fun x => (A x, B x)) ⁻¹' {(a, b)} = A ⁻¹' {a} ∩ B ⁻¹' {b} := by ext x; simp
    rw [this]; exact (hA a).inter (hB b)
  let p : α → β → ℝ := fun a b => μ.real ((fun x => (A x, B x)) ⁻¹' {(a, b)})
  have hp : ∀ a b, 0 ≤ p a b := fun a b => measureReal_nonneg
  have hrow : ∀ a, ∑ b, p a b = μ.real (A ⁻¹' {a}) := by
    intro a
    rw [← measureReal_biUnion_finset (fun b₁ _ b₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hx₁ hx₂
      exact h (hx₁.2.symm.trans hx₂.2))
      (fun b _ => hAB a b)]
    congr 1; ext x; simp
  have hcol : ∀ b, ∑ a, p a b = μ.real (B ⁻¹' {b}) := by
    intro b
    rw [← measureReal_biUnion_finset (fun a₁ _ a₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hx₁ hx₂
      exact h (hx₁.1.symm.trans hx₂.1))
      (fun a _ => hAB a b)]
    congr 1; ext x; simp
  have hsum : ∑ a, ∑ b, p a b = 1 := by
    simp_rw [hrow]
    rw [← measureReal_biUnion_finset (fun a₁ _ a₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂
      exact h (hx₁.symm.trans hx₂))
      (fun a _ => hA a)]
    have huniv : (⋃ a ∈ (Finset.univ : Finset α), A ⁻¹' {a}) = Set.univ := by ext x; simp
    rw [huniv, probReal_univ]
  have hkl := (kl_subadditivity_and_eq p hp hsum).2
  have heq' : ∑ a, ∑ b, Real.negMulLog (p a b) =
      ∑ a, Real.negMulLog (∑ b, p a b) + ∑ b, Real.negMulLog (∑ a, p a b) := by
    simpa only [shannonEntropy, Fintype.sum_prod_type, hrow, hcol] using heq
  intro a b
  have h := hkl heq' a b
  rw [hrow, hcol] at h
  have hset : (fun x => (A x, B x)) ⁻¹' {(a, b)} = A ⁻¹' {a} ∩ B ⁻¹' {b} := by
    ext x; simp
  simpa [p, hset] using h

private lemma shannonEntropy_le_pair_left {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : X → α} {B : X → β}
    (hA : ∀ a, MeasurableSet (A ⁻¹' {a})) (hB : ∀ b, MeasurableSet (B ⁻¹' {b})) :
    shannonEntropy μ A ≤ shannonEntropy μ (fun x => (A x, B x)) := by
  have hAB : ∀ a b, MeasurableSet ((fun x => (A x, B x)) ⁻¹' {(a, b)}) := fun a b => by
    have : (fun x => (A x, B x)) ⁻¹' {(a, b)} = A ⁻¹' {a} ∩ B ⁻¹' {b} := by ext x; simp
    rw [this]; exact (hA a).inter (hB b)
  let p : α → β → ℝ := fun a b => μ.real ((fun x => (A x, B x)) ⁻¹' {(a, b)})
  have hrow : ∀ a, ∑ b, p a b = μ.real (A ⁻¹' {a}) := by
    intro a
    rw [← measureReal_biUnion_finset (fun b₁ _ b₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hx₁ hx₂
      exact h (hx₁.2.symm.trans hx₂.2))
      (fun b _ => hAB a b)]
    congr 1; ext x; simp
  rw [shannonEntropy, shannonEntropy, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← hrow a]
  change Real.negMulLog (∑ b, p a b) ≤ ∑ b, Real.negMulLog (p a b)
  by_cases h0 : ∑ b, p a b = 0
  · rw [h0, Real.negMulLog_zero]
    exact Finset.sum_nonneg fun b _ => Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one μ _)
  · unfold Real.negMulLog
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : p a b = 0
    · simp [hb]
    · have hb_pos : 0 < p a b := lt_of_le_of_ne measureReal_nonneg (Ne.symm hb)
      have hle : p a b ≤ ∑ b', p a b' :=
        Finset.single_le_sum (f := fun b' => p a b') (fun b' _ => measureReal_nonneg) (Finset.mem_univ b)
      have hlog : Real.log (p a b) ≤ Real.log (∑ b', p a b') := Real.log_le_log hb_pos hle
      nlinarith

/-- Strong subadditivity of finite-partition Shannon entropy:
`H(A, B, C) - H(A, B) ≤ H(A, C) - H(A)`. -/
private lemma shannonEntropy_strong_subadd {X α β γ : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] [Fintype γ]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A : X → α} {B : X → β} {C : X → γ}
    (hA : ∀ a, MeasurableSet (A ⁻¹' {a})) (hB : ∀ b, MeasurableSet (B ⁻¹' {b}))
    (hC : ∀ c, MeasurableSet (C ⁻¹' {c})) :
    finCondEntropy μ C (fun x => (A x, B x)) ≤ finCondEntropy μ C A := by
  have hAB : ∀ a b, MeasurableSet ((fun x => (A x, B x)) ⁻¹' {(a, b)}) := fun a b => by
    have : (fun x => (A x, B x)) ⁻¹' {(a, b)} = A ⁻¹' {a} ∩ B ⁻¹' {b} := by ext x; simp
    rw [this]; exact (hA a).inter (hB b)
  have hAC : ∀ a c, MeasurableSet ((fun x => (A x, C x)) ⁻¹' {(a, c)}) := fun a c => by
    have : (fun x => (A x, C x)) ⁻¹' {(a, c)} = A ⁻¹' {a} ∩ C ⁻¹' {c} := by ext x; simp
    rw [this]; exact (hA a).inter (hC c)
  have hABC : ∀ a b c, MeasurableSet ((fun x => ((A x, B x), C x)) ⁻¹' {((a, b), c)}) := fun a b c => by
    have : (fun x => ((A x, B x), C x)) ⁻¹' {((a, b), c)} =
        (fun x => (A x, B x)) ⁻¹' {(a, b)} ∩ C ⁻¹' {c} := by ext x; simp
    rw [this]; exact (hAB a b).inter (hC c)
  let p : α → β → γ → ℝ := fun a b c =>
    μ.real ((fun x => ((A x, B x), C x)) ⁻¹' {((a, b), c)})
  let pAB : α → β → ℝ := fun a b => μ.real ((fun x => (A x, B x)) ⁻¹' {(a, b)})
  let pAC : α → γ → ℝ := fun a c => μ.real ((fun x => (A x, C x)) ⁻¹' {(a, c)})
  let pA : α → ℝ := fun a => μ.real (A ⁻¹' {a})
  have hsumC : ∀ a b, ∑ c, p a b c = pAB a b := by
    intro a b
    rw [← measureReal_biUnion_finset (fun c₁ _ c₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hx₁ hx₂
      exact h (hx₁.2.symm.trans hx₂.2))
      (fun c _ => hABC a b c)]
    congr 1; ext x; simp
  have hsumB : ∀ a c, ∑ b, p a b c = pAC a c := by
    intro a c
    rw [← measureReal_biUnion_finset (fun b₁ _ b₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hx₁ hx₂
      exact h (hx₁.1.2.symm.trans hx₂.1.2))
      (fun b _ => hABC a b c)]
    congr 1; ext x; simp
  have hsumAB : ∀ a, ∑ b, pAB a b = pA a := by
    intro a
    rw [← measureReal_biUnion_finset (fun b₁ _ b₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hx₁ hx₂
      exact h (hx₁.2.symm.trans hx₂.2))
      (fun b _ => hAB a b)]
    congr 1; ext x; simp
  have hsumAC : ∀ a, ∑ c, pAC a c = pA a := by
    intro a
    rw [← measureReal_biUnion_finset (fun c₁ _ c₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hx₁ hx₂
      exact h (hx₁.2.symm.trans hx₂.2))
      (fun c _ => hAC a c)]
    congr 1; ext x; simp
  have hperA : ∀ a : α,
      ∑ b, ∑ c, Real.negMulLog (p a b c) - ∑ b, Real.negMulLog (pAB a b) ≤
        ∑ c, Real.negMulLog (pAC a c) - Real.negMulLog (pA a) := by
    intro a
    by_cases h0 : pA a = 0
    · have hpAB0 : ∀ b, pAB a b = 0 := fun b =>
        le_antisymm (h0 ▸ hsumAB a ▸ Finset.single_le_sum (f := fun b' => pAB a b')
          (fun _ _ => measureReal_nonneg) (Finset.mem_univ b)) measureReal_nonneg
      have hpAC0 : ∀ c, pAC a c = 0 := fun c =>
        le_antisymm (h0 ▸ hsumAC a ▸ Finset.single_le_sum (f := fun c' => pAC a c')
          (fun _ _ => measureReal_nonneg) (Finset.mem_univ c)) measureReal_nonneg
      have hp0 : ∀ b c, p a b c = 0 := fun b c =>
        le_antisymm (hpAB0 b ▸ hsumC a b ▸ Finset.single_le_sum (f := fun c' => p a b c')
          (fun _ _ => measureReal_nonneg) (Finset.mem_univ c)) measureReal_nonneg
      simp [h0, hpAB0, hpAC0, hp0]
    · have hpos : 0 < pA a := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      let q : β → γ → ℝ := fun b c => p a b c / pA a
      have hq : ∀ b c, 0 ≤ q b c := fun b c => div_nonneg measureReal_nonneg hpos.le
      have hq_row : ∀ b, ∑ c, q b c = pAB a b / pA a := fun b => by
        simp only [q, ← Finset.sum_div, hsumC]
      have hq_col : ∀ c, ∑ b, q b c = pAC a c / pA a := fun c => by
        simp only [q, ← Finset.sum_div, hsumB]
      have hq_sum : ∑ b, ∑ c, q b c = 1 := by
        simp_rw [hq_row, ← Finset.sum_div, hsumAB, div_self hpos.ne']
      have hkl := (kl_subadditivity_and_eq q hq hq_sum).1
      simp_rw [hq_row, hq_col] at hkl
      have hscale : ∀ t : ℝ, 0 ≤ t →
          pA a * Real.negMulLog (t / pA a) = Real.negMulLog t + t * Real.log (pA a) := by
        intro t ht
        by_cases ht0 : t = 0
        · simp [ht0]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
          unfold Real.negMulLog
          rw [Real.log_div ht_pos.ne' hpos.ne']
          field_simp [hpos.ne']
          ring
      have hmul := mul_le_mul_of_nonneg_left hkl hpos.le
      rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
      have hL : ∑ b, pA a * ∑ c, Real.negMulLog (q b c) =
          (∑ b, ∑ c, Real.negMulLog (p a b c)) + pA a * Real.log (pA a) := by
        calc ∑ b, pA a * ∑ c, Real.negMulLog (q b c)
            = ∑ b, ∑ c, (Real.negMulLog (p a b c) + p a b c * Real.log (pA a)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun c _ => hscale (p a b c) measureReal_nonneg
          _ = (∑ b, ∑ c, Real.negMulLog (p a b c)) +
              (∑ b, ∑ c, p a b c) * Real.log (pA a) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          _ = (∑ b, ∑ c, Real.negMulLog (p a b c)) + pA a * Real.log (pA a) := by
              simp_rw [hsumC, hsumAB]
      have hR1 : ∑ b, pA a * Real.negMulLog (pAB a b / pA a) =
          (∑ b, Real.negMulLog (pAB a b)) + pA a * Real.log (pA a) := by
        calc ∑ b, pA a * Real.negMulLog (pAB a b / pA a)
            = ∑ b, (Real.negMulLog (pAB a b) + pAB a b * Real.log (pA a)) :=
              Finset.sum_congr rfl fun b _ => hscale (pAB a b) measureReal_nonneg
          _ = (∑ b, Real.negMulLog (pAB a b)) + (∑ b, pAB a b) * Real.log (pA a) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          _ = (∑ b, Real.negMulLog (pAB a b)) + pA a * Real.log (pA a) := by rw [hsumAB]
      have hR2 : ∑ c, pA a * Real.negMulLog (pAC a c / pA a) =
          (∑ c, Real.negMulLog (pAC a c)) + pA a * Real.log (pA a) := by
        calc ∑ c, pA a * Real.negMulLog (pAC a c / pA a)
            = ∑ c, (Real.negMulLog (pAC a c) + pAC a c * Real.log (pA a)) :=
              Finset.sum_congr rfl fun c _ => hscale (pAC a c) measureReal_nonneg
          _ = (∑ c, Real.negMulLog (pAC a c)) + (∑ c, pAC a c) * Real.log (pA a) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          _ = (∑ c, Real.negMulLog (pAC a c)) + pA a * Real.log (pA a) := by rw [hsumAC]
      rw [hL, hR1, hR2] at hmul
      rw [Real.negMulLog]
      linarith
  unfold finCondEntropy shannonEntropy
  simp only [Fintype.sum_prod_type]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hperA a
  simp only [Finset.sum_sub_distrib] at hsum
  exact hsum

/-- Conditioning on a finer partition reduces conditional entropy: if `A' = g ∘ A`, then
`H(C | A) ≤ H(C | A')`. -/
private lemma finCondEntropy_le_of_comp {X α α' γ : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype α'] [Fintype γ]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A : X → α} {C : X → γ} (g : α → α')
    (hA : ∀ a, MeasurableSet (A ⁻¹' {a})) (hC : ∀ c, MeasurableSet (C ⁻¹' {c})) :
    finCondEntropy μ C A ≤ finCondEntropy μ C (g ∘ A) := by
  classical
  have hmeas_gA : ∀ a', MeasurableSet ((g ∘ A) ⁻¹' {a'}) := fun a' => by
    have hpre : (g ∘ A) ⁻¹' {a'} = ⋃ a ∈ Finset.univ.filter (fun a => g a = a'), A ⁻¹' {a} := by
      ext x; simp
    rw [hpre]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun a _ => hA a
  have h1 : shannonEntropy μ (fun x => ((g (A x), A x), C x)) =
      shannonEntropy μ (fun x => (A x, C x)) := by
    unfold shannonEntropy
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (g a)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      congr 2; ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨⟨congrArg g h2, h2⟩, h3⟩⟩
    · intro a' _ hne
      have h0 : ∀ c, ((fun x => ((g (A x), A x), C x)) ⁻¹' {((a', a), c)}) = ∅ := by
        intro c; ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hga, ha⟩ _; exact hne (hga.symm.trans (congrArg g ha))
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : shannonEntropy μ (fun x => (g (A x), A x)) = shannonEntropy μ A := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (g a)]
    · congr 2; ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨congrArg g h2, h2⟩⟩
    · intro a' _ hne
      have h0 : (fun x => (g (A x), A x)) ⁻¹' {(a', a)} = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hga ha; exact hne (hga.symm.trans (congrArg g ha))
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hss := shannonEntropy_strong_subadd (μ := μ) hmeas_gA hA hC
  unfold finCondEntropy at hss ⊢
  dsimp only [Function.comp_def] at hss
  rw [h1, h2] at hss
  exact hss

/-- Subadditivity of conditional entropy for a tuple of `M` finite partitions. -/
private lemma finCondEntropy_pi_le_sum {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A : X → α} (hA : ∀ a, MeasurableSet (A ⁻¹' {a})) (M : ℕ) (Q : Fin M → X → β)
    (hQ : ∀ k b, MeasurableSet (Q k ⁻¹' {b})) :
    finCondEntropy μ (fun x (k : Fin M) => Q k x) A ≤
      ∑ k : Fin M, finCondEntropy μ (Q k) A := by
  induction M with
  | zero =>
    unfold finCondEntropy
    have h0 : shannonEntropy μ (fun x => (A x, fun k : Fin 0 => Q k x)) = shannonEntropy μ A := by
      let e : α ≃ α × (Fin 0 → β) :=
        { toFun := fun a => (a, Fin.elim0)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun ⟨a, f⟩ => Prod.ext rfl (funext fun k => k.elim0) }
      have hcomp : (fun x => (A x, fun k : Fin 0 => Q k x)) = e ∘ A := by
        funext x; exact Prod.ext rfl (funext fun k => k.elim0)
      rw [hcomp, shannonEntropy_comp_equiv]
    rw [h0, sub_self, Fin.sum_univ_zero]
  | succ M ih =>
    let Qinit : X → (Fin M → β) := fun x k => Q k.castSucc x
    have hQinit : ∀ f : Fin M → β, MeasurableSet (Qinit ⁻¹' {f}) := fun f => by
      have hpre : Qinit ⁻¹' {f} = ⋂ k : Fin M, Q k.castSucc ⁻¹' {f k} := by
        ext x; simp [Qinit, funext_iff]
      rw [hpre]
      exact MeasurableSet.iInter fun k => hQ k.castSucc (f k)
    let e : ((α × (Fin M → β)) × β) ≃ (α × (Fin (M + 1) → β)) :=
      { toFun := fun p => (p.1.1, Fin.snoc p.1.2 p.2)
        invFun := fun p => ((p.1, Fin.init p.2), p.2 (Fin.last M))
        left_inv := fun ⟨⟨a, f⟩, b⟩ => by
          simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun ⟨a, f⟩ => by
          simp [Fin.snoc_init_self] }
    have hcomp : (fun x => (A x, fun k : Fin (M + 1) => Q k x)) =
        e ∘ (fun x => ((A x, Qinit x), Q (Fin.last M) x)) := by
      funext x
      dsimp [e]
      congr 1
      ext k
      refine Fin.lastCases ?_ ?_ k
      · simp [Fin.snoc_last]
      · intro i; simp [Qinit, Fin.snoc_castSucc]
    have hstep :
        shannonEntropy μ (fun x => (A x, fun k : Fin (M + 1) => Q k x)) =
          shannonEntropy μ (fun x => ((A x, Qinit x), Q (Fin.last M) x)) := by
      rw [hcomp, shannonEntropy_comp_equiv]
    have hss := shannonEntropy_strong_subadd (μ := μ) hA hQinit (hQ (Fin.last M))
    have hih := ih (fun k => Q k.castSucc) (fun k => hQ k.castSucc)
    rw [Fin.sum_univ_castSucc]
    unfold finCondEntropy at hss hih ⊢
    rw [hstep]
    linarith

/-- Entropy of mutually independent finite random variables is the sum of their entropies. -/
private lemma shannonEntropy_iIndepFun {X β : Type*} [MeasurableSpace X] [Fintype β]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {μ : Measure X} [IsProbabilityMeasure μ] (M : ℕ) (Q : Fin M → X → β)
    (hQ : ∀ k, Measurable (Q k)) (hind : iIndepFun Q μ) :
    shannonEntropy μ (fun x (k : Fin M) => Q k x) = ∑ k : Fin M, shannonEntropy μ (Q k) := by
  have hprod : ∀ f : Fin M → β,
      μ.real ((fun x (k : Fin M) => Q k x) ⁻¹' {f}) = ∏ k : Fin M, μ.real (Q k ⁻¹' {f k}) := by
    intro f
    have hset : (fun x (k : Fin M) => Q k x) ⁻¹' {f} =
        ⋂ k ∈ (Finset.univ : Finset (Fin M)), Q k ⁻¹' {f k} := by
      ext x; simp [funext_iff]
    rw [hset]
    have hm := hind.measure_inter_preimage_eq_mul (Finset.univ : Finset (Fin M))
      (sets := fun k => {f k}) (fun k _ => measurableSet_singleton (f k))
    simp only [Measure.real, hm, ENNReal.toReal_prod]
  have hsum1 : ∀ k : Fin M, ∑ b : β, μ.real (Q k ⁻¹' {b}) = 1 := by
    intro k
    rw [← measureReal_biUnion_finset (fun b₁ _ b₂ _ h => by
      rw [Function.onFun, Set.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂
      exact h (hx₁.symm.trans hx₂))
      (fun b _ => hQ k (measurableSet_singleton _))]
    have huniv : (⋃ b ∈ (Finset.univ : Finset β), Q k ⁻¹' {b}) = Set.univ := by ext x; simp
    rw [huniv, probReal_univ]
  have hpair_ind : ∀ (n : ℕ) (R : Fin n → X → β),
      (∀ k b, MeasurableSet (R k ⁻¹' {b})) →
      (∀ f : Fin n → β,
        μ.real ((fun x k => R k x) ⁻¹' {f}) = ∏ k : Fin n, μ.real (R k ⁻¹' {f k})) →
      (∀ k, ∑ b : β, μ.real (R k ⁻¹' {b}) = 1) →
      shannonEntropy μ (fun x k => R k x) = ∑ k : Fin n, shannonEntropy μ (R k) := by
    intro n
    induction n with
    | zero =>
      intro R _ hpr _
      rw [Fin.sum_univ_zero]
      unfold shannonEntropy
      rw [Fintype.sum_unique]
      have h1 : μ.real ((fun x (k : Fin 0) => R k x) ⁻¹' {default}) = 1 := by
        rw [hpr, Fin.prod_univ_zero]
      rw [h1, Real.negMulLog_one]
    | succ n ihn =>
      intro R hR hpr hs1
      let e : (Fin n → β) × β ≃ (Fin (n + 1) → β) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (Fin.init f, f (Fin.last n))
          left_inv := fun ⟨f, b⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
          right_inv := fun f => Fin.snoc_init_self f }
      have hcomp : (fun x k => R k x) = e ∘ (fun x => (fun k : Fin n => R k.castSucc x, R (Fin.last n) x)) := by
        funext x; ext k
        refine Fin.lastCases ?_ ?_ k
        · simp [e, Fin.snoc_last]
        · intro i; simp [e, Fin.snoc_castSucc]
      rw [hcomp, shannonEntropy_comp_equiv]
      have hR_meas_vec : ∀ g : Fin (n + 1) → β, MeasurableSet ((fun x k => R k x) ⁻¹' {g}) := fun g => by
        have hpre : (fun x k => R k x) ⁻¹' {g} = ⋂ k : Fin (n + 1), R k ⁻¹' {g k} := by
          ext x; simp [funext_iff]
        rw [hpre]
        exact MeasurableSet.iInter fun k => hR k (g k)
      have hinit_pr : ∀ f : Fin n → β,
          μ.real ((fun x k => R k.castSucc x) ⁻¹' {f}) =
            ∏ k : Fin n, μ.real (R k.castSucc ⁻¹' {f k}) := by
        intro f
        have hpart : (fun x k => R k.castSucc x) ⁻¹' {f} =
            ⋃ b ∈ (Finset.univ : Finset β), (fun x k => R k x) ⁻¹' {Fin.snoc f b} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ]
          constructor
          · intro hx
            refine ⟨R (Fin.last n) x, trivial, ?_⟩
            ext k
            refine Fin.lastCases ?_ ?_ k
            · simp [Fin.snoc_last]
            · intro i; simp [Fin.snoc_castSucc, ← hx]
          · rintro ⟨b, -, hb⟩
            ext i
            have := congrFun hb i.castSucc
            simpa [Fin.snoc_castSucc] using this
        rw [hpart, measureReal_biUnion_finset (fun b₁ _ b₂ _ h => by
          rw [Function.onFun, Set.disjoint_left]
          rintro x hx₁ hx₂
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂
          have := congrFun (hx₁.symm.trans hx₂) (Fin.last n)
          simp [Fin.snoc_last] at this
          exact h this)
          (fun b _ => hR_meas_vec (Fin.snoc f b))]
        simp_rw [hpr, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          ← Finset.mul_sum, hs1, mul_one]
      have hprod_split : ∀ (f : Fin n → β) (b : β),
          μ.real ((fun x => (fun k : Fin n => R k.castSucc x, R (Fin.last n) x)) ⁻¹' {(f, b)}) =
            μ.real ((fun x k => R k.castSucc x) ⁻¹' {f}) * μ.real (R (Fin.last n) ⁻¹' {b}) := by
        intro f b
        have hset : (fun x => (fun k : Fin n => R k.castSucc x, R (Fin.last n) x)) ⁻¹' {(f, b)} =
            (fun x k => R k x) ⁻¹' {Fin.snoc f b} := by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, h2⟩; ext k
            refine Fin.lastCases ?_ ?_ k
            · simp [Fin.snoc_last, h2]
            · intro i; simp [Fin.snoc_castSucc, ← h1]
          · intro hx
            refine ⟨?_, ?_⟩
            · ext i; have := congrFun hx i.castSucc; simpa [Fin.snoc_castSucc] using this
            · have := congrFun hx (Fin.last n); simpa [Fin.snoc_last] using this
        rw [hset, hpr, Fin.prod_univ_castSucc, hinit_pr]
        simp_rw [Fin.snoc_castSucc, Fin.snoc_last]
      have hsum_init : ∑ f : Fin n → β, μ.real ((fun x (k : Fin n) => R k.castSucc x) ⁻¹' {f}) = 1 := by
        simp_rw [hinit_pr]
        rw [← Fintype.prod_sum (fun (k : Fin n) (b : β) => μ.real (R k.castSucc ⁻¹' {b}))]
        exact Finset.prod_eq_one fun k _ => hs1 k.castSucc
      have hpair_ent :
          shannonEntropy μ (fun x => (fun k : Fin n => R k.castSucc x, R (Fin.last n) x)) =
            shannonEntropy μ (fun x (k : Fin n) => R k.castSucc x) + shannonEntropy μ (R (Fin.last n)) := by
        unfold shannonEntropy
        rw [Fintype.sum_prod_type]
        calc ∑ f : Fin n → β, ∑ b : β,
              Real.negMulLog (μ.real ((fun x => (fun k : Fin n => R k.castSucc x, R (Fin.last n) x)) ⁻¹' {(f, b)}))
            = ∑ f : Fin n → β, ∑ b : β,
              (μ.real (R (Fin.last n) ⁻¹' {b}) *
                  Real.negMulLog (μ.real ((fun x (k : Fin n) => R k.castSucc x) ⁻¹' {f})) +
                μ.real ((fun x (k : Fin n) => R k.castSucc x) ⁻¹' {f}) *
                  Real.negMulLog (μ.real (R (Fin.last n) ⁻¹' {b}))) := by
              refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun b _ => ?_
              rw [hprod_split, Real.negMulLog_mul]
          _ = (∑ f : Fin n → β, (∑ b : β, μ.real (R (Fin.last n) ⁻¹' {b})) *
                Real.negMulLog (μ.real ((fun x (k : Fin n) => R k.castSucc x) ⁻¹' {f}))) +
              (∑ f : Fin n → β, μ.real ((fun x (k : Fin n) => R k.castSucc x) ⁻¹' {f})) *
                (∑ b : β, Real.negMulLog (μ.real (R (Fin.last n) ⁻¹' {b}))) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
              rw [← Finset.sum_mul]
          _ = (∑ f : Fin n → β, Real.negMulLog (μ.real ((fun x (k : Fin n) => R k.castSucc x) ⁻¹' {f}))) +
              (∑ b : β, Real.negMulLog (μ.real (R (Fin.last n) ⁻¹' {b}))) := by
              simp_rw [hs1, hsum_init, one_mul]
      rw [hpair_ent, ihn (fun (k : Fin n) => R k.castSucc) (fun k => hR k.castSucc) hinit_pr
        (fun k => hs1 k.castSucc), Fin.sum_univ_castSucc]
  exact hpair_ind M Q (fun k b => hQ k (measurableSet_singleton b)) hprod hsum1

/-- Upper bound `shannonEntropy μ (partitionJoin α S P) ≤ S.card * shannonEntropy μ P`. -/
private lemma shannonEntropy_partitionJoin_le {G X β : Type*} [CommGroup G] [DecidableEq G]
    [MeasurableSpace X] [Fintype β]
    {μ : Measure X} [IsProbabilityMeasure μ] (α : AbelianMPS G X μ)
    (S : Finset G) {P : X → β} (hP : ∀ b, MeasurableSet (P ⁻¹' {b})) :
    shannonEntropy μ (partitionJoin α S P) ≤ (S.card : ℝ) * shannonEntropy μ P := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hreidx : shannonEntropy μ (partitionJoin α S P) =
      shannonEntropy μ (fun x (k : Fin S.card) => P (α.act (e k).1 x)) := by
    let efun : (Fin S.card → β) ≃ (S → β) := Equiv.piCongrLeft' (fun _ => β) e
    have hcomp : partitionJoin α S P = efun ∘ (fun x (k : Fin S.card) => P (α.act (e k).1 x)) := by
      funext x s
      simp [partitionJoin, efun, Equiv.piCongrLeft']
    rw [hcomp, shannonEntropy_comp_equiv]
  rw [hreidx]
  have hgen : ∀ (n : ℕ) (f : Fin n → X → β),
      (∀ k b, MeasurableSet (f k ⁻¹' {b})) →
      shannonEntropy μ (fun x k => f k x) ≤ ∑ k : Fin n, shannonEntropy μ (f k) := by
    intro n
    induction n with
    | zero =>
      intro f _
      rw [Fin.sum_univ_zero]
      unfold shannonEntropy
      rw [Fintype.sum_unique]
      have h1 : μ.real ((fun x (k : Fin 0) => f k x) ⁻¹' {default}) = 1 := by
        have hpre : (fun x (k : Fin 0) => f k x) ⁻¹' {default} = Set.univ := by
          ext x
          exact ⟨fun _ => trivial, fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)⟩
        rw [hpre, probReal_univ]
      rw [h1, Real.negMulLog_one]
    | succ n ih =>
      intro f hf
      let fInit : X → (Fin n → β) := fun x k => f k.castSucc x
      let e' : (Fin n → β) × β ≃ (Fin (n + 1) → β) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun g => (Fin.init g, g (Fin.last n))
          left_inv := fun ⟨g, b⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
          right_inv := fun g => Fin.snoc_init_self g }
      have hcomp : (fun x k => f k x) = e' ∘ (fun x => (fInit x, f (Fin.last n) x)) := by
        funext x; ext k
        refine Fin.lastCases ?_ ?_ k
        · simp [e', Fin.snoc_last]
        · intro i; simp [e', fInit, Fin.snoc_castSucc]
      have hf_init : ∀ v : Fin n → β, MeasurableSet (fInit ⁻¹' {v}) := fun v => by
        have hpre : fInit ⁻¹' {v} = ⋂ k : Fin n, f k.castSucc ⁻¹' {v k} := by
          ext x; simp [fInit, funext_iff]
        rw [hpre]
        exact MeasurableSet.iInter fun k => hf k.castSucc (v k)
      have hstep1 : shannonEntropy μ (fun x k => f k x) =
          shannonEntropy μ (fun x => (fInit x, f (Fin.last n) x)) := by
        rw [hcomp, shannonEntropy_comp_equiv]
      have hstep2 : shannonEntropy μ (fun x => (fInit x, f (Fin.last n) x)) ≤
          shannonEntropy μ fInit + shannonEntropy μ (f (Fin.last n)) :=
        shannonEntropy_pair_le_add hf_init (hf (Fin.last n))
      have hstep3 : shannonEntropy μ fInit ≤ ∑ k : Fin n, shannonEntropy μ (f k.castSucc) :=
        ih (fun k => f k.castSucc) (fun k => hf k.castSucc)
      rw [hstep1, Fin.sum_univ_castSucc]
      linarith
  calc shannonEntropy μ (fun x (k : Fin S.card) => P (α.act (e k).1 x))
      ≤ ∑ k : Fin S.card, shannonEntropy μ (P ∘ α.act (e k).1) :=
        hgen S.card (fun k => P ∘ α.act (e k).1)
          (fun k b => (α.act _).measurable (hP b))
    _ = ∑ _k : Fin S.card, shannonEntropy μ P :=
        Finset.sum_congr rfl fun k _ => shannonEntropy_comp_mp (α.mp _) hP
    _ = (S.card : ℝ) * shannonEntropy μ P := by simp

/-- Standard 1D Følner intervals `[0, N]` in `Multiplicative ℤ`. -/
private def folnerIntervalZ (N : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.Ico (0 : ℤ) ((N + 1 : ℕ) : ℤ)).image Multiplicative.ofAdd

private lemma folnerIntervalZ_card (N : ℕ) : (folnerIntervalZ N).card = N + 1 := by
  unfold folnerIntervalZ
  rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]
  simp

private lemma isFolnerSeq_folnerIntervalZ : IsFolnerSeq folnerIntervalZ := by
  refine ⟨fun N => by rw [folnerIntervalZ_card]; exact Nat.succ_pos N, fun g => ?_⟩
  set k : ℤ := Multiplicative.toAdd g
  have hbound : ∀ N : ℕ,
      (((folnerIntervalZ N).filter (fun h => g * h ∉ folnerIntervalZ N)).card : ℝ) /
        ((folnerIntervalZ N).card : ℝ) ≤ (k.natAbs : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    intro N
    rw [folnerIntervalZ_card]
    gcongr
    have hsub : ((folnerIntervalZ N).filter (fun h => g * h ∉ folnerIntervalZ N)) ⊆
        (if 0 ≤ k then
          (Finset.Ico (((N + 1 : ℕ) : ℤ) - k) ((N + 1 : ℕ) : ℤ)).image Multiplicative.ofAdd
        else
          (Finset.Ico (0 : ℤ) (-k)).image Multiplicative.ofAdd) := by
      intro h hh
      rw [Finset.mem_filter] at hh
      rcases hh with ⟨hmem, hnot⟩
      simp only [folnerIntervalZ, Finset.mem_image, Finset.mem_Ico] at hmem hnot
      rcases hmem with ⟨m, ⟨hm0, hmN⟩, rfl⟩
      have hnot' : ¬ (0 ≤ k + m ∧ k + m < ((N + 1 : ℕ) : ℤ)) := by
        intro hkm
        exact hnot ⟨k + m, hkm, by simp [k]⟩
      split_ifs with hk
      · exact Finset.mem_image.mpr ⟨m, Finset.mem_Ico.mpr ⟨by omega, hmN⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm0, by omega⟩, rfl⟩
    calc ((folnerIntervalZ N).filter (fun h => g * h ∉ folnerIntervalZ N)).card
        ≤ (if 0 ≤ k then
            (Finset.Ico (((N + 1 : ℕ) : ℤ) - k) ((N + 1 : ℕ) : ℤ)).image Multiplicative.ofAdd
          else
            (Finset.Ico (0 : ℤ) (-k)).image Multiplicative.ofAdd).card :=
          Finset.card_le_card hsub
      _ ≤ k.natAbs := by
          split_ifs with hk
          · rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Ico]
            omega
          · rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Ico]
            omega
  refine squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbound ?_
  have h1 : Tendsto (fun N : ℕ => (k.natAbs : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹) atTop (nhds ((k.natAbs : ℝ) * 0)) :=
    (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).const_mul _
  simpa [div_eq_mul_inv] using h1

/-- Zip equivalence `(ℤ → Bool) × (ℤ → Bool) ≃ᵐ (ℤ → Bool × Bool)`. -/
private def sharpnessZipEquiv : SharpnessSpace ≃ᵐ (ℤ → Bool × Bool) where
  toFun p n := (p.1 n, p.2 n)
  invFun q := (fun n => (q n).1, fun n => (q n).2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun n =>
    ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
  measurable_invFun :=
    (measurable_pi_iff.mpr fun n => measurable_fst.comp (measurable_pi_apply n)).prodMk
      (measurable_pi_iff.mpr fun n => measurable_snd.comp (measurable_pi_apply n))

private lemma measurePreserving_sharpnessZipEquiv :
    MeasurePreserving sharpnessZipEquiv sharpnessMeasure
      (Measure.infinitePi (fun _ : ℤ => boolUnif.prod boolUnif)) := by
  refine ⟨sharpnessZipEquiv.measurable, ?_⟩
  change Measure.map (fun p i => (p.1 i, p.2 i))
    ((Measure.infinitePi (fun _ : ℤ => boolUnif)).prod (Measure.infinitePi (fun _ : ℤ => boolUnif))) =
    Measure.infinitePi (fun _ : ℤ => boolUnif.prod boolUnif)
  exact Measure.infinitePi_prod_infinitePi (μ := fun _ : ℤ => boolUnif) (ν := fun _ : ℤ => boolUnif)

/-- Every finite measurable partition with zero `T₃`-dynamical entropy has every atom of measure
`0` or `1`. -/
private lemma zero_or_one_of_dynEntropy_sharpnessT3_eq_zero {n : ℕ} {P : SharpnessSpace → Fin n}
    (hP : Measurable P)
    (hzero : ∀ F : ℕ → Finset (Multiplicative ℤ), IsFolnerSeq F →
      dynEntropyAlong sharpnessT3Action F P = 0) :
    ∀ a : Fin n, sharpnessMeasure (P ⁻¹' {a}) = 0 ∨ sharpnessMeasure (P ⁻¹' {a}) = 1 := by
  -- Step 1: `H(P_{[0, N]}) / (N + 1) → 0`.
  have hlim0 : Tendsto (fun N : ℕ =>
      shannonEntropy sharpnessMeasure (partitionJoin sharpnessT3Action (folnerIntervalZ N) P) /
        ((folnerIntervalZ N).card : ℝ)) atTop (nhds 0) := by
    have hls := hzero folnerIntervalZ isFolnerSeq_folnerIntervalZ
    unfold dynEntropyAlong at hls
    have hne : ∀ N : ℕ, (folnerIntervalZ N).card ≠ 0 := fun N => by
      rw [folnerIntervalZ_card]; exact Nat.succ_ne_zero N
    have hseq_nonneg : ∀ N : ℕ,
        0 ≤ shannonEntropy sharpnessMeasure (partitionJoin sharpnessT3Action (folnerIntervalZ N) P) /
          ((folnerIntervalZ N).card : ℝ) := fun N =>
      div_nonneg (shannonEntropy_nonneg _ _) (Nat.cast_nonneg _)
    have hseq_le : ∀ N : ℕ,
        shannonEntropy sharpnessMeasure (partitionJoin sharpnessT3Action (folnerIntervalZ N) P) /
          ((folnerIntervalZ N).card : ℝ) ≤ shannonEntropy sharpnessMeasure P := fun N => by
      have hpos : (0 : ℝ) < ((folnerIntervalZ N).card : ℝ) := by
        rw [folnerIntervalZ_card]; positivity
      exact (div_le_iff₀ hpos).mpr (by
        simpa [mul_comm] using shannonEntropy_partitionJoin_le sharpnessT3Action (folnerIntervalZ N)
          (fun a => hP (measurableSet_singleton a)))
    have hbd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ =>
        shannonEntropy sharpnessMeasure (partitionJoin sharpnessT3Action (folnerIntervalZ N) P) /
          ((folnerIntervalZ N).card : ℝ)) :=
      ⟨shannonEntropy sharpnessMeasure P, Filter.eventually_map.mpr (Filter.Eventually.of_forall hseq_le)⟩
    have hls' : limsup (fun N : ℕ =>
        shannonEntropy sharpnessMeasure (partitionJoin sharpnessT3Action (folnerIntervalZ N) P) /
          ((folnerIntervalZ N).card : ℝ)) atTop = 0 := by
      simpa only [hne, ↓reduceIte] using hls
    refine tendsto_order.mpr ⟨fun a ha => Filter.Eventually.of_forall fun N =>
      lt_of_lt_of_le ha (hseq_nonneg N), fun b hb => ?_⟩
    exact eventually_lt_of_limsup_lt (hls'.trans_lt hb) hbd
  -- Step 2: `P` is independent of every finite cylinder set in `ℤ → Bool × Bool`.
  have hind_cyl : ∀ (I : Finset ℤ) (E : Set (I → Bool × Bool)),
      let C : Set SharpnessSpace := (fun x (i : I) => sharpnessZipEquiv x i.1) ⁻¹' E
      ∀ a : Fin n, sharpnessMeasure.real (P ⁻¹' {a} ∩ C) =
        sharpnessMeasure.real (P ⁻¹' {a}) * sharpnessMeasure.real C := by
    intro I E C
    have : DecidablePred (· ∈ E) := Classical.decPred _
    have : DecidablePred (· ∈ C) := Classical.decPred _
    by_cases hI : I.Nonempty
    · let a₀ : ℤ := I.min' hI
      let b₀ : ℤ := I.max' hI
      let L : ℕ := (b₀ - a₀ + 1).toNat
      have hL_pos : 0 < L := by
        have : a₀ ≤ b₀ := Finset.min'_le I b₀ (Finset.max'_mem I hI)
        omega
      have hI_sub : ∀ i ∈ I, a₀ ≤ i ∧ i ≤ a₀ + (L : ℤ) - 1 := by
        intro i hi
        have h1 : a₀ ≤ i := Finset.min'_le I i hi
        have h2 : i ≤ b₀ := Finset.le_max' I i hi
        omega
      let Q : SharpnessSpace → Bool := fun x => decide (x ∈ C)
      have hC_meas : MeasurableSet C :=
        (measurable_pi_iff.mpr fun i : I =>
          (measurable_pi_apply i.1).comp sharpnessZipEquiv.measurable) MeasurableSet.of_discrete
      have hQ_meas : Measurable Q := by
        refine measurable_to_countable' fun b => ?_
        cases b
        · convert hC_meas.compl; ext x; simp [Q]
        · convert hC_meas; ext x; simp [Q]
      -- For every `M ≥ 1`, `M * H(Q) ≤ H(P_{[0, M*L - 1]}) + M * finCondEntropy Q P`.
      have hkey : ∀ M : ℕ, 1 ≤ M →
          (M : ℝ) * shannonEntropy sharpnessMeasure Q ≤
            shannonEntropy sharpnessMeasure
              (partitionJoin sharpnessT3Action (folnerIntervalZ (M * L - 1)) P) +
            (M : ℝ) * finCondEntropy sharpnessMeasure Q P := by
        intro M hM
        let Qk : Fin M → SharpnessSpace → Bool := fun k x =>
          Q (sharpnessT3Action.act (Multiplicative.ofAdd ((k.1 * L : ℕ) : ℤ)) x)
        have hQk_meas : ∀ k, Measurable (Qk k) := fun k =>
          hQ_meas.comp (sharpnessT3Action.act _).measurable
        -- Disjoint coordinate blocks imply `Qk` are `iIndepFun`.
        have hQk_indep : iIndepFun Qk sharpnessMeasure := by
          let μZ := Measure.infinitePi (fun _ : ℤ => boolUnif.prod boolUnif)
          let block : Fin M → Finset ℤ := fun k =>
            I.image (fun i => i + ((k.1 * L : ℕ) : ℤ))
          have hdisj : Pairwise (Function.onFun Disjoint block) := by
            intro k₁ k₂ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro z hz₁ hz₂
            obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hz₁
            obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp hz₂
            have hb1 := hI_sub i₁ hi₁
            have hb2 := hI_sub i₂ hi₂
            have hk : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
            rcases lt_or_gt_of_ne hk with hlt | hgt
            · have : ((k₁.1 + 1) * L : ℕ) ≤ k₂.1 * L := Nat.mul_le_mul_right L hlt
              rw [Nat.add_mul, one_mul] at this
              omega
            · have : ((k₂.1 + 1) * L : ℕ) ≤ k₁.1 * L := Nat.mul_le_mul_right L hgt
              rw [Nat.add_mul, one_mul] at this
              omega
          let fBlock : (k : Fin M) → ((i : block k) → Bool × Bool) → Bool := fun k y =>
            decide ((fun i : I => y ⟨i.1 + ((k.1 * L : ℕ) : ℤ),
              Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩) ∈ E)
          have hQk_eq : ∀ k : Fin M,
              Qk k = (fBlock k) ∘ (fun y : ℤ → Bool × Bool => fun i : block k => y i.1) ∘
                sharpnessZipEquiv := fun k => by
            funext x
            simp only [Qk, Q, C, fBlock, Function.comp_apply, decide_eq_decide]
            rfl
          have hind_coord : iIndepFun (fun (i : ℤ) (y : ℤ → Bool × Bool) => y i) μZ :=
            iIndepFun_infinitePi (fun _ : ℤ => measurable_id)
          have hind_f : iIndepFun
              (fun (k : Fin M) (y : ℤ → Bool × Bool) =>
                fBlock k (fun i : block k => y i.1)) μZ := by
            rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
            intro S sets hsets
            induction S using Finset.induction_on with
            | empty => simp
            | @insert k S hk ih =>
              rw [Finset.set_biInter_insert, Finset.prod_insert hk]
              have hdisj_kS : Disjoint (block k) (S.biUnion block) := by
                rw [Finset.disjoint_biUnion_right]
                intro k' hk'
                exact hdisj (fun h => hk (h ▸ hk'))
              have hind_pair : IndepFun
                  (fun (y : ℤ → Bool × Bool) (i : block k) => y i.1)
                  (fun (y : ℤ → Bool × Bool) (i : S.biUnion block) => y i.1) μZ :=
                iIndepFun.indepFun_finset (block k) (S.biUnion block) hdisj_kS hind_coord
                  (fun i => measurable_pi_apply i)
              let gRest : ((i : S.biUnion block) → Bool × Bool) → Prop := fun y =>
                ∀ (k' : Fin M) (hk' : k' ∈ S), fBlock k' (fun i : block k' =>
                  y ⟨i.1, Finset.mem_biUnion.mpr ⟨k', hk', i.2⟩⟩) ∈ sets k'
              have hset_k : (fun y : ℤ → Bool × Bool => fBlock k (fun i : block k => y i.1)) ⁻¹' sets k =
                  (fun (y : ℤ → Bool × Bool) (i : block k) => y i.1) ⁻¹' (fBlock k ⁻¹' sets k) := rfl
              have hset_S : (⋂ k' ∈ S, (fun y : ℤ → Bool × Bool =>
                    fBlock k' (fun i : block k' => y i.1)) ⁻¹' sets k') =
                  (fun (y : ℤ → Bool × Bool) (i : S.biUnion block) => y i.1) ⁻¹' {y | gRest y} := by
                ext y; simp [gRest]
              rw [hset_k, hset_S,
                hind_pair.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete
                  MeasurableSet.of_discrete,
                ← hset_k, ← hset_S,
                ih (fun k' hk' => hsets k' (Finset.mem_insert_of_mem hk'))]
          have hpull : iIndepFun Qk sharpnessMeasure := by
            rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
            intro S sets hsets
            have h1 := hind_f.measure_inter_preimage_eq_mul S (sets := sets) hsets
            have hmp := measurePreserving_sharpnessZipEquiv
            have hmeas_inter : MeasurableSet (⋂ k ∈ S,
                (fun y : ℤ → Bool × Bool => fBlock k (fun i : block k => y i.1)) ⁻¹' sets k) :=
              MeasurableSet.biInter S.countable_toSet fun k hk => by
                have hres : Measurable (fun (y : ℤ → Bool × Bool) (i : block k) => y i.1) :=
                  measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
                exact ((measurable_of_finite (fBlock k)).comp hres) (hsets k hk)
            have hpre_eq : (⋂ k ∈ S, Qk k ⁻¹' sets k) =
                sharpnessZipEquiv ⁻¹' (⋂ k ∈ S,
                  (fun y : ℤ → Bool × Bool => fBlock k (fun i : block k => y i.1)) ⁻¹' sets k) := by
              ext x; simp [hQk_eq]
            rw [hpre_eq, hmp.measure_preimage hmeas_inter.nullMeasurableSet, h1]
            refine Finset.prod_congr rfl fun k hk => ?_
            have hmeas_k : MeasurableSet
                ((fun y : ℤ → Bool × Bool => fBlock k (fun i : block k => y i.1)) ⁻¹' sets k) := by
              have hres : Measurable (fun (y : ℤ → Bool × Bool) (i : block k) => y i.1) :=
                measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
              exact ((measurable_of_finite (fBlock k)).comp hres) (hsets k hk)
            have hk_eq : Qk k ⁻¹' sets k =
                sharpnessZipEquiv ⁻¹' ((fun y : ℤ → Bool × Bool =>
                  fBlock k (fun i : block k => y i.1)) ⁻¹' sets k) := by
              ext x; simp [hQk_eq]
            rw [hk_eq]
            exact (hmp.measure_preimage hmeas_k.nullMeasurableSet).symm
          exact hpull
        have hsumQ : shannonEntropy sharpnessMeasure (fun x k => Qk k x) =
            (M : ℝ) * shannonEntropy sharpnessMeasure Q := by
          rw [shannonEntropy_iIndepFun M Qk hQk_meas hQk_indep]
          have hsame : ∀ k : Fin M, shannonEntropy sharpnessMeasure (Qk k) =
              shannonEntropy sharpnessMeasure Q := fun k =>
            shannonEntropy_comp_mp (sharpnessT3Action.mp _) (fun b => hQ_meas (measurableSet_singleton b))
          simp_rw [hsame]
          simp
        -- Generalize `S := folnerIntervalZ (M * L - 1)` for speed.
        have hmem_all : ∀ k : Fin M, Multiplicative.ofAdd ((k.1 * L : ℕ) : ℤ) ∈ folnerIntervalZ (M * L - 1) := by
          intro k
          refine Finset.mem_image.mpr ⟨((k.1 * L : ℕ) : ℤ), Finset.mem_Ico.mpr ⟨by omega, ?_⟩, rfl⟩
          have h1 : k.1 * L < M * L := Nat.mul_lt_mul_of_pos_right k.isLt hL_pos
          have hML : 1 ≤ M * L := Nat.mul_pos (by omega) hL_pos
          omega
        suffices hgenS : ∀ (S : Finset (Multiplicative ℤ)),
            (∀ k : Fin M, Multiplicative.ofAdd ((k.1 * L : ℕ) : ℤ) ∈ S) →
            (M : ℝ) * shannonEntropy sharpnessMeasure Q ≤
              shannonEntropy sharpnessMeasure (partitionJoin sharpnessT3Action S P) +
              (M : ℝ) * finCondEntropy sharpnessMeasure Q P from
          hgenS (folnerIntervalZ (M * L - 1)) hmem_all
        intro S hS
        let Pblk : SharpnessSpace → (↥S → Fin n) := partitionJoin sharpnessT3Action S P
        let Qvec : SharpnessSpace → (Fin M → Bool) := fun x k => Qk k x
        have hPblk_meas : ∀ f : ↥S → Fin n, MeasurableSet (Pblk ⁻¹' {f}) := fun f => by
          have hpre : Pblk ⁻¹' {f} =
              ⋂ s : ↥S, (fun x => P (sharpnessT3Action.act s.1 x)) ⁻¹' {f s} := by
            ext x; simp [Pblk, partitionJoin, funext_iff]
          rw [hpre]
          exact MeasurableSet.iInter fun s =>
            (hP.comp (sharpnessT3Action.act s.1).measurable) (measurableSet_singleton (f s))
        have hQk_vec_meas : ∀ v : Fin M → Bool, MeasurableSet (Qvec ⁻¹' {v}) := fun v => by
          have hpre : Qvec ⁻¹' {v} = ⋂ k : Fin M, Qk k ⁻¹' {v k} := by
            ext x; simp [Qvec, funext_iff]
          rw [hpre]
          exact MeasurableSet.iInter fun k => hQk_meas k (measurableSet_singleton (v k))
        have hle1 : shannonEntropy sharpnessMeasure Qvec ≤
            shannonEntropy sharpnessMeasure (fun x => (Pblk x, Qvec x)) := by
          have hswap_fn : (fun x => (Pblk x, Qvec x)) =
              (Equiv.prodComm (Fin M → Bool) (↥S → Fin n)) ∘ (fun x => (Qvec x, Pblk x)) := rfl
          rw [hswap_fn, shannonEntropy_comp_equiv]
          exact shannonEntropy_le_pair_left hQk_vec_meas hPblk_meas
        have hle2 : finCondEntropy sharpnessMeasure Qvec Pblk ≤
            ∑ k : Fin M, finCondEntropy sharpnessMeasure (Qk k) Pblk :=
          finCondEntropy_pi_le_sum hPblk_meas M Qk (fun k b => hQk_meas k (measurableSet_singleton b))
        have hle3 : ∀ k : Fin M,
            finCondEntropy sharpnessMeasure (Qk k) Pblk ≤
              finCondEntropy sharpnessMeasure Q P := by
          intro k
          let proj : (↥S → Fin n) → Fin n := fun f => f ⟨_, hS k⟩
          have hcomp : finCondEntropy sharpnessMeasure (Qk k) Pblk ≤
              finCondEntropy sharpnessMeasure (Qk k) (proj ∘ Pblk) :=
            finCondEntropy_le_of_comp proj hPblk_meas
              (fun b => hQk_meas k (measurableSet_singleton b))
          have hproj_eq : proj ∘ Pblk =
              (fun x => P (sharpnessT3Action.act (Multiplicative.ofAdd ((k.1 * L : ℕ) : ℤ)) x)) := rfl
          rw [hproj_eq] at hcomp
          have hmp_eq : finCondEntropy sharpnessMeasure (Qk k)
                (fun x => P (sharpnessT3Action.act (Multiplicative.ofAdd ((k.1 * L : ℕ) : ℤ)) x)) =
              finCondEntropy sharpnessMeasure Q P := by
            unfold finCondEntropy
            have h1 := shannonEntropy_comp_mp (sharpnessT3Action.mp
              (Multiplicative.ofAdd ((k.1 * L : ℕ) : ℤ)))
              (fun p => (hP.prodMk hQ_meas) (measurableSet_singleton p))
            have h2 := shannonEntropy_comp_mp (sharpnessT3Action.mp
              (Multiplicative.ofAdd ((k.1 * L : ℕ) : ℤ)))
              (fun a => hP (measurableSet_singleton a))
            exact congrArg₂ (· - ·) h1 h2
          exact hcomp.trans_eq hmp_eq
        have hsum3 : ∑ k : Fin M, finCondEntropy sharpnessMeasure (Qk k) Pblk ≤
            (M : ℝ) * finCondEntropy sharpnessMeasure Q P := by
          calc ∑ k : Fin M, finCondEntropy sharpnessMeasure (Qk k) Pblk
              ≤ ∑ _k : Fin M, finCondEntropy sharpnessMeasure Q P :=
                Finset.sum_le_sum fun k _ => hle3 k
            _ = (M : ℝ) * finCondEntropy sharpnessMeasure Q P := by simp
        unfold finCondEntropy at hle2 hsum3 ⊢
        have hsumQ' : shannonEntropy sharpnessMeasure Qvec =
            (M : ℝ) * shannonEntropy sharpnessMeasure Q := hsumQ
        have hPblk_eq : shannonEntropy sharpnessMeasure Pblk =
            shannonEntropy sharpnessMeasure (partitionJoin sharpnessT3Action S P) := rfl
        linarith
      -- Divide by `M` and send `M → ∞`: `H(Q) ≤ H(Q | P)`.
      have hH_le : shannonEntropy sharpnessMeasure Q ≤ finCondEntropy sharpnessMeasure Q P := by
        have hdiv : ∀ M : ℕ, 1 ≤ M →
            shannonEntropy sharpnessMeasure Q ≤
              (L : ℝ) * (shannonEntropy sharpnessMeasure
                (partitionJoin sharpnessT3Action (folnerIntervalZ (M * L - 1)) P) /
                ((folnerIntervalZ (M * L - 1)).card : ℝ)) +
              finCondEntropy sharpnessMeasure Q P := by
          intro M hM
          have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
          have hcard : ((folnerIntervalZ (M * L - 1)).card : ℝ) = (M : ℝ) * (L : ℝ) := by
            rw [folnerIntervalZ_card]
            have hML : 1 ≤ M * L := Nat.mul_pos (by omega) hL_pos
            have : M * L - 1 + 1 = M * L := Nat.sub_add_cancel hML
            rw [this, Nat.cast_mul]
          have hLne : (L : ℝ) ≠ 0 := by positivity
          have hk := hkey M hM
          rw [hcard]
          have h1 : (L : ℝ) * (shannonEntropy sharpnessMeasure
              (partitionJoin sharpnessT3Action (folnerIntervalZ (M * L - 1)) P) /
              ((M : ℝ) * (L : ℝ))) =
            shannonEntropy sharpnessMeasure
              (partitionJoin sharpnessT3Action (folnerIntervalZ (M * L - 1)) P) / (M : ℝ) := by
            field_simp [hLne, hMpos.ne']
          rw [h1]
          have hmul : (M : ℝ) * shannonEntropy sharpnessMeasure Q ≤
              (M : ℝ) * (shannonEntropy sharpnessMeasure
                (partitionJoin sharpnessT3Action (folnerIntervalZ (M * L - 1)) P) / (M : ℝ) +
                finCondEntropy sharpnessMeasure Q P) := by
            rw [mul_add, mul_div_cancel₀ _ hMpos.ne']
            exact hk
          exact le_of_mul_le_mul_left hmul hMpos
        have hsub_tendsto : Tendsto (fun M : ℕ =>
            (L : ℝ) * (shannonEntropy sharpnessMeasure
              (partitionJoin sharpnessT3Action (folnerIntervalZ (M * L - 1)) P) /
              ((folnerIntervalZ (M * L - 1)).card : ℝ)) +
            finCondEntropy sharpnessMeasure Q P) atTop
            (nhds ((L : ℝ) * 0 + finCondEntropy sharpnessMeasure Q P)) := by
          have hidx : Tendsto (fun M : ℕ => M * L - 1) atTop atTop :=
            tendsto_atTop_atTop.mpr fun K => ⟨K + 1, fun M hM => by
              have : (K + 1) * 1 ≤ M * L := Nat.mul_le_mul hM hL_pos
              omega⟩
          exact ((hlim0.comp hidx).const_mul (L : ℝ)).add_const _
        rw [mul_zero, zero_add] at hsub_tendsto
        exact ge_of_tendsto hsub_tendsto (Filter.eventually_atTop.mpr ⟨1, hdiv⟩)
      have hH_ge : finCondEntropy sharpnessMeasure Q P ≤ shannonEntropy sharpnessMeasure Q := by
        unfold finCondEntropy
        linarith [shannonEntropy_pair_le_add (μ := sharpnessMeasure)
          (fun a => hP (measurableSet_singleton a)) (fun b => hQ_meas (measurableSet_singleton b))]
      have hHeq : shannonEntropy sharpnessMeasure (fun x => (P x, Q x)) =
          shannonEntropy sharpnessMeasure P + shannonEntropy sharpnessMeasure Q := by
        have h := le_antisymm hH_ge hH_le
        unfold finCondEntropy at h
        linarith
      intro a
      have hind := indep_of_shannonEntropy_pair_eq_add
        (fun a => hP (measurableSet_singleton a)) (fun b => hQ_meas (measurableSet_singleton b))
        hHeq a true
      have hQtrue : Q ⁻¹' {true} = C := by ext x; simp [Q]
      simpa [hQtrue] using hind
    · -- `I = ∅`: `C` is either `∅` or `univ`, trivially independent of `P`.
      have hIempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      intro a
      by_cases hE : (fun i : I => (false, false)) ∈ E
      · have hC : C = Set.univ := by
          ext x
          have hfun : (fun i : I => sharpnessZipEquiv x i.1) = (fun i : I => (false, false)) := by
            funext ⟨i, hi⟩; rw [hIempty] at hi; exact absurd hi (Finset.notMem_empty i)
          simp [C, hfun, hE]
        simp [hC, probReal_univ]
      · have hC : C = ∅ := by
          ext x
          have hfun : (fun i : I => sharpnessZipEquiv x i.1) = (fun i : I => (false, false)) := by
            funext ⟨i, hi⟩; rw [hIempty] at hi; exact absurd hi (Finset.notMem_empty i)
          simp [C, hfun, hE]
        simp [hC]
  -- Step 3: Extend independence from finite cylinders to all measurable sets via π-λ induction.
  intro a
  have hPa_meas : MeasurableSet (P ⁻¹' {a}) := hP (measurableSet_singleton a)
  let cyls : Set (Set SharpnessSpace) :=
    {C | ∃ (I : Finset ℤ) (E : Set (I → Bool × Bool)),
      C = (fun x (i : I) => sharpnessZipEquiv x i.1) ⁻¹' E}
  have hpi : IsPiSystem cyls := by
    rintro C₁ ⟨I₁, E₁, rfl⟩ C₂ ⟨I₂, E₂, rfl⟩ _
    classical
    refine ⟨I₁ ∪ I₂, {f | (fun i : I₁ => f ⟨i.1, Finset.mem_union_left I₂ i.2⟩) ∈ E₁ ∧
      (fun i : I₂ => f ⟨i.1, Finset.mem_union_right I₁ i.2⟩) ∈ E₂}, ?_⟩
    ext x; simp
  have hgen : (inferInstance : MeasurableSpace SharpnessSpace) = MeasurableSpace.generateFrom cyls := by
    apply le_antisymm
    · have hzip_eq : (inferInstance : MeasurableSpace SharpnessSpace) =
          MeasurableSpace.comap sharpnessZipEquiv inferInstance := by
        apply le_antisymm
        · intro s hs
          refine ⟨sharpnessZipEquiv.symm ⁻¹' s, sharpnessZipEquiv.measurable_invFun hs, by ext x; simp⟩
        · exact sharpnessZipEquiv.measurable.comap_le
      rw [hzip_eq]
      have hpi_meas : (inferInstance : MeasurableSpace (ℤ → Bool × Bool)) =
          ⨆ i : ℤ, MeasurableSpace.comap (fun y : ℤ → Bool × Bool => y i) inferInstance := rfl
      rw [hpi_meas, MeasurableSpace.comap_iSup]
      refine iSup_le fun i => ?_
      rw [MeasurableSpace.comap_comp]
      intro s hs
      obtain ⟨U, _, rfl⟩ := hs
      refine MeasurableSpace.measurableSet_generateFrom ?_
      exact ⟨{i}, {f | f ⟨i, Finset.mem_singleton_self i⟩ ∈ U}, by ext x; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro C ⟨I, E, rfl⟩
      exact (measurable_pi_iff.mpr fun i : I =>
        (measurable_pi_apply i.1).comp sharpnessZipEquiv.measurable) MeasurableSet.of_discrete
  have hall : ∀ s, MeasurableSet s →
      sharpnessMeasure (P ⁻¹' {a} ∩ s) =
        sharpnessMeasure (P ⁻¹' {a}) * sharpnessMeasure s := by
    intro s hs
    refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro C ⟨I, E, rfl⟩
      have hreal := hind_cyl I E a
      have h1 : (sharpnessMeasure (P ⁻¹' {a} ∩ (fun x (i : I) => sharpnessZipEquiv x i.1) ⁻¹' E)).toReal =
          (sharpnessMeasure (P ⁻¹' {a}) *
            sharpnessMeasure ((fun x (i : I) => sharpnessZipEquiv x i.1) ⁻¹' E)).toReal := by
        rw [ENNReal.toReal_mul]
        exact hreal
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp h1
    · intro t ht ht_eq
      have hdisj_t : Disjoint (P ⁻¹' {a} ∩ tᶜ) (P ⁻¹' {a} ∩ t) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; exact hx1.2 hx2.2
      have hunion_t : (P ⁻¹' {a} ∩ tᶜ) ∪ (P ⁻¹' {a} ∩ t) = P ⁻¹' {a} := by
        ext x; by_cases hx : x ∈ t <;> simp [hx]
      have h1 : sharpnessMeasure (P ⁻¹' {a} ∩ tᶜ) + sharpnessMeasure (P ⁻¹' {a} ∩ t) =
          sharpnessMeasure (P ⁻¹' {a}) := by
        rw [← measure_union hdisj_t (hPa_meas.inter ht), hunion_t]
      have h2 : sharpnessMeasure tᶜ + sharpnessMeasure t = 1 := by
        rw [measure_compl ht (measure_ne_top _ _), measure_univ, tsub_add_cancel_of_le prob_le_one]
      have h3 : sharpnessMeasure (P ⁻¹' {a} ∩ tᶜ) + sharpnessMeasure (P ⁻¹' {a}) * sharpnessMeasure t =
          sharpnessMeasure (P ⁻¹' {a}) * sharpnessMeasure tᶜ +
            sharpnessMeasure (P ⁻¹' {a}) * sharpnessMeasure t := by
        rw [← mul_add, h2, mul_one, ← ht_eq, h1]
      exact (ENNReal.add_left_inj (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp h3
    · intro f hdisj hf hf_eq
      rw [Set.inter_iUnion,
        measure_iUnion (fun i j hij => (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right)
          (fun i => hPa_meas.inter (hf i)),
        measure_iUnion hdisj hf, ← ENNReal.tsum_mul_left]
      exact tsum_congr hf_eq
  have hself := hall (P ⁻¹' {a}) hPa_meas
  rw [Set.inter_self] at hself
  have hself_real : sharpnessMeasure.real (P ⁻¹' {a}) =
      sharpnessMeasure.real (P ⁻¹' {a}) * sharpnessMeasure.real (P ⁻¹' {a}) := by
    simp only [Measure.real, ← ENNReal.toReal_mul, ← hself]
  have hsq : sharpnessMeasure.real (P ⁻¹' {a}) = 0 ∨ sharpnessMeasure.real (P ⁻¹' {a}) = 1 := by
    have : sharpnessMeasure.real (P ⁻¹' {a}) * (sharpnessMeasure.real (P ⁻¹' {a}) - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · left; exact h0
    · right; linarith
  rcases hsq with h0 | h1
  · left
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  · right
    exact (ENNReal.toReal_eq_one_iff _).mp h1

/-- The σ-algebra of measurable sets on `SharpnessSpace` having measure `0` or `1`. -/
private def sharpnessZeroOneSigma : MeasurableSpace SharpnessSpace where
  MeasurableSet' t := MeasurableSet t ∧ (sharpnessMeasure t = 0 ∨ sharpnessMeasure t = 1)
  measurableSet_empty := ⟨MeasurableSet.empty, Or.inl measure_empty⟩
  measurableSet_compl t := fun ⟨ht, h01⟩ => by
    refine ⟨ht.compl, ?_⟩
    rw [measure_compl ht (measure_ne_top _ _), measure_univ]
    rcases h01 with h0 | h1
    · right; simp [h0]
    · left; simp [h1]
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion (fun i => (hf i).1), ?_⟩
    by_cases hex : ∃ i, sharpnessMeasure (f i) = 1
    · right
      obtain ⟨i, hi⟩ := hex
      exact le_antisymm prob_le_one (hi ▸ measure_mono (Set.subset_iUnion f i))
    · left
      push Not at hex
      have hall0 : ∀ i, sharpnessMeasure (f i) = 0 := fun i =>
        ((hf i).2).resolve_right (hex i)
      exact measure_iUnion_null hall0

private lemma dynEntropyAlong_congr_decEq {G : Type*} [CommGroup G] (d₁ d₂ : DecidableEq G)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (α : AbelianMPS G X μ)
    (F : ℕ → Finset G) {ι : Type*} [Fintype ι] (P : X → ι) :
    @dynEntropyAlong G _ d₁ X _ μ α F ι _ P = @dynEntropyAlong G _ d₂ X _ μ α F ι _ P := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma isFolnerSeq_congr_decEq {G : Type*} [CommGroup G] (d₁ d₂ : DecidableEq G)
    (F : ℕ → Finset G) :
    @IsFolnerSeq G _ d₁ F ↔ @IsFolnerSeq G _ d₂ F := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- The one-dimensional Pinsker factor `Π(T₃)` of the Bernoulli shift `T₃ = S × Q` is trivial:
every measurable set in `pinskerFactor sharpnessT3Action` has measure `0` or `1`. -/
theorem pinskerFactor_sharpnessT3_trivial {s : Set SharpnessSpace}
    (hs : MeasurableSet[pinskerFactor sharpnessT3Action] s) :
    sharpnessMeasure s = 0 ∨ sharpnessMeasure s = 1 := by
  have hle : pinskerFactor sharpnessT3Action ≤ sharpnessZeroOneSigma := by
    unfold pinskerFactor
    split_ifs with hfin
    · exact absurd hfin (not_finite_iff_infinite.mpr inferInstance)
    · refine iSup_le fun n => iSup_le fun P => iSup_le fun hP => iSup_le fun hzero => ?_
      rintro _ ⟨U, -, rfl⟩
      have hzero' : ∀ F : ℕ → Finset (Multiplicative ℤ), IsFolnerSeq F →
          dynEntropyAlong sharpnessT3Action F P = 0 := fun F hF => by
        rw [dynEntropyAlong_congr_decEq inferInstance (fun a b => Classical.propDecidable (a = b))]
        exact hzero F ((isFolnerSeq_congr_decEq inferInstance
          (fun a b => Classical.propDecidable (a = b)) F).mp hF)
      have : DecidablePred (· ∈ U) := Classical.decPred _
      let Ufin : Finset (Fin n) := Finset.univ.filter (· ∈ U)
      have hpre : P ⁻¹' U = ⋃ a ∈ (Ufin : Set (Fin n)), P ⁻¹' {a} := by
        ext x; simp [Ufin]
      refine ⟨hP MeasurableSet.of_discrete, ?_⟩
      rw [hpre]
      by_cases hex : ∃ a ∈ (Ufin : Set (Fin n)), sharpnessMeasure (P ⁻¹' {a}) = 1
      · right
        obtain ⟨a, ha, h1⟩ := hex
        exact le_antisymm prob_le_one
          (h1 ▸ measure_mono (Set.subset_biUnion_of_mem (u := fun b => P ⁻¹' {b}) ha))
      · left
        push Not at hex
        rw [MeasureTheory.measure_biUnion_null_iff Ufin.countable_toSet]
        intro a ha
        exact (zero_or_one_of_dynEntropy_sharpnessT3_eq_zero hP hzero' a).resolve_right (hex a ha)
  exact (hle s hs).2

/-- Conditional expectation of `f₃` given the one-dimensional Pinsker factor `Π(T₃)` vanishes a.e. -/
theorem sharpness_condExp_pinskerT3_eq_zero :
    sharpnessMeasure[sharpnessF3 | pinskerFactor sharpnessT3Action] =ᵐ[sharpnessMeasure] 0 := by
  have hle : pinskerFactor sharpnessT3Action ≤ (inferInstance : MeasurableSpace SharpnessSpace) := by
    unfold pinskerFactor
    split_ifs
    · exact le_rfl
    · exact iSup_le fun _ => iSup_le fun P => iSup_le fun hP => iSup_le fun _ =>
        fun _ ⟨_, _, h⟩ => h ▸ hP MeasurableSet.of_discrete
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle integrable_sharpnessF3
    (fun _ _ _ => integrableOn_zero) ?_ stronglyMeasurable_zero.aestronglyMeasurable).symm
  intro s hs _
  rw [integral_zero]
  rcases pinskerFactor_sharpnessT3_trivial hs with h0 | h1
  · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  · have hcompl : sharpnessMeasure sᶜ = 0 := by
      rw [measure_compl (hle s hs) (measure_ne_top _ _), measure_univ, h1, tsub_self]
    have hae : (s : Set SharpnessSpace) =ᵐ[sharpnessMeasure] Set.univ := by
      rw [MeasureTheory.ae_eq_set]
      exact ⟨by simp, by rw [← Set.compl_eq_univ_sdiff]; exact hcompl⟩
    rw [setIntegral_congr_set hae, setIntegral_univ, integral_sharpnessF3]

end PinskerTriviality

/-! ### 6. Bundled statement of Theorem 6(b) -/

/-- **Theorem 6(b) (`thm:mixing`(b), sharpness of `l`-transversality):**
On `X = Bool^ℤ × Bool^ℤ` with fair Bernoulli product measure and commuting `ℤ^2`-action
`T₁ = S × id`, `T₂ = id × Q`, `T₃ = S × Q`, the homomorphism `φ(a, b) = b` violates
`l`-transversality at slot `l = 2` (`T₃`) at the single index `1` (`T₂`), admits the full
`ℤ^2`-covariant `φ`-filtration `sharpnessFiltration` with tail `F_{-∞} = B(X₁)` (mod null sets),
and the sign functions `f₁, f₂, f₃` satisfy `E[f₃ | F_{-∞}] = 0` a.e., `E[f₃ | Π(T₃)] = 0` a.e.,
while `f₁(T₁^n x) f₂(T₂^n x) f₃(T₃^n x) = 1` identically for all `n ∈ ℤ` and `x ∈ X`. -/
theorem theorem6b_sharpness :
    (¬ IsLTransverse sharpnessGens 2 sharpnessPhi) ∧
    sharpnessFiltration.join = (inferInstance : MeasurableSpace SharpnessSpace) ∧
    (∀ s, MeasurableSet[sharpnessFiltration.tail] s →
      ∃ A : Set ShiftSpace, MeasurableSet A ∧ s =ᵐ[sharpnessMeasure] Prod.fst ⁻¹' A) ∧
    (sharpnessMeasure[sharpnessF3 | sharpnessFiltration.tail] =ᵐ[sharpnessMeasure] 0) ∧
    (sharpnessMeasure[sharpnessF3 | pinskerFactor sharpnessT3Action] =ᵐ[sharpnessMeasure] 0) ∧
    (∀ n : ℤ, ∀ x : SharpnessSpace,
      sharpnessF1 (zpowMap sharpnessT1 n x) *
        sharpnessF2 (zpowMap sharpnessT2 n x) *
        sharpnessF3 (zpowMap sharpnessT3 n x) = 1) :=
  ⟨sharpness_not_isLTransverse,
   sharpnessFiltration_join_eq_top,
   fun _ hs => sharpnessFiltration_tail_eq_fst_ae hs,
   sharpness_condExp_tail_eq_zero,
   sharpness_condExp_pinskerT3_eq_zero,
   sharpness_prod_eq_one⟩

end BoxGowers
