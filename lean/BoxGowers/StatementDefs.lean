-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoxGowers.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# BoxGowers.StatementDefs — Lightweight auxiliary definitions for the paper statements

Pure, proof-independent definitions shared by `Challenge.lean` and `BoxGowers.Paper.Statements`
so that `Challenge.lean` imports only `BoxGowers.Defs` and `BoxGowers.StatementDefs` (zero proof
modules). All definitions live in `namespace BoxGowers.Paper` to avoid any name collision with
internal definitions in `BoxGowers.Proofs.*`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

set_option warn.classDefReducibility false

namespace BoxGowers.Paper

/-! ### 1. Finite-interval correlation average (Lemma 7(c), display (15)) -/

/-- The finite-interval `r`-fold correlation average appearing in display (15) (`eq:hkcond`). -/
noncomputable def paperHkCorrAvg (r H N : ℕ) (a : ℤ → ℂ) : ℝ :=
  ((1 : ℝ) / (H : ℝ) ^ r) *
    ∑ h : Fin r → Fin H,
      ‖((1 : ℂ) / (N : ℂ)) *
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          iterSeqMulDiff (fun j => (h j : ℤ)) a n‖

/-! ### 2. Symmetric edge covariance weight (Lemma 10, display (24)) -/

/-- Symmetric `Sym2`-lift of a covariance matrix `cov : V → V → ℝ`. -/
noncomputable def paperCovEdge {V : Type*} (cov : V → V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u w => (cov u w + cov w u) / 2,
    fun u w => congrArg (· / 2) (add_comm (cov u w) (cov w u))⟩

/-! ### 3. Quantitative multiple mixing and dense mean-zero span (Theorem 6(a), display (1.11)) -/

/-- Quantitative `2^{s + k + 1}`-mixing bound (display (1.11)) on a set `𝒟` of functions
for a `ℤ^r`-action `actX`. -/
def paperHasQuantMixing {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ) (k s : ℕ)
    (𝒟 : Set (X → ℂ)) : Prop :=
  ∀ f ∈ 𝒟, ∃ C_f β : ℝ, 0 ≤ C_f ∧ ((2 : ℕ) : ℝ) ^ k < β ∧
    ∀ (F : Finset (Fin r → ℤ)), F.card = 2 ^ (s + (k + 1)) →
      ∀ (sgn : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ u ∈ F, parityConj (sgn u) (f (actX.act (Multiplicative.ofAdd u) x)) ∂μ‖ ≤
          C_f * (Real.log (((2 : ℕ) : ℝ) + (minSep F : ℝ))) ^ (-β)

/-- `𝒟` consists of bounded measurable mean-zero functions whose finite linear span is
`L^2`-dense in bounded measurable mean-zero functions on `(X, μ)`. -/
def paperHasDenseMeanZeroSpan {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (𝒟 : Set (X → ℂ)) : Prop :=
  (∀ g ∈ 𝒟, Measurable g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧ ∫ x, g x ∂μ = 0) ∧
  ∀ (f : X → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → ∫ x, f x ∂μ = 0 →
    ∀ ε : ℝ, 0 < ε →
      ∃ (t : ℕ) (c : Fin t → ℂ) (g : Fin t → X → ℂ),
        (∀ i, g i ∈ 𝒟) ∧
        ∫ x, ‖f x - ∑ i : Fin t, c i * g i x‖ ^ 2 ∂μ ≤ ε ^ 2

/-! ### 4. Natural extension primitives and uniform Bernoulli measure (Theorem 4(a) & 6(b)) -/

/-- Canonical subspace measurable structure on `NaturalExtSpace Φ`. -/
instance (priority := 1100) paperInstMeasurableSpaceNaturalExtSpace
    {X₀ : Type*} [MeasurableSpace X₀] (Φ : X₀ → X₀) :
    MeasurableSpace (NaturalExtSpace Φ) :=
  Subtype.instMeasurableSpace

/-- Tail σ-algebra `T(Φ) = ⋂_{m ∈ ℕ} Φ^{-m} B₀` of an endomorphism `Φ : X₀ → X₀`. -/
def paperEndoTailSigma {X₀ : Type*} [mX₀ : MeasurableSpace X₀] (Φ : X₀ → X₀) :
    MeasurableSpace X₀ :=
  ⨅ m : ℕ, MeasurableSpace.comap (Φ^[m]) mX₀

/-- Coordinate projection `π_r((x_n)) = x_r` on `NaturalExtSpace Φ`. -/
def paperNatExtProj {X₀ : Type*} {Φ : X₀ → X₀} (r : ℤ) (x : NaturalExtSpace Φ) : X₀ :=
  x.1 r

/-- Canonical time-shift automorphism `Φ̃` on `NaturalExtSpace Φ`. -/
def paperNatExtPhi {X₀ : Type*} [MeasurableSpace X₀] (Φ : X₀ → X₀) :
    NaturalExtSpace Φ ≃ᵐ NaturalExtSpace Φ where
  toFun x := ⟨fun t => x.1 (t + 1), fun n => x.2 (n + 1)⟩
  invFun x :=
    ⟨fun t => x.1 (t - 1), fun n =>
      (x.2 (n - 1)).trans (congrArg x.1 ((sub_add_cancel n 1).trans (add_sub_cancel_right n 1).symm))⟩
  left_inv x := Subtype.ext (funext fun t => congrArg x.1 (sub_add_cancel t 1))
  right_inv x := Subtype.ext (funext fun t => congrArg x.1 (add_sub_cancel_right t 1))
  measurable_toFun :=
    (measurable_pi_iff.mpr fun t =>
      (measurable_pi_apply (t + 1)).comp
        (measurable_subtypeVal : Measurable (Subtype.val : NaturalExtSpace Φ → ℤ → X₀))).subtype_mk
  measurable_invFun :=
    (measurable_pi_iff.mpr fun t =>
      (measurable_pi_apply (t - 1)).comp
        (measurable_subtypeVal : Measurable (Subtype.val : NaturalExtSpace Φ → ℤ → X₀))).subtype_mk

/-- Coordinatewise lift `h̃` of an automorphism `h : X₀ ≃ᵐ X₀` commuting with `Φ`. -/
def paperNatExtLiftAut {X₀ : Type*} [MeasurableSpace X₀] {Φ : X₀ → X₀}
    (h : X₀ ≃ᵐ X₀) (hcomm : ∀ x : X₀, Φ (h x) = h (Φ x)) :
    NaturalExtSpace Φ ≃ᵐ NaturalExtSpace Φ where
  toFun x := ⟨fun n => h (x.1 n), fun n => (hcomm (x.1 n)).trans (congrArg h (x.2 n))⟩
  invFun x :=
    ⟨fun n => h.symm (x.1 n), fun n =>
      h.injective
        ((hcomm (h.symm (x.1 n))).symm.trans
          ((congrArg Φ (h.apply_symm_apply (x.1 n))).trans
            ((x.2 n).trans (h.apply_symm_apply (x.1 (n + 1))).symm)))⟩
  left_inv x := Subtype.ext (funext fun n => h.symm_apply_apply (x.1 n))
  right_inv x := Subtype.ext (funext fun n => h.apply_symm_apply (x.1 n))
  measurable_toFun :=
    (measurable_pi_iff.mpr fun n =>
      h.measurable.comp ((measurable_pi_apply n).comp
        (measurable_subtypeVal : Measurable (Subtype.val : NaturalExtSpace Φ → ℤ → X₀)))).subtype_mk
  measurable_invFun :=
    (measurable_pi_iff.mpr fun n =>
      h.symm.measurable.comp ((measurable_pi_apply n).comp
        (measurable_subtypeVal : Measurable (Subtype.val : NaturalExtSpace Φ → ℤ → X₀)))).subtype_mk

/-- Uniform probability measure `m_A = |A|⁻¹ • Measure.count` on a finite type `A`. -/
noncomputable def paperUnifMeasure (A : Type*) [Fintype A] [MeasurableSpace A] : Measure A :=
  (Fintype.card A : ℝ≥0∞)⁻¹ • Measure.count

/-- Uniform Bernoulli product probability measure `m_A^{⊗ ℤ}` on `ℤ → A`. -/
noncomputable def paperBernoulliMeasure (A : Type*) [Fintype A] [MeasurableSpace A] :
    Measure (ℤ → A) :=
  Measure.infinitePi (fun _ : ℤ => paperUnifMeasure A)

/-! ### 5. 1D directional entropy (Theorem 5(b), `r = 1`) -/

/-- Directional entropy `h(T^v, P)` of a `ℤ`-action (`Fin 1 → ℤ`) along any step `v : Fin 1 → ℤ`. -/
noncomputable def paperDirEntropy1D {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS (Multiplicative (Fin 1 → ℤ)) X μ) (v : Fin 1 → ℤ)
    {ι : Type*} [Fintype ι] (P : X → ι) : ℝ :=
  limsup (fun N : ℕ =>
    if N = 0 then (0 : ℝ)
    else shannonEntropy μ
      (partitionJoin α ((Finset.range N).image fun j : ℕ => Multiplicative.ofAdd ((j : ℤ) • v)) P) /
      (N : ℝ)) atTop

/-! ### 6. Adapted-coordinate Laurent polynomial form and algebraic dual (Theorem 4(b)) -/

/-- Additive inclusion `ℤ^d ↪ ℤ^{d+1}` appending `0` in the last coordinate. -/
def paperSnocZeroAddHom (d : ℕ) : (Fin d → ℤ) →+ (Fin (d + 1) → ℤ) where
  toFun v := Fin.snoc (α := fun _ => ℤ) v 0
  map_zero' :=
    funext fun i =>
      Fin.lastCases (Fin.snoc_last (α := fun _ => ℤ) (0 : ℤ) (0 : Fin d → ℤ))
        (fun j => Fin.snoc_castSucc (α := fun _ => ℤ) (0 : ℤ) (0 : Fin d → ℤ) j) i
  map_add' v w :=
    funext fun i =>
      Fin.lastCases
        ((Fin.snoc_last (α := fun _ => ℤ) (0 : ℤ) (v + w)).trans
          ((add_zero (0 : ℤ)).symm.trans
            (congrArg₂ (· + ·) (Fin.snoc_last (α := fun _ => ℤ) (0 : ℤ) v).symm
              (Fin.snoc_last (α := fun _ => ℤ) (0 : ℤ) w).symm)))
        (fun j =>
          (Fin.snoc_castSucc (α := fun _ => ℤ) (0 : ℤ) (v + w) j).trans
            (congrArg₂ (· + ·) (Fin.snoc_castSucc (α := fun _ => ℤ) (0 : ℤ) v j).symm
              (Fin.snoc_castSucc (α := fun _ => ℤ) (0 : ℤ) w j).symm))
        i

/-- Coordinate vector `(0, …, 0, n) ∈ ℤ^{d+1}` supported in the last coordinate. -/
def paperLastBasisVec (d : ℕ) (n : ℤ) : Fin (d + 1) → ℤ :=
  Fin.snoc (α := fun _ => ℤ) (0 : Fin d → ℤ) n

/-- Ring inclusion `R_d = K[u_1^{±1}, …, u_d^{±1}] ↪ R_{d+1}` in the first `d` variables. -/
noncomputable def paperLiftLaurentHom (K : Type*) [CommRing K] (d : ℕ) :
    LaurentRing K d →+* LaurentRing K (d + 1) :=
  AddMonoidAlgebra.mapDomainRingHom K (paperSnocZeroAddHom d)

/-- Pure algebraic adapted-coordinate condition of Theorem 4(b):
`f = u_{d+1}^q * ∑_{j=0}^r f_j(u_1, …, u_d) u_{d+1}^j` with `r ≥ 1`, `IsUnit f_r`,
`f_0 ≠ 0`, and `¬IsUnit f_0`. -/
def paperIsAdaptedLaurentForm {K : Type*} [CommRing K] {d : ℕ}
    (f : LaurentRing K (d + 1)) : Prop :=
  ∃ (q : ℤ) (r : ℕ) (coeffs : Fin (r + 1) → LaurentRing K d),
    1 ≤ r ∧
    f = AddMonoidAlgebra.single (paperLastBasisVec d q) 1 *
          ∑ j : Fin (r + 1),
            paperLiftLaurentHom K d (coeffs j) *
              AddMonoidAlgebra.single (paperLastBasisVec d (j.1 : ℤ)) 1 ∧
    IsUnit (coeffs (Fin.last r)) ∧
    coeffs 0 ≠ 0 ∧
    ¬ IsUnit (coeffs 0)

/-- Compact Pontryagin dual `PontryaginDual (Multiplicative M)` with discrete topology on `M`. -/
abbrev paperAlgDualSpace (M : Type*) [AddCommGroup M] :=
  @PontryaginDual (Multiplicative M) _ ⊥

/-- Negated last-coordinate homomorphism `(-φ)(v) = -v_d` on `ℤ^{d+1}`. -/
def paperNegLastCoordHom (d : ℕ) : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ)) where
  toFun g := -((Multiplicative.toAdd g) (Fin.last d))
  map_mul' g h :=
    (congrArg Neg.neg (congrFun (toAdd_mul g h) (Fin.last d))).trans
      (neg_add ((Multiplicative.toAdd g) (Fin.last d)) ((Multiplicative.toAdd h) (Fin.last d)))

end BoxGowers.Paper
