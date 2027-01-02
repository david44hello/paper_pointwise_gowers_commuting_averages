/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# BoxGowers.Defs — Core definitions for the paper

All shared definitions for:
"Finite-Scale Box Seminorms Control Gowers Uniformity for Commuting Maps"
(v1, Zenodo 25839070, commit 7f54efc4b1985bc888c1ec81c6f9364de5a04fbf).

External published results used by the paper are stated cleanly as explicit `Prop`
hypotheses (no custom axioms):
- `HostKraLocalCriterion`: Host–Kra (*J. Anal. Math.* 108 (2009), Prop. 2.2, Def. 2.3, Cor. 2.14).
- `LeibmanNilsequenceConvergence`: Leibman (*ETDS* 25 (2005), Theorem A).
-/

@[expose] public section

open scoped BigOperators Manifold ContDiff
open MeasureTheory Filter Topology

set_option warn.classDefReducibility false

namespace BoxGowers

/-! ### 1. Parity conjugation, multiplicative differences, and finite-interval Gowers norms -/

/-- Complex conjugation iterated `m` times: `C^m z = z` if `m` is even, `conj z` if `m` is odd. -/
def parityConj (m : ℕ) (z : ℂ) : ℂ :=
  if Even m then z else starRingEnd ℂ z

/-- Hamming weight `|ε| = ∑_j ε_j` of a cube vertex `ε ∈ {0, 1}^r`. -/
def cubeWeight {r : ℕ} (ε : Fin r → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin r => ε j = true).card

/-- Dot product `ε · h = ∑_j ε_j h_j` for `ε ∈ {0, 1}^r` and `h ∈ ℤ^r`. -/
def cubeDot {r : ℕ} (ε : Fin r → Bool) (h : Fin r → ℤ) : ℤ :=
  ∑ j : Fin r, if ε j then h j else 0

/-- Single multiplicative difference `(Δ_h a)(n) = a(n) * conj(a(n + h))`. -/
def seqMulDiff (h : ℤ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  a n * starRingEnd ℂ (a (n + h))

/-- `r`-fold multiplicative difference `(Δ_{h_1} ⋯ Δ_{h_r} a)(n)`. -/
def iterSeqMulDiff {r : ℕ} (h : Fin r → ℤ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∏ ε : Fin r → Bool, parityConj (cubeWeight ε) (a (n + cubeDot ε h))

/-- Integer iterate `T^n` of a measurable automorphism `T : X ≃ᵐ X`. -/
def zpowMap {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℤ) : X → X :=
  fun x => (T.toEquiv ^ n) x

/-- Canonical product `∏_{j=0}^{r-1} S_j^{v_j}` in `Equiv.Perm X`. -/
def composeShifts {X : Type*} [MeasurableSpace X] {r : ℕ}
    (S : Fin r → X ≃ᵐ X) (v : Fin r → ℤ) : Equiv.Perm X :=
  (List.finRange r).foldr (fun j acc => ((S j).toEquiv ^ v j) * acc) 1

/-- Single multiplicative difference `(Δ_T^h f)(x) = f(x) * conj(f(T^h x))`. -/
def mapMulDiff {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (h : ℤ) (f : X → ℂ) (x : X) : ℂ :=
  f x * starRingEnd ℂ (f (zpowMap T h x))

/-- `r`-fold multiplicative difference `(Δ_{S_1}^{h_1} ⋯ Δ_{S_r}^{h_r} f)(x)`. -/
def iterMapMulDiff {X : Type*} [MeasurableSpace X] {r : ℕ}
    (S : Fin r → X ≃ᵐ X) (h : Fin r → ℤ) (f : X → ℂ) (x : X) : ℂ :=
  ∏ ε : Fin r → Bool,
    parityConj (cubeWeight ε) (f (composeShifts S (fun j => if ε j then h j else 0) x))

/-- Truncation `ã_N(n) = a(n) * 1_{[1,N]}(n)` of a sequence `a : ℤ → ℂ`. -/
def truncSeq (N : ℕ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  if 1 ≤ n ∧ n ≤ (N : ℤ) then a n else 0

/-- Predicate asserting `supp(a) ⊆ [1, N]`. -/
def IsSupportedOnIcc (N : ℕ) (a : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, ¬(1 ≤ n ∧ n ≤ (N : ℤ)) → a n = 0

/-- The `2^r`-linear finite-interval Gowers inner product on `[1, N]`. -/
noncomputable def gowersInner {r : ℕ} (N : ℕ) (f : (Fin r → Bool) → ℤ → ℂ) : ℂ :=
  if N = 0 then 0
  else
    ((1 : ℂ) / (N : ℂ) ^ (r + 1)) *
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∏ ε : Fin r → Bool, parityConj (cubeWeight ε) (f ε (n + cubeDot ε (fun j => (h j).1)))

/-- The `2^r`-th power `‖a‖_{U^r([1,N])}^{2^r}` from display (1.2). -/
noncomputable def gowersPow (r N : ℕ) (a : ℤ → ℂ) : ℂ :=
  if N = 0 ∨ r = 0 then 0
  else if r = 1 then
    ((‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖ ^ 2 : ℝ) : ℂ)
  else
    gowersInner N (fun _ : Fin r → Bool => a)

/-- Normalized finite-interval Gowers uniformity seminorm `‖a‖_{U^r([1,N])}` (display (1.2)). -/
noncomputable def gowersNorm (r N : ℕ) (a : ℤ → ℂ) : ℝ :=
  if N = 0 ∨ r = 0 then 0
  else if r = 1 then
    ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖
  else
    ((gowersPow r N a).re) ^ ((1 : ℝ) / (2 ^ r : ℝ))

/-- Complex character `e(t) = exp(2π i t)`. -/
noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-! ### 2. Nilmanifolds, nilsequences, and published classical inputs `[HK]` & `[Leibman]` -/

/-- A compact `s`-step nilmanifold `G / Γ` with translating element `g` and basepoint `x₀`. -/
structure Nilmanifold (s : ℕ) where
  dim : ℕ
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [t2 : T2Space G]
  [secondCountable : SecondCountableTopology G]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin dim)) G]
  [lie : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ G]
  step_le : Subgroup.upperCentralSeries G s = ⊤
  Γ : Subgroup G
  [discrete : DiscreteTopology Γ]
  [cocompact : CompactSpace (G ⧸ Γ)]
  g : G
  x₀ : G

attribute [instance] Nilmanifold.group Nilmanifold.top Nilmanifold.t2
  Nilmanifold.secondCountable Nilmanifold.charted Nilmanifold.lie
  Nilmanifold.discrete Nilmanifold.cocompact

/-- A basic `s`-step nilsequence (`s ≥ 1`, `[HK, Definition 1.2]`). -/
def IsBasicNilsequence (s : ℕ) (w : ℤ → ℂ) : Prop :=
  1 ≤ s ∧ ∃ (M : Nilmanifold s) (F : C(M.G ⧸ M.Γ, ℂ)),
    ∀ n : ℤ, w n = F (QuotientGroup.mk (M.g ^ n * M.x₀))

/-- An `s`-step nilsequence (`s ≥ 1`): uniform limit on `ℤ` of basic `s`-step nilsequences. -/
def IsStepNilsequence (s : ℕ) (w : ℤ → ℂ) : Prop :=
  1 ≤ s ∧ ∀ ε : ℝ, 0 < ε → ∃ v : ℤ → ℂ, IsBasicNilsequence s v ∧ ∀ n : ℤ, ‖w n - v n‖ < ε

/-- A nilsequence: an `s`-step nilsequence for some `s ≥ 1`. -/
def IsNilsequence (w : ℤ → ℂ) : Prop :=
  ∃ s : ℕ, IsStepNilsequence s w

/-- Property `P(r)` of Host–Kra (`[HK, Definition 2.1]`) along a sequence of intervals `[1, N_j]`. -/
def HasPropertyP (r : ℕ) (Nseq : ℕ → ℕ) (a : ℤ → ℂ) (c : (Fin r → ℤ) → ℂ) : Prop :=
  StrictMono Nseq ∧ (∀ j, 1 ≤ Nseq j) ∧
    ∀ h : Fin r → ℤ,
      Tendsto (fun j : ℕ =>
        ((1 : ℂ) / (Nseq j : ℂ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (Nseq j : ℤ), iterSeqMulDiff h a n)
        atTop (nhds (c h))

/-- **Cited published input `[HK]`** (Host–Kra, *J. Anal. Math.* 108 (2009),
Proposition 2.2, Definition 2.3, and Corollary 2.14):
for every `r ≥ 2`, every `1`-bounded sequence `a` satisfying `P(r)` along `([1, N_j])` with
correlation limits `c_h`, the local seminorm limit `L = lim_{H→∞} H^{-r} ∑_{h ∈ [0,H)^r} c_h`
exists in `[0, ∞)` and for every `(r-1)`-step nilsequence `w` and every `δ > 0`,
`∃ C ≥ 0`, eventually `|N_j⁻¹ ∑_{n=1}^{N_j} a(n) w(n)| ≤ C * L^{1/2^r} + δ`. -/
def HostKraLocalCriterion : Prop :=
  ∀ (r : ℕ), 2 ≤ r →
  ∀ (a : ℤ → ℂ), (∀ n : ℤ, ‖a n‖ ≤ 1) →
  ∀ (Nseq : ℕ → ℕ) (c : (Fin r → ℤ) → ℂ), HasPropertyP r Nseq a c →
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun H : ℕ =>
        ((1 : ℂ) / (H : ℂ) ^ r) * ∑ h : Fin r → Fin H, c (fun j => (h j : ℤ)))
        atTop (nhds (L : ℂ)) ∧
      ∀ (w : ℤ → ℂ), IsStepNilsequence (r - 1) w →
      ∀ δ : ℝ, 0 < δ →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ᶠ j in atTop,
            ‖((1 : ℂ) / (Nseq j : ℂ)) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (Nseq j : ℤ), a n * w n‖
              ≤ C * L ^ ((1 : ℝ) / (2 ^ r : ℝ)) + δ

/-- **Cited published input `[Leibman]`** (Leibman, *ETDS* 25 (2005), Theorem A):
every basic `s`-step nilsequence has a convergent Cesàro average. -/
def LeibmanNilsequenceConvergence : Prop :=
  ∀ (s : ℕ) (w : ℤ → ℂ), IsBasicNilsequence s w →
    ∃ L : ℂ, Tendsto (fun N : ℕ =>
      ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n) atTop (nhds L)

/-! ### 3. Commuting maps, multiple ergodic averages, and unitary cocycles -/

/-- A commuting family of `k` invertible probability-preserving transformations. -/
structure CommutingMPS (X : Type*) [MeasurableSpace X] (μ : Measure X) (k : ℕ) where
  T : Fin k → X ≃ᵐ X
  mp : ∀ i : Fin k, MeasurePreserving (T i) μ μ
  comm : ∀ i j : Fin k, Commute (T i).toEquiv (T j).toEquiv

/-- The `k`-tuple of box directions `S_0 = T_l` and `S_{m+1} = T_l T_{l.succAbove m}^{-1}`. -/
def slotDirections {X : Type*} [MeasurableSpace X] {k : ℕ}
    (T : Fin (k + 1) → X ≃ᵐ X) (l : Fin (k + 1)) : Fin (k + 1) → X ≃ᵐ X :=
  Fin.cons (T l) (fun m : Fin k => (T (l.succAbove m)).symm.trans (T l))

/-- Cocycle iterate `A_n(x) = A(R^{n-1} x) ⋯ A(R x) A(x)` (display (1.3)). -/
def cocycleIterate {X : Type*} [MeasurableSpace X] {d : ℕ}
    (R : X ≃ᵐ X) (A : X → Matrix.unitaryGroup (Fin d) ℂ) :
    ℕ → X → Matrix.unitaryGroup (Fin d) ℂ
  | 0, _ => 1
  | n + 1, x => A (zpowMap R (n : ℤ) x) * cocycleIterate R A n x

/-- Untwisted product sequence `g_x(n) = ∏_m f_m(T_m^n x)` for `n ≥ 1` (and `0` for `n ≤ 0`). -/
def prodSeq {X : Type*} [MeasurableSpace X] {k : ℕ}
    (T : Fin k → X ≃ᵐ X) (f : Fin k → X → ℂ) (x : X) : ℤ → ℂ :=
  fun n => if 1 ≤ n then ∏ m : Fin k, f m (zpowMap (T m) n x) else 0

/-- One-ratio unitary-cocycle twisted sequence `g_x^{(A)}(n)` for `n ≥ 1` (and `0` for `n ≤ 0`). -/
def twistedProdSeq {X : Type*} [MeasurableSpace X] {k d : ℕ}
    (T : Fin k → X ≃ᵐ X) (i j : Fin k)
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (a b : Fin d)
    (f : Fin k → X → ℂ) (x : X) : ℤ → ℂ :=
  fun n =>
    if 1 ≤ n then
      let R : X ≃ᵐ X := (T j).symm.trans (T i)
      ((cocycleIterate R A n.toNat (zpowMap (T j) n x)).1 a b) *
        ∏ m : Fin k, f m (zpowMap (T m) n x)
    else 0

/-- Weighted multiple ergodic average `A_N(w; g) = N⁻¹ ∑_{n=1}^N w_n g(n)`. -/
noncomputable def multAvg (w : ℕ → ℂ) (g : ℤ → ℂ) (N : ℕ) : ℂ :=
  if N = 0 then 0
  else ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc 1 N, w n * g (n : ℤ)

/-- Constant `B_k = 2^{2^k - k - 1}` in Theorem 1(a). -/
def Bconst (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 ^ k - k - 1)

/-- Constant `D_{k,s}` in Theorem 1(a): `D_{1,s} = 1`, `D_{k,s} = 2^{(s+1)(2^{k-1}-1)} B_{k-1}`. -/
def Dconst (k s : ℕ) : ℝ :=
  if k ≤ 1 then 1
  else (2 : ℝ) ^ ((s + 1) * (2 ^ (k - 1) - 1)) * Bconst (k - 1)

/-! ### 4. Abelian group actions, `l`-transversality, and covariant filtrations -/

/-- A group homomorphism `φ : G → ℤ` from a multiplicative abelian group `G`. -/
structure GroupHomZ (G : Type*) [CommGroup G] where
  toFun : G → ℤ
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g + toFun h

instance {G : Type*} [CommGroup G] : CoeFun (GroupHomZ G) (fun _ => G → ℤ) :=
  ⟨GroupHomZ.toFun⟩

/-- A probability-preserving action of an abelian group `G` on `(X, μ)`. -/
structure AbelianMPS (G : Type*) [CommGroup G] (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  act : G → X ≃ᵐ X
  act_one : ∀ x : X, act 1 x = x
  act_mul : ∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x)
  mp : ∀ g : G, MeasurePreserving (act g) μ μ

/-- `l`-transversality (display (1.8)): `φ(T_l) ∉ {0} ∪ {φ(T_m) : m ≠ l}`. -/
def IsLTransverse {G : Type*} [CommGroup G] {k : ℕ}
    (T : Fin k → G) (l : Fin k) (φ : GroupHomZ G) : Prop :=
  φ (T l) ≠ 0 ∧ ∀ m : Fin k, m ≠ l → φ (T l) ≠ φ (T m)

/-- A `G`-covariant `φ`-filtration `(F_m)_{m ∈ ℤ}` (display (1.9)). -/
structure CovariantFiltration {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    (α : AbelianMPS G X μ) (φ : GroupHomZ G) where
  F : ℤ → MeasurableSpace X
  F_le : ∀ m : ℤ, F m ≤ mX
  mono : Monotone F
  covariant : ∀ (g : G) (m : ℤ), MeasurableSpace.comap (α.act g) (F m) = F (m + φ g)

/-- Join `F_∞ = ⋁_{m ∈ ℤ} F_m` of a covariant filtration. -/
def CovariantFiltration.join {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    {α : AbelianMPS G X μ} {φ : GroupHomZ G} (ℱ : CovariantFiltration α φ) :
    MeasurableSpace X :=
  ⨆ m : ℤ, ℱ.F m

/-- Tail `F_{-∞} = ⋂_{m ∈ ℤ} F_m` of a covariant filtration. -/
def CovariantFiltration.tail {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    {α : AbelianMPS G X μ} {φ : GroupHomZ G} (ℱ : CovariantFiltration α φ) :
    MeasurableSpace X :=
  ⨅ m : ℤ, ℱ.F m

/-- Bounded `φ`-martingale difference `d ∈ L^∞(F_{m₀})` with `E[d | F_{m₀ - 1}] = 0`. -/
def IsMartingaleDiff {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    {α : AbelianMPS G X μ} {φ : GroupHomZ G} (ℱ : CovariantFiltration α φ)
    (m₀ : ℤ) (d : X → ℂ) : Prop :=
  StronglyMeasurable[ℱ.F m₀] d ∧
    (∃ C : ℝ, ∀ x : X, ‖d x‖ ≤ C) ∧
    μ[d | ℱ.F (m₀ - 1)] =ᵐ[μ] 0

/-- The sub-σ-algebra of `μ`-null and `μ`-conull measurable sets. -/
def nullSigma {X : Type*} [mX : MeasurableSpace X] (μ : Measure X) : MeasurableSpace X where
  MeasurableSet' s := MeasurableSet[mX] s ∧ (μ s = 0 ∨ μ sᶜ = 0)
  measurableSet_empty := ⟨MeasurableSet.empty, Or.inl measure_empty⟩
  measurableSet_compl s hs := ⟨hs.1.compl, by simpa [compl_compl] using hs.2.symm⟩
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion fun n => (hf n).1, ?_⟩
    by_cases hall : ∀ n, μ (f n) = 0
    · left
      exact measure_iUnion_null hall
    · push Not at hall
      rcases hall with ⟨n, hn⟩
      right
      have hnc : μ (f n)ᶜ = 0 := (hf n).2.resolve_left hn
      exact measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_iUnion f n)) hnc

/-- Joint half-space tail `Π_{half,l}(X)` (Theorem 2(c)): essential intersection modulo
`μ`-null sets of `F_{-∞}` over all `l`-transverse homomorphisms `φ` and full `G`-covariant
`φ`-filtrations (`F_∞ = mX`). -/
def piHalf {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin k → G) (l : Fin k) : MeasurableSpace X :=
  mX ⊓ ⨅ (φ : GroupHomZ G) (_ : IsLTransverse T l φ)
    (ℱ : CovariantFiltration α φ) (_ : ℱ.join = mX), (ℱ.tail ⊔ nullSigma μ)

/-! ### 5. Finite measurable partitions, Shannon & dynamical entropy, and Pinsker factor -/

/-- Shannon entropy `H(P) = ∑_i (-μ(P⁻¹{i}) log μ(P⁻¹{i}))` of a finite measurable partition. -/
noncomputable def shannonEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ι : Type*} [Fintype ι] (P : X → ι) : ℝ :=
  ∑ i : ι, Real.negMulLog (μ.real (P ⁻¹' {i}))

/-- Conditional entropy `H(P | m) = ∫ ∑_i η(E[1_{P⁻¹{i}} | m]) dμ`. -/
noncomputable def condEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ι : Type*} [Fintype ι] (P : X → ι) (m : MeasurableSpace X) : ℝ :=
  ∫ x, ∑ i : ι,
    Real.negMulLog ((μ[(P ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) | m]) x) ∂μ

/-- Pullback join `P_S = ⋁_{g ∈ S} g⁻¹ P` represented as a finite measurable map `X → (S → ι)`. -/
def partitionJoin {G : Type*} [CommGroup G] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS G X μ) (S : Finset G) {ι : Type*} (P : X → ι) : X → (S → ι) :=
  fun x s => P (α.act s.1 x)

/-- Reverse-lexicographic Følner box `B_N = [-N, N]^{r-1} × [0, N-1]` in `ℤ^r` (for `r = d + 1`). -/
def lexFolnerBox (d N : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  Fintype.piFinset fun j : Fin (d + 1) =>
    if j.1 = d then Finset.Ico (0 : ℤ) (N : ℤ)
    else Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- `ℤ^r`-dynamical entropy `h_G(P) = limsup_{N→∞} |B_N|⁻¹ H(P_{B_N})` (equals limit in Lemma 9). -/
noncomputable def dynEntropyZr {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    {ι : Type*} [Fintype ι] (P : X → ι) : ℝ :=
  limsup (fun N : ℕ =>
    let B := (lexFolnerBox d N).image Multiplicative.ofAdd
    if B.card = 0 then (0 : ℝ)
    else shannonEntropy μ (partitionJoin α B P) / (B.card : ℝ)) atTop

/-- Half-space σ-algebra `H_m(P) = ⋁_{φ(v) ≤ m} T^{-v} P` for a finite partition `P`. -/
def halfSpaceSigma {G : Type*} [CommGroup G] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS G X μ) (φ : GroupHomZ G) {ι : Type*} [MeasurableSpace ι]
    (P : X → ι) (m : ℤ) : MeasurableSpace X :=
  ⨆ (g : G) (_ : φ g ≤ m), MeasurableSpace.comap (fun x => P (α.act g x)) ‹MeasurableSpace ι›

/-- Half-space tail `T_φ(P) = ⋂_{m ∈ ℤ} H_m(P)`. -/
def halfSpaceTail {G : Type*} [CommGroup G] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS G X μ) (φ : GroupHomZ G) {ι : Type*} [MeasurableSpace ι]
    (P : X → ι) : MeasurableSpace X :=
  ⨅ m : ℤ, halfSpaceSigma α φ P m

/-- Full-group Pinsker factor `Π_G(X)` for a `ℤ^{d+1}`-action: join of all finite measurable
partitions with `h_G(P) = 0`. -/
def pinskerFactorZr {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ) : MeasurableSpace X :=
  ⨆ (n : ℕ) (P : X → Fin n) (_ : Measurable P) (_ : dynEntropyZr α P = 0),
    MeasurableSpace.comap P ⊤

/-- A Følner sequence `(F_N)` in a finitely generated abelian group `G`. -/
def IsFolnerSeq {G : Type*} [CommGroup G] [DecidableEq G] (F : ℕ → Finset G) : Prop :=
  (∀ N, 0 < (F N).card) ∧
    ∀ g : G, Tendsto (fun N : ℕ =>
      (((F N).filter (fun h => g * h ∉ F N)).card : ℝ) / ((F N).card : ℝ)) atTop (nhds 0)

/-- Dynamical entropy along a Følner sequence `(F_N)` in `G`. -/
noncomputable def dynEntropyAlong {G : Type*} [CommGroup G] [DecidableEq G]
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS G X μ) (F : ℕ → Finset G)
    {ι : Type*} [Fintype ι] (P : X → ι) : ℝ :=
  limsup (fun N : ℕ =>
    if (F N).card = 0 then (0 : ℝ)
    else shannonEntropy μ (partitionJoin α (F N) P) / ((F N).card : ℝ)) atTop

/-- Full-group Pinsker factor `Π_G(X)` for a finitely generated abelian group `G`. -/
noncomputable def pinskerFactor {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    (α : AbelianMPS G X μ) : MeasurableSpace X := by
  classical
  exact if Finite G then mX
  else
    ⨆ (n : ℕ) (P : X → Fin n) (_ : Measurable P)
      (_ : ∀ F : ℕ → Finset G, IsFolnerSeq F → dynEntropyAlong α F P = 0),
      MeasurableSpace.comap P ⊤

/-! ### 6. Quasigroup cellular automata, natural extensions, and algebraic `ℤ^d`-actions -/

/-- A quasigroup `(A, *)`: left and right translations are bijective. -/
def IsQuasigroup {A : Type*} (op : A → A → A) : Prop :=
  (∀ a : A, Function.Bijective (fun x => op a x)) ∧
    (∀ a : A, Function.Bijective (fun y => op y a))

/-- Bipermutive cellular automaton `Φ(x)_n = x_n * x_{n+1}` on `A^ℤ`. -/
def bipermutiveCA {A : Type*} (op : A → A → A) (x : ℤ → A) : ℤ → A :=
  fun n => op (x n) (x (n + 1))

/-- Left shift `σ(x)_n = x_{n+1}` on `A^ℤ`. -/
def leftShift {A : Type*} (x : ℤ → A) : ℤ → A :=
  fun n => x (n + 1)

/-- Explicit non-associative order-5 loop from Theorem 4(a) (Section 4). -/
def order5LoopOp : Fin 5 → Fin 5 → Fin 5
  | 0, y => y
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 4 | 2, 3 => 0 | 2, 4 => 1
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 1 | 3, 3 => 2 | 3, 4 => 0
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 0 | 4, 3 => 1 | 4, 4 => 3

/-- Two magmas `(A, *_1)` and `(B, *_2)` are isotopic. -/
def IsIsotopic {A B : Type*} (op₁ : A → A → A) (op₂ : B → B → B) : Prop :=
  ∃ (α β γ : A ≃ B), ∀ x y : A, γ (op₁ x y) = op₂ (α x) (β y)

/-- Natural extension space `X̃ = {(x_n)_{n ∈ ℤ} : Φ(x_n) = x_{n+1}}`. -/
def NaturalExtSpace {X₀ : Type*} (Φ : X₀ → X₀) : Type _ :=
  { x : ℤ → X₀ // ∀ n : ℤ, Φ (x n) = x (n + 1) }

/-- Laurent polynomial ring `R_d = K[u_1^{±1}, ..., u_d^{±1}]`. -/
abbrev LaurentRing (K : Type*) [CommRing K] (d : ℕ) :=
  AddMonoidAlgebra K (Fin d → ℤ)

/-- Ledrappier's three-dot polynomial `1 + u_1 + u_2 ∈ 𝔽_2[u_1^{±1}, u_2^{±1}]`. -/
noncomputable def ledrappierPoly : LaurentRing (ZMod 2) 2 :=
  AddMonoidAlgebra.single 0 1 +
    AddMonoidAlgebra.single ![1, 0] 1 +
    AddMonoidAlgebra.single ![0, 1] 1

/-! ### 7. Gaussian `ℤ^r`-actions, edge covers, collisions, and quantitative multiple mixing -/

/-- `r`-dimensional torus `𝕋^r = (ℝ / ℤ)^r`. -/
abbrev Torus (r : ℕ) := Fin r → AddCircle (1 : ℝ)

/-- Real torus Fourier character `θ ↦ e(w · θ)` on `𝕋^r`. -/
noncomputable def torusChar {r : ℕ} (w : Fin r → ℤ) (θ : Torus r) : ℂ :=
  ∏ c : Fin r, AddCircle.toCircle (w c • θ c)

/-- Fourier coefficient `σ̂(w) = ∫_{𝕋^r} e(w · θ) dσ(θ)` of a finite Borel measure on `𝕋^r`. -/
noncomputable def fourierCoeffTorus {r : ℕ} (σ : Measure (Torus r)) (w : Fin r → ℤ) : ℂ :=
  ∫ θ : Torus r, torusChar w θ ∂σ

/-- Sup norm `‖w‖_∞ = max_c |w_c|` on `ℤ^r`. -/
def vecSupNorm {r : ℕ} (w : Fin r → ℤ) : ℕ :=
  Finset.univ.sup (fun c : Fin r => (w c).natAbs)

/-- Logarithmic Fourier decay condition (1.10) on a spectral measure `σ` on `𝕋^r`. -/
def HasLogSpectralDecay {r : ℕ} (σ : Measure (Torus r)) (C₀ α : ℝ) : Prop :=
  0 < α ∧ 0 ≤ C₀ ∧
    ∀ w : Fin r → ℤ,
      ‖fourierCoeffTorus σ w‖ ≤ C₀ * (Real.log (2 + (vecSupNorm w : ℝ))) ^ (-α)

/-- A stationary real Gaussian `ℤ^r`-action `(X, μ, T, (X_v))` with spectral measure `σ` on `𝕋^r`. -/
structure StationaryGaussianAction (r : ℕ) (X : Type*) [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (σ : Measure (Torus r)) where
  action : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ
  coord : (Fin r → ℤ) → X → ℝ
  coord_meas : ∀ v, Measurable (coord v)
  shift_eq : ∀ (v w : Fin r → ℤ) (x : X),
    coord v (action.act (Multiplicative.ofAdd w) x) = coord (v + w) x
  gaussian : ProbabilityTheory.IsGaussianProcess coord μ
  centered : ∀ v, ∫ x, coord v x ∂μ = 0
  cov_eq : ∀ u v : Fin r → ℤ,
    ((∫ x, coord u x * coord v x ∂μ : ℝ) : ℂ) = fourierCoeffTorus σ (u - v)
  generates : (⨆ v : Fin r → ℤ, MeasurableSpace.comap (coord v) inferInstance) = mX

/-- Unordered pairs of distinct elements of a finite set `V`. -/
def completeEdges {α : Type*} [DecidableEq α] (V : Finset α) : Finset (Sym2 α) :=
  V.offDiag.image (fun p => s(p.1, p.2))

/-- Vertices covered by an edge set `E ⊆ C(V, 2)`. -/
def coveredVertices {α : Type*} [DecidableEq α] (V : Finset α) (E : Finset (Sym2 α)) : Finset α :=
  V.filter (fun v => ∃ e ∈ E, v ∈ e)

/-- Edge covers of `V`: subsets `E ⊆ C(V, 2)` with `⋃ E = V` (Lemma 10). -/
def edgeCovers {α : Type*} [DecidableEq α] (V : Finset α) : Finset (Finset (Sym2 α)) :=
  (completeEdges V).powerset.filter (fun E => coveredVertices V E = V)

/-- Cube vertex `u(ε; n) = ∑_{j=1}^m ε_j n_j w_j ∈ ℤ^r` (Lemma 11). -/
def cubeVertexVec {m r : ℕ} (w : Fin m → Fin r → ℤ) (n : Fin m → ℤ) (ε : Fin m → Bool) :
    Fin r → ℤ :=
  fun c => ∑ j : Fin m, if ε j then n j * w j c else 0

/-- Bad collision set `B_N` of Lemma 11: tuples `n ∈ (-N, N)^m` where two distinct cube
vertices are within `ℓ^∞`-distance `< √N`. -/
noncomputable def badCollisionSet {m r : ℕ} (w : Fin m → Fin r → ℤ) (N : ℕ) :
    Finset (Fin m → ℤ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin m => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
    (fun n => ∃ ε ε' : Fin m → Bool, ε ≠ ε' ∧
      ((vecSupNorm (fun c => cubeVertexVec w n ε c - cubeVertexVec w n ε' c) : ℝ) <
        Real.sqrt (N : ℝ)))

/-- Minimum pairwise `ℓ^∞`-separation `Δ(F) = min_{u ≠ u' ∈ F} ‖u - u'‖_∞` (Theorem 6(a)). -/
def minSep {r : ℕ} (F : Finset (Fin r → ℤ)) : ℕ :=
  (F.offDiag.image (fun p => vecSupNorm (fun c => p.1 c - p.2 c))).min.untopD 0

end BoxGowers
