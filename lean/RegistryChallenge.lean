-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# RegistryChallenge — Standalone Palomar challenge statements

Self-contained pure-Mathlib definitions and all 24 compared main theorem statements
(Theorems 1, 2, 4, 5, 6 and Corollary 3 of version 1 of the paper).
-/

@[expose] public section

open scoped BigOperators ENNReal Manifold ContDiff
open MeasureTheory ProbabilityTheory Filter Topology

set_option warn.classDefReducibility false

namespace BoxGowers

/-- Complex conjugation iterated `m` times: `C^m z = z` if `m` is even, `conj z` if `m` is odd. -/
def parityConj (m : ℕ) (z : ℂ) : ℂ :=
  if Even m then z else starRingEnd ℂ z
/-- Hamming weight `|ε| = ∑_j ε_j` of a cube vertex `ε ∈ {0, 1}^r`. -/
def cubeWeight {r : ℕ} (ε : Fin r → Bool) : ℕ := (Finset.univ.filter fun j : Fin r => ε j = true).card
/-- Dot product `ε · h = ∑_j ε_j h_j` for `ε ∈ {0, 1}^r` and `h ∈ ℤ^r`. -/
def cubeDot {r : ℕ} (ε : Fin r → Bool) (h : Fin r → ℤ) : ℤ :=
  ∑ j : Fin r, if ε j then h j else 0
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
/-- `r`-fold multiplicative difference `(Δ_{S_1}^{h_1} ⋯ Δ_{S_r}^{h_r} f)(x)`. -/
def iterMapMulDiff {X : Type*} [MeasurableSpace X] {r : ℕ}
    (S : Fin r → X ≃ᵐ X) (h : Fin r → ℤ) (f : X → ℂ) (x : X) : ℂ :=
  ∏ ε : Fin r → Bool,
    parityConj (cubeWeight ε) (f (composeShifts S (fun j => if ε j then h j else 0) x))
/-- Truncation `ã_N(n) = a(n) * 1_{[1,N]}(n)` of a sequence `a : ℤ → ℂ`. -/
def truncSeq (N : ℕ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  if 1 ≤ n ∧ n ≤ (N : ℤ) then a n else 0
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
noncomputable def ePhase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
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
def IsNilsequence (w : ℤ → ℂ) : Prop := ∃ s : ℕ, IsStepNilsequence s w
/-- Property `P(r)` of Host–Kra (`[HK, Definition 2.1]`) along a sequence of intervals `[1, N_j]`. -/
def HasPropertyP (r : ℕ) (Nseq : ℕ → ℕ) (a : ℤ → ℂ) (c : (Fin r → ℤ) → ℂ) : Prop :=
  StrictMono Nseq ∧ (∀ j, 1 ≤ Nseq j) ∧
    ∀ h : Fin r → ℤ,
      Tendsto (fun j : ℕ =>
        ((1 : ℂ) / (Nseq j : ℂ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (Nseq j : ℤ), iterSeqMulDiff h a n)
        atTop (nhds (c h))
/-- **Cited published input `[HK]`** (Host–Kra, *J. Anal. Math.* 108 (2009), Proposition 2.2, Definition 2.3, and Corollary 2.14): for every `r ≥ 2`, every `1`-bounded sequence `a` satisfying `P(r)` along `([1, N_j])` with correlation limits `c_h`, the local seminorm limit `L = lim_{H→∞} H^{-r} ∑_{h ∈ [0,H)^r} c_h` exists in `[0, ∞)` and for every `(r-1)`-step nilsequence `w` and every `δ > 0`, `∃ C ≥ 0`, eventually `|N_j⁻¹ ∑_{n=1}^{N_j} a(n) w(n)| ≤ C * L^{1/2^r} + δ`. -/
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
/-- **Cited published input `[Leibman]`** (Leibman, *ETDS* 25 (2005), Theorem A): every basic `s`-step nilsequence has a convergent Cesàro average. -/
def LeibmanNilsequenceConvergence : Prop :=
  ∀ (s : ℕ) (w : ℤ → ℂ), IsBasicNilsequence s w →
    ∃ L : ℂ, Tendsto (fun N : ℕ =>
      ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n) atTop (nhds L)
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
def Bconst (k : ℕ) : ℝ := (2 : ℝ) ^ (2 ^ k - k - 1)
/-- Constant `D_{k,s}` in Theorem 1(a): `D_{1,s} = 1`, `D_{k,s} = 2^{(s+1)(2^{k-1}-1)} B_{k-1}`. -/
def Dconst (k s : ℕ) : ℝ :=
  if k ≤ 1 then 1
  else (2 : ℝ) ^ ((s + 1) * (2 ^ (k - 1) - 1)) * Bconst (k - 1)
/-- A group homomorphism `φ : G → ℤ` from a multiplicative abelian group `G`. -/
structure GroupHomZ (G : Type*) [CommGroup G] where
  toFun : G → ℤ
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g + toFun h
instance {G : Type*} [CommGroup G] : CoeFun (GroupHomZ G) (fun _ => G → ℤ) := ⟨GroupHomZ.toFun⟩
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
/-- Joint half-space tail `Π_{half,l}(X)` (Theorem 2(c)): essential intersection modulo `μ`-null sets of `F_{-∞}` over all `l`-transverse homomorphisms `φ` and full `G`-covariant `φ`-filtrations (`F_∞ = mX`). -/
def piHalf {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin k → G) (l : Fin k) : MeasurableSpace X :=
  mX ⊓ ⨅ (φ : GroupHomZ G) (_ : IsLTransverse T l φ)
    (ℱ : CovariantFiltration α φ) (_ : ℱ.join = mX), (ℱ.tail ⊔ nullSigma μ)
/-- Shannon entropy `H(P) = ∑_i (-μ(P⁻¹{i}) log μ(P⁻¹{i}))` of a finite measurable partition. -/
noncomputable def shannonEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ι : Type*} [Fintype ι] (P : X → ι) : ℝ :=
  ∑ i : ι, Real.negMulLog (μ.real (P ⁻¹' {i}))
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
def NaturalExtSpace {X₀ : Type*} (Φ : X₀ → X₀) : Type _ := { x : ℤ → X₀ // ∀ n : ℤ, Φ (x n) = x (n + 1) }
/-- Laurent polynomial ring `R_d = K[u_1^{±1}, ..., u_d^{±1}]`. -/
abbrev LaurentRing (K : Type*) [CommRing K] (d : ℕ) := AddMonoidAlgebra K (Fin d → ℤ)
/-- Ledrappier's three-dot polynomial `1 + u_1 + u_2 ∈ 𝔽_2[u_1^{±1}, u_2^{±1}]`. -/
noncomputable def ledrappierPoly : LaurentRing (ZMod 2) 2 :=
  AddMonoidAlgebra.single 0 1 +
    AddMonoidAlgebra.single ![1, 0] 1 +
    AddMonoidAlgebra.single ![0, 1] 1
/-- `r`-dimensional torus `𝕋^r = (ℝ / ℤ)^r`. -/
abbrev Torus (r : ℕ) := Fin r → AddCircle (1 : ℝ)
/-- Real torus Fourier character `θ ↦ e(w · θ)` on `𝕋^r`. -/
noncomputable def torusChar {r : ℕ} (w : Fin r → ℤ) (θ : Torus r) : ℂ :=
  ∏ c : Fin r, AddCircle.toCircle (w c • θ c)
/-- Fourier coefficient `σ̂(w) = ∫_{𝕋^r} e(w · θ) dσ(θ)` of a finite Borel measure on `𝕋^r`. -/
noncomputable def fourierCoeffTorus {r : ℕ} (σ : Measure (Torus r)) (w : Fin r → ℤ) : ℂ :=
  ∫ θ : Torus r, torusChar w θ ∂σ
/-- Sup norm `‖w‖_∞ = max_c |w_c|` on `ℤ^r`. -/
def vecSupNorm {r : ℕ} (w : Fin r → ℤ) : ℕ := Finset.univ.sup (fun c : Fin r => (w c).natAbs)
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
/-- Minimum pairwise `ℓ^∞`-separation `Δ(F) = min_{u ≠ u' ∈ F} ‖u - u'‖_∞` (Theorem 6(a)). -/
def minSep {r : ℕ} (F : Finset (Fin r → ℤ)) : ℕ :=
  (F.offDiag.image (fun p => vecSupNorm (fun c => p.1 c - p.2 c))).min.untopD 0

end BoxGowers

namespace BoxGowers.Paper

universe u v

/-- Quantitative `2^{s + k + 1}`-mixing bound (display (1.11)) on a set `𝒟` of functions for a `ℤ^r`-action `actX`. -/
def paperHasQuantMixing {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ) (k s : ℕ)
    (𝒟 : Set (X → ℂ)) : Prop :=
  ∀ f ∈ 𝒟, ∃ C_f β : ℝ, 0 ≤ C_f ∧ ((2 : ℕ) : ℝ) ^ k < β ∧
    ∀ (F : Finset (Fin r → ℤ)), F.card = 2 ^ (s + (k + 1)) →
      ∀ (sgn : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ u ∈ F, parityConj (sgn u) (f (actX.act (Multiplicative.ofAdd u) x)) ∂μ‖ ≤
          C_f * (Real.log (((2 : ℕ) : ℝ) + (minSep F : ℝ))) ^ (-β)
/-- `𝒟` consists of bounded measurable mean-zero functions whose finite linear span is `L^2`-dense in bounded measurable mean-zero functions on `(X, μ)`. -/
def paperHasDenseMeanZeroSpan {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (𝒟 : Set (X → ℂ)) : Prop :=
  (∀ g ∈ 𝒟, Measurable g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧ ∫ x, g x ∂μ = 0) ∧
  ∀ (f : X → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → ∫ x, f x ∂μ = 0 →
    ∀ ε : ℝ, 0 < ε →
      ∃ (t : ℕ) (c : Fin t → ℂ) (g : Fin t → X → ℂ),
        (∀ i, g i ∈ 𝒟) ∧
        ∫ x, ‖f x - ∑ i : Fin t, c i * g i x‖ ^ 2 ∂μ ≤ ε ^ 2
/-- Canonical subspace measurable structure on `NaturalExtSpace Φ`. -/
instance (priority := 1100) paperInstMeasurableSpaceNaturalExtSpace
    {X₀ : Type*} [MeasurableSpace X₀] (Φ : X₀ → X₀) :
    MeasurableSpace (NaturalExtSpace Φ) := Subtype.instMeasurableSpace
/-- Tail σ-algebra `T(Φ) = ⋂_{m ∈ ℕ} Φ^{-m} B₀` of an endomorphism `Φ : X₀ → X₀`. -/
def paperEndoTailSigma {X₀ : Type*} [mX₀ : MeasurableSpace X₀] (Φ : X₀ → X₀) :
    MeasurableSpace X₀ :=
  ⨅ m : ℕ, MeasurableSpace.comap (Φ^[m]) mX₀
/-- Coordinate projection `π_r((x_n)) = x_r` on `NaturalExtSpace Φ`. -/
def paperNatExtProj {X₀ : Type*} {Φ : X₀ → X₀} (r : ℤ) (x : NaturalExtSpace Φ) : X₀ := x.1 r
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
    Measure (ℤ → A) := Measure.infinitePi (fun _ : ℤ => paperUnifMeasure A)
/-- Directional entropy `h(T^v, P)` of a `ℤ`-action (`Fin 1 → ℤ`) along any step `v : Fin 1 → ℤ`. -/
noncomputable def paperDirEntropy1D {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : AbelianMPS (Multiplicative (Fin 1 → ℤ)) X μ) (v : Fin 1 → ℤ)
    {ι : Type*} [Fintype ι] (P : X → ι) : ℝ :=
  limsup (fun N : ℕ =>
    if N = 0 then (0 : ℝ)
    else shannonEntropy μ
      (partitionJoin α ((Finset.range N).image fun j : ℕ => Multiplicative.ofAdd ((j : ℤ) • v)) P) /
      (N : ℝ)) atTop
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
def paperLastBasisVec (d : ℕ) (n : ℤ) : Fin (d + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) (0 : Fin d → ℤ) n
/-- Ring inclusion `R_d = K[u_1^{±1}, …, u_d^{±1}] ↪ R_{d+1}` in the first `d` variables. -/
noncomputable def paperLiftLaurentHom (K : Type*) [CommRing K] (d : ℕ) :
    LaurentRing K d →+* LaurentRing K (d + 1) := AddMonoidAlgebra.mapDomainRingHom K (paperSnocZeroAddHom d)
/-- Pure algebraic adapted-coordinate condition of Theorem 4(b): `f = u_{d+1}^q * ∑_{j=0}^r f_j(u_1, …, u_d) u_{d+1}^j` with `r ≥ 1`, `IsUnit f_r`, `f_0 ≠ 0`, and `¬IsUnit f_0`. -/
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
abbrev paperAlgDualSpace (M : Type*) [AddCommGroup M] := @PontryaginDual (Multiplicative M) _ ⊥
/-- Negated last-coordinate homomorphism `(-φ)(v) = -v_d` on `ℤ^{d+1}`. -/
def paperNegLastCoordHom (d : ℕ) : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ)) where
  toFun g := -((Multiplicative.toAdd g) (Fin.last d))
  map_mul' g h :=
    (congrArg Neg.neg (congrFun (toAdd_mul g h) (Fin.last d))).trans
      (neg_add ((Multiplicative.toAdd g) (Fin.last d)) ((Multiplicative.toAdd h) (Fin.last d)))

/-- **Theorem 1(a) (`thm:box`(a), eq. (1.4)) — Untwisted weighted `L^2` box control.** Hypotheses: a commuting probability-preserving system `sys` of `k + 1` transformations on `(X, μ)`, a distinguished slot `l`, measurable `1`-bounded observables `f`, scale `N ≥ 1`, and arbitrary `1`-bounded weights `w`. Unconditional (standard axioms only). -/
theorem theorem_1_a_l2 {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (sys : CommutingMPS X μ (k + 1)) (l : Fin (k + 1)) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) : (∫ x, ‖multAvg w (prodSeq sys.T f x) N‖ ^ 2 ∂μ) ^ (2 ^ k) ≤
    (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) * ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
    ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖ := by sorry
/-- **Theorem 1(a) (`thm:box`(a), eq. (1.5)) — Untwisted finite-interval Gowers `U^{s+1}` box control.** Hypotheses: a commuting probability-preserving system `sys` of `k + 1` transformations on `(X, μ)`, a distinguished slot `l`, measurable `1`-bounded observables `f`, scale `N ≥ 1`, and Gowers order `s ≥ 1`. Unconditional (standard axioms only). -/
theorem theorem_1_a_gowers {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (sys : CommutingMPS X μ (k + 1)) (l : Fin (k + 1)) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1) {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    (∫ x, (gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x))).re ∂μ) ^ (2 ^ k) ≤
    (Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) * ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
    ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ), ‖∫ x, iterMapMulDiff
    (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
    (fun m : Fin k => slotDirections sys.T l m.succ)) (Fin.append (fun j => (h j).1) (fun m => (u m).1))
    (f l) x ∂μ‖ := by sorry
/-- **Theorem 1(b) (`thm:box`(b), eq. (1.6)) — Unitary-cocycle twisted weighted `L^2` box control.** Hypotheses: a commuting probability-preserving system `sys` of `k + 1` transformations on `(X, μ)`, indices `l, i, j` with `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable unitary cocycle `A : X → U(d)`, matrix coordinates `a, b : Fin d`, measurable `1`-bounded observables `f`, scale `N ≥ 1`, and `1`-bounded weights `w`. Unconditional (standard axioms only). -/
theorem theorem_1_b_cocycle_l2 {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (a b : Fin d) (f : Fin (k + 1) → X → ℂ) (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    (∫ x, ‖multAvg w (twistedProdSeq sys.T i j A a b f x) N‖ ^ 2 ∂μ) ^ (2 ^ k) ≤
    ((d : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
    ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
    ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖ := by sorry
/-- **Theorem 1(b) (`thm:box`(b), eq. (1.7)) — Unitary-cocycle twisted Gowers `U^{s+1}` box control.** Hypotheses: a commuting probability-preserving system `sys` of `k + 1` transformations on `(X, μ)`, indices `l, i, j` with `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable unitary cocycle `A : X → U(d)`, matrix coordinates `a, b : Fin d`, measurable `1`-bounded observables `f`, scale `N ≥ 1`, and Gowers order `s ≥ 1`. Unconditional (standard axioms only; discharges positivity and the `U^{s+1}` triangle inequality from Lemma 7(a)). -/
theorem theorem_1_b_cocycle_gowers {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (a b : Fin d) (f : Fin (k + 1) → X → ℂ) (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    (∫ x, (gowersPow (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f x))).re ∂μ) ^ (2 ^ k) ≤
    ((d : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
    ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ), ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
    ‖∫ x, iterMapMulDiff (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
    (fun m : Fin k => slotDirections sys.T l m.succ)) (Fin.append (fun j => (h j).1) (fun m => (u m).1))
    (f l) x ∂μ‖ := by sorry
/-- **Theorem 2(a) (`thm:halfspace`(a), untwisted) — Martingale-difference power-saving decay.** Hypotheses: `k : ℕ` (for `k + 1` commuting maps). For a constant `C ≥ 0` depending only on `k` (respectively `k, s`), every probability-preserving abelian action `α`, `l`-transverse homomorphism `φ`, `G`-covariant `φ`-filtration `ℱ`, `1`-bounded observables `f` with `f l` a `φ`-martingale difference at level `m₀`, scale `N ≥ 1`, and `1`-bounded weights `w` satisfy `O(N^{-2^{-k}})` decay in `L^2` and `U^{s+1}`. Unconditional (standard axioms only). -/
theorem theorem_2_a_untwisted (k : ℕ) : (∃ C : ℝ, 0 ≤ C ∧
    ∀ {G : Type u} [CommGroup G] {X : Type v} {_mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
    (φ : GroupHomZ G), IsLTransverse T l φ →
    ∀ (ℱ : CovariantFiltration α φ) (m₀ : ℤ) (f : Fin (k + 1) → X → ℂ),
    (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) → IsMartingaleDiff ℱ m₀ (f l) →
    ∀ (N : ℕ), 1 ≤ N → ∀ (w : ℕ → ℂ), (∀ n, ‖w n‖ ≤ 1) →
    ∫ x, ‖multAvg w (prodSeq (fun m => α.act (T m)) f x) N‖ ^ 2 ∂μ ≤
    C * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) ∧ (∀ (s : ℕ), 1 ≤ s → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {G : Type u} [CommGroup G] {X : Type v} {_mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
    (φ : GroupHomZ G), IsLTransverse T l φ →
    ∀ (ℱ : CovariantFiltration α φ) (m₀ : ℤ) (f : Fin (k + 1) → X → ℂ),
    (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) → IsMartingaleDiff ℱ m₀ (f l) → ∀ (N : ℕ), 1 ≤ N →
    ∫ x, (gowersNorm (s + 1) N (truncSeq N (prodSeq (fun m => α.act (T m)) f x))) ^ (2 ^ (s + 1)) ∂μ ≤
    C * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) := by sorry
/-- **Theorem 2(a) (`thm:halfspace`(a), twisted) — Unitary-cocycle martingale-difference decay.** Hypotheses: `k, d₀ : ℕ` (for `k + 1` commuting maps and `d₀`-dimensional unitary cocycle). For a constant `C ≥ 0` depending only on `k, d₀` (respectively `k, s, d₀`), every probability-preserving abelian action `α`, `l`-transverse `φ`, `G`-covariant `φ`-filtration `ℱ`, distinct indices `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable unitary cocycle `A : X → U(d₀)`, matrix entry `(a, b)`, `1`-bounded observables `f` with `f l` a `φ`-martingale difference, scale `N ≥ 1`, and `1`-bounded weights `w` satisfy `O(N^{-2^{-k}})` decay. Unconditional (standard axioms only). -/
theorem theorem_2_a_twisted (k d₀ : ℕ) : (∃ C : ℝ, 0 ≤ C ∧
    ∀ {G : Type u} [CommGroup G] {X : Type v} {_mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] (α : AbelianMPS G X μ) (T : Fin (k + 1) → G)
    (l i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l → ∀ (φ : GroupHomZ G), IsLTransverse T l φ →
    ∀ (ℱ : CovariantFiltration α φ) (m₀ : ℤ) (A : X → Matrix.unitaryGroup (Fin d₀) ℂ), Measurable A →
    ∀ (a b : Fin d₀) (f : Fin (k + 1) → X → ℂ),
    (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) → IsMartingaleDiff ℱ m₀ (f l) →
    ∀ (N : ℕ), 1 ≤ N → ∀ (w : ℕ → ℂ), (∀ n, ‖w n‖ ≤ 1) →
    ∫ x, ‖multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N‖ ^ 2 ∂μ ≤
    C * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) ∧ (∀ (s : ℕ), 1 ≤ s → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {G : Type u} [CommGroup G] {X : Type v} {_mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] (α : AbelianMPS G X μ) (T : Fin (k + 1) → G)
    (l i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l → ∀ (φ : GroupHomZ G), IsLTransverse T l φ →
    ∀ (ℱ : CovariantFiltration α φ) (m₀ : ℤ) (A : X → Matrix.unitaryGroup (Fin d₀) ℂ), Measurable A →
    ∀ (a b : Fin d₀) (f : Fin (k + 1) → X → ℂ),
    (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) → IsMartingaleDiff ℱ m₀ (f l) → ∀ (N : ℕ), 1 ≤ N →
    ∫ x, (gowersNorm (s + 1) N
    (truncSeq N (twistedProdSeq (fun m => α.act (T m)) i j A a b f x))) ^ (2 ^ (s + 1)) ∂μ ≤
    C * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) := by sorry
/-- **Theorem 2(b) (`thm:halfspace`(b), untwisted) — Single-filtration half-space tail reduction.** Hypotheses: probability-preserving abelian action `α`, `l`-transverse homomorphism `φ`, `G`-covariant `φ`-filtration `ℱ`, bounded measurable observables `f` with `f l` measurable for `ℱ.join` and `E[f l | ℱ.tail] = 0` a.e., plus cited published input `HostKraLocalCriterion` `[HK]`. -/
theorem theorem_2_b_untwisted {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
    (φ : GroupHomZ G) (hφ : IsLTransverse T l φ) (ℱ : CovariantFiltration α φ) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_sm : StronglyMeasurable[ℱ.join] (f l)) (hfl_tail : μ[f l | ℱ.tail] =ᵐ[μ] 0)
    (hHK : HostKraLocalCriterion) : (∀ᵐ x ∂μ, (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ =>
    gowersNorm (s + 1) N (truncSeq N (prodSeq (fun m => α.act (T m)) f x))) atTop (nhds 0)) ∧
    (∀ w : ℤ → ℂ, IsNilsequence w → Tendsto (fun N : ℕ =>
    multAvg (fun n => w (n : ℤ)) (prodSeq (fun m => α.act (T m)) f x) N) atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (prodSeq (fun m => α.act (T m)) f x) N)
    atTop (nhds 0)) := by sorry
/-- **Theorem 2(b) (`thm:halfspace`(b), twisted) — Unitary-cocycle single-filtration tail reduction.** Hypotheses: same as `theorem_2_b_untwisted`, plus indices `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable unitary cocycle `A : X → U(d₀)`, matrix coordinates `a, b`, and cited input `HostKraLocalCriterion` `[HK]`. -/
theorem theorem_2_b_twisted {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k d₀ : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (φ : GroupHomZ G) (hφ : IsLTransverse T l φ)
    (ℱ : CovariantFiltration α φ) (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A)
    (a b : Fin d₀) (f : Fin (k + 1) → X → ℂ) (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) (hfl_sm : StronglyMeasurable[ℱ.join] (f l))
    (hfl_tail : μ[f l | ℱ.tail] =ᵐ[μ] 0) (hHK : HostKraLocalCriterion) : (∀ᵐ x ∂μ, (∀ s : ℕ, 1 ≤ s →
    Tendsto (fun N : ℕ => gowersNorm (s + 1) N
    (truncSeq N (twistedProdSeq (fun m => α.act (T m)) i j A a b f x))) atTop (nhds 0)) ∧
    (∀ w : ℤ → ℂ, IsNilsequence w → Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
    (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N) atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) → ∀ᵐ x ∂μ, Tendsto
    (fun N : ℕ => multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N)
    atTop (nhds 0)) := by sorry
/-- **Theorem 2(c) (`thm:halfspace`(c), untwisted) — Joint half-space tail `Π_{half,l}(X)` reduction.** Hypotheses: probability-preserving abelian action `α`, `k + 1` group elements `T`, slot `l`, bounded measurable observables `f` with `E[f l | piHalf α T l] = 0` a.e., and cited input `HostKraLocalCriterion` `[HK]`. -/
theorem theorem_2_c_untwisted {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1)) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_orth : μ[f l | piHalf α T l] =ᵐ[μ] 0) (hHK : HostKraLocalCriterion) : (∀ᵐ x ∂μ, (∀ s : ℕ, 1 ≤ s →
    Tendsto (fun N : ℕ => gowersNorm (s + 1) N (truncSeq N (prodSeq (fun m => α.act (T m)) f x)))
    atTop (nhds 0)) ∧ (∀ w : ℤ → ℂ, IsNilsequence w → Tendsto (fun N : ℕ =>
    multAvg (fun n => w (n : ℤ)) (prodSeq (fun m => α.act (T m)) f x) N) atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (prodSeq (fun m => α.act (T m)) f x) N)
    atTop (nhds 0)) := by sorry
/-- **Theorem 2(c) (`thm:halfspace`(c), twisted) — Unitary-cocycle joint half-space tail reduction.** Hypotheses: same as `theorem_2_c_untwisted`, plus indices `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable unitary cocycle `A : X → U(d₀)`, matrix coordinates `a, b`, and cited input `HostKraLocalCriterion` `[HK]`. -/
theorem theorem_2_c_twisted {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k d₀ : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A)
    (a b : Fin d₀) (f : Fin (k + 1) → X → ℂ) (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) (hfl_orth : μ[f l | piHalf α T l] =ᵐ[μ] 0)
    (hHK : HostKraLocalCriterion) : (∀ᵐ x ∂μ, (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ => gowersNorm (s + 1) N
    (truncSeq N (twistedProdSeq (fun m => α.act (T m)) i j A a b f x))) atTop (nhds 0)) ∧
    (∀ w : ℤ → ℂ, IsNilsequence w → Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
    (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N) atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) → ∀ᵐ x ∂μ, Tendsto
    (fun N : ℕ => multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N)
    atTop (nhds 0)) := by sorry
/-- **Corollary 3 (`cor:pinsker`, untwisted) — Full-group Pinsker factor reduction.** Hypotheses: finitely generated abelian group `G` acting via `α`, slot `l` with `T l` and all differences `T l * (T m)⁻¹` (`m ≠ l`) of infinite order (`orderOf = 0`), bounded measurable observables `f` with `E[f l | pinskerFactor α] = 0` a.e., and cited input `HostKraLocalCriterion` `[HK]`. -/
theorem corollary_3_untwisted {G : Type*} [CommGroup G] [Group.FG G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1)) (hTl_inf : orderOf (T l) = 0)
    (hdiff_inf : ∀ m : Fin (k + 1), m ≠ l → orderOf (T l * (T m)⁻¹) = 0) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_pinsker : μ[f l | pinskerFactor α] =ᵐ[μ] 0) (hHK : HostKraLocalCriterion) : (∀ᵐ x ∂μ,
    (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ =>
    gowersNorm (s + 1) N (truncSeq N (prodSeq (fun m => α.act (T m)) f x))) atTop (nhds 0)) ∧
    (∀ w : ℤ → ℂ, IsNilsequence w → Tendsto (fun N : ℕ =>
    multAvg (fun n => w (n : ℤ)) (prodSeq (fun m => α.act (T m)) f x) N) atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (prodSeq (fun m => α.act (T m)) f x) N)
    atTop (nhds 0)) := by sorry
/-- **Corollary 3 (`cor:pinsker`, twisted) — Unitary-cocycle full-group Pinsker reduction.** Hypotheses: same as `corollary_3_untwisted`, plus indices `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable unitary cocycle `A : X → U(d₀)`, matrix coordinates `a, b`, and cited input `HostKraLocalCriterion` `[HK]`. -/
theorem corollary_3_twisted {G : Type*} [CommGroup G] [Group.FG G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k d₀ : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hTl_inf : orderOf (T l) = 0)
    (hdiff_inf : ∀ m : Fin (k + 1), m ≠ l → orderOf (T l * (T m)⁻¹) = 0)
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A) (a b : Fin d₀) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m)) (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_pinsker : μ[f l | pinskerFactor α] =ᵐ[μ] 0) (hHK : HostKraLocalCriterion) : (∀ᵐ x ∂μ,
    (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ => gowersNorm (s + 1) N
    (truncSeq N (twistedProdSeq (fun m => α.act (T m)) i j A a b f x))) atTop (nhds 0)) ∧
    (∀ w : ℤ → ℂ, IsNilsequence w → Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
    (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N) atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) → ∀ᵐ x ∂μ, Tendsto
    (fun N : ℕ => multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N)
    atTop (nhds 0)) := by sorry
/-- **Theorem 4(a) (`thm:zeroent`(a), extension reduction) — Natural extension reduction (untwisted & twisted).** Hypotheses: measurable endomorphism `Φ : X₀ → X₀`, natural extension `(NaturalExtSpace Φ, μt)` with `MeasurePreserving (paperNatExtProj 0) μt μ₀`, commuting extension `(Y, μY, sys)` with factor map `π : Y → NaturalExtSpace Φ` satisfying `π(T_m y) = h̃_m(Φ̃^{a_m}(π y))` where `h_m` commute with `Φ`, slot `l` satisfies `a l ≠ 0` and `a l ≠ a m` (`m ≠ l`), bounded measurable observables with `f l = fl ∘ π` and `E[fl | π₀⁻¹(T(Φ))] = 0` a.e., and cited input `HostKraLocalCriterion` `[HK]`. -/
theorem theorem_4_a_extension {X₀ : Type*} [mX₀ : MeasurableSpace X₀] {μ₀ : Measure X₀}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ) {μt : Measure (NaturalExtSpace Φ)}
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    {k : ℕ} (sys : CommutingMPS Y μY (k + 1)) (π : Y → NaturalExtSpace Φ) (hπ : Measurable π)
    (hπ_mp : MeasurePreserving π μY μt) (hπ0_mp : MeasurePreserving (paperNatExtProj (Φ := Φ) 0) μt μ₀)
    (a : Fin (k + 1) → ℤ) (l : Fin (k + 1)) (hl0 : a l ≠ 0) (hldist : ∀ m : Fin (k + 1), m ≠ l → a l ≠ a m)
    (h : Fin (k + 1) → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hlift : ∀ (m : Fin (k + 1)) (y : Y), π (sys.T m y) =
    paperNatExtLiftAut (h m) (hcomm m) (((paperNatExtPhi Φ).toEquiv ^ a m) (π y)))
    (fl : NaturalExtSpace Φ → ℂ) (hfl_meas : Measurable fl) (hfl_bdd : ∃ C : ℝ, ∀ x, ‖fl x‖ ≤ C)
    (hfl_tail : μt[fl | MeasurableSpace.comap (paperNatExtProj 0) (paperEndoTailSigma Φ)] =ᵐ[μt] 0)
    (f : Fin (k + 1) → Y → ℂ) (hf_slot : f l = fl ∘ π) (hf_meas : ∀ m, m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m, m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C) (hHK : HostKraLocalCriterion) : ((∀ᵐ y ∂μY,
    (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ => gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T f y)))
    atTop (nhds 0)) ∧ (∀ w : ℤ → ℂ, IsNilsequence w → Tendsto (fun N : ℕ =>
    multAvg (fun n => w (n : ℤ)) (prodSeq sys.T f y) N) atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f y) N) atTop (nhds 0))) ∧
    (∀ (d₀ : ℕ) (i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l →
    ∀ (A : Y → Matrix.unitaryGroup (Fin d₀) ℂ), Measurable A → ∀ (a₀ b₀ : Fin d₀), (∀ᵐ y ∂μY,
    (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ => gowersNorm (s + 1) N
    (truncSeq N (twistedProdSeq sys.T i j A a₀ b₀ f y))) atTop (nhds 0)) ∧ (∀ w : ℤ → ℂ, IsNilsequence w →
    Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (twistedProdSeq sys.T i j A a₀ b₀ f y) N)
    atTop (nhds 0))) ∧ (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) → ∀ᵐ y ∂μY, Tendsto
    (fun N : ℕ => multAvg w (twistedProdSeq sys.T i j A a₀ b₀ f y) N) atTop (nhds 0))) := by sorry
/-- **Theorem 4(a) (`thm:zeroent`(a), exact convergence) — Simultaneous nilsequence convergence on exact natural extensions.** Hypotheses: exact measurable endomorphism `Φ` (trivial tail `paperEndoTailSigma Φ`), natural extension `(NaturalExtSpace Φ, μt)` with commuting maps `T_m = h̃_m ∘ Φ̃^{a_m}` for pairwise distinct nonzero exponents `a_m`, bounded measurable observables `f`, and cited inputs `HostKraLocalCriterion` `[HK]` and `LeibmanNilsequenceConvergence` `[Leibman]`. -/
theorem theorem_4_a_exact_convergence {X₀ : Type*} [mX₀ : MeasurableSpace X₀] {μ₀ : Measure X₀}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ) {μt : Measure (NaturalExtSpace Φ)} [IsProbabilityMeasure μt]
    (hπ0_mp : MeasurePreserving (paperNatExtProj (Φ := Φ) 0) μt μ₀)
    (hexact : ∀ E : Set X₀, MeasurableSet[paperEndoTailSigma Φ] E → μ₀ E = 0 ∨ μ₀ E = 1)
    {k : ℕ} (sys : CommutingMPS (NaturalExtSpace Φ) μt (k + 1))
    (a : Fin (k + 1) → ℤ) (ha_ne : ∀ m, a m ≠ 0) (ha_inj : Function.Injective a)
    (h : Fin (k + 1) → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hsys : ∀ (m : Fin (k + 1)) (x : NaturalExtSpace Φ),
    sys.T m x = paperNatExtLiftAut (h m) (hcomm m) (((paperNatExtPhi Φ).toEquiv ^ a m) x))
    (f : Fin (k + 1) → NaturalExtSpace Φ → ℂ) (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) (hHK : HostKraLocalCriterion)
    (hLeib : LeibmanNilsequenceConvergence) : ∀ᵐ x ∂μt, ∀ w : ℤ → ℂ, IsNilsequence w → ∃ Lw : ℂ,
    Tendsto (fun N : ℕ => ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n) atTop (nhds Lw) ∧
    Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq sys.T f x) N)
    atTop (nhds (Lw * ∏ m : Fin (k + 1), ∫ y, f m y ∂μt)) := by sorry
/-- **Theorem 4(a) (`thm:zeroent`(a), quasigroup CA & order-5 loop) — Bipermutive quasigroup cellular automata.** Hypotheses: a finite quasigroup `(A, op)` with `2 ≤ |A|`. Establishes: (1) `bipermutiveCA op` preserves the uniform Bernoulli measure `paperBernoulliMeasure A`, (2) commutes with `leftShift`, (3) is exact (trivial tail `paperEndoTailSigma`), (4) its natural extension carries an invariant probability measure `μt` and commuting `ℤ^2`-action generated by spatial `leftShift` and time shift `paperNatExtPhi` whose generating time-0 coordinate partition has zero `ℤ^2`-entropy (`dynEntropyZr = 0`), (5) `order5LoopOp` is a non-associative loop of order `5` not isotopic to any group. Unconditional (standard axioms only). -/
theorem theorem_4_a_quasigroup_ca
    {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (op : A → A → A) (hop : IsQuasigroup op) (hcard : 2 ≤ Fintype.card A) :
    MeasurePreserving (bipermutiveCA op) (paperBernoulliMeasure A) (paperBernoulliMeasure A) ∧
    (bipermutiveCA op ∘ leftShift = leftShift ∘ bipermutiveCA op) ∧
    (∀ E : Set (ℤ → A), MeasurableSet[paperEndoTailSigma (bipermutiveCA op)] E →
    paperBernoulliMeasure A E = 0 ∨ paperBernoulliMeasure A E = 1) ∧
    (∃ (μt : Measure (NaturalExtSpace (bipermutiveCA op))) (_ : IsProbabilityMeasure μt)
    (act : AbelianMPS (Multiplicative (Fin 2 → ℤ)) (NaturalExtSpace (bipermutiveCA op)) μt),
    MeasurePreserving (paperNatExtProj 0) μt (paperBernoulliMeasure A) ∧
    (∀ x, act.act (Multiplicative.ofAdd ![0, 1]) x = paperNatExtPhi (bipermutiveCA op) x) ∧
    (∀ x n, (act.act (Multiplicative.ofAdd ![1, 0]) x).1 n = leftShift (x.1 n)) ∧
    (⨆ g : Multiplicative (Fin 2 → ℤ), MeasurableSpace.comap (fun x => (act.act g x).1 0 0) ⊤) =
    (inferInstance : MeasurableSpace (NaturalExtSpace (bipermutiveCA op))) ∧
    dynEntropyZr act (fun x => x.1 0 0) = 0) ∧ IsQuasigroup order5LoopOp ∧
    ((∀ x : Fin 5, order5LoopOp 0 x = x) ∧ (∀ x : Fin 5, order5LoopOp x 0 = x)) ∧
    (order5LoopOp (order5LoopOp 1 2) 3 ≠ order5LoopOp 1 (order5LoopOp 2 3)) ∧
    (∀ (G : Type) [Group G], ¬ IsIsotopic order5LoopOp (fun x y : G => x * y)) := by sorry
/-- **Theorem 4(b) (`thm:zeroent`(b), principal algebraic `ℤ^{d+1}`-actions).** Hypotheses: countable Noetherian UFD `K`, `d : ℕ`, irreducible `f : LaurentRing K (d + 1)` in adapted-coordinate form `paperIsAdaptedLaurentForm f`, and cited input `HostKraLocalCriterion` `[HK]`. Establishes that the compact Pontryagin dual `X_f = paperAlgDualSpace (R_{d+1} / (f))` carries normalized Borel Haar probability measure `μX`, canonical `ℤ^{d+1}`-shift action `act` dual to multiplication by `u^v`, a full `(-φ)`-covariant filtration `ℱ` (`ℱ.join = borel X_f`) with trivial tail (every `L^2` tail-measurable function is a.e. constant), and unrestricted single-slot reduction (untwisted and unitary-cocycle twisted) on arbitrary commuting extensions `(Y, μY, sys)` whenever `v l (Fin.last d) ∉ {0} ∪ {v m (Fin.last d) : m ≠ l}`. -/
theorem theorem_4_b_principal_algebraic {K : Type} [CommRing K] [IsDomain K] [IsNoetherianRing K]
    [UniqueFactorizationMonoid K] [Countable K] {d : ℕ} (f : LaurentRing K (d + 1)) (hf_irr : Irreducible f)
    (hf_adapt : paperIsAdaptedLaurentForm f) (hHK : HostKraLocalCriterion) :
    let X_f := paperAlgDualSpace (LaurentRing K (d + 1) ⧸ Ideal.span {f})
    letI : MeasurableSpace X_f := borel X_f
    CompactSpace X_f ∧ ∃ (μX : Measure X_f) (_ : IsProbabilityMeasure μX) (_ : Measure.IsHaarMeasure μX)
    (act : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X_f μX)
    (ℱ : CovariantFiltration act (paperNegLastCoordHom d)),
    (∀ (v : Fin (d + 1) → ℤ) (x : X_f) (a : LaurentRing K (d + 1)), (act.act (Multiplicative.ofAdd v) x)
    (Multiplicative.ofAdd (Ideal.Quotient.mk (Ideal.span {f}) a)) = x (Multiplicative.ofAdd
    (Ideal.Quotient.mk (Ideal.span {f}) (AddMonoidAlgebra.single v 1 * a)))) ∧ ℱ.join = borel X_f ∧
    (∀ g : X_f → ℂ, MemLp g 2 μX → StronglyMeasurable[ℱ.tail] g → g =ᵐ[μX] fun _ => ∫ x, g x ∂μX) ∧
    (∀ {Y : Type u} [MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    {k : ℕ} (sys : CommutingMPS Y μY (k + 1)) (π : Y → X_f), MeasurePreserving π μY μX →
    ∀ (v : Fin (k + 1) → Fin (d + 1) → ℤ), (∀ (m : Fin (k + 1)) (y : Y),
    π (sys.T m y) = act.act (Multiplicative.ofAdd (v m)) (π y)) → ∀ (l : Fin (k + 1)),
    v l (Fin.last d) ≠ 0 → (∀ m : Fin (k + 1), m ≠ l → v l (Fin.last d) ≠ v m (Fin.last d)) →
    ∀ (fl : X_f → ℂ), Measurable fl → (∃ C : ℝ, ∀ x, ‖fl x‖ ≤ C) → (∫ x, fl x ∂μX = 0) →
    ∀ (g : Fin (k + 1) → Y → ℂ), g l = fl ∘ π → (∀ m, m ≠ l → Measurable (g m)) →
    (∀ m, m ≠ l → ∃ C : ℝ, ∀ y, ‖g m y‖ ≤ C) → ((∀ᵐ y ∂μY, (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ =>
    gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T g y))) atTop (nhds 0)) ∧ (∀ w : ℤ → ℂ, IsNilsequence w →
    Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq sys.T g y) N) atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T g y) N) atTop (nhds 0))) ∧
    (∀ (d₀ : ℕ) (i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l →
    ∀ (A : Y → Matrix.unitaryGroup (Fin d₀) ℂ), Measurable A → ∀ (a₀ b₀ : Fin d₀), (∀ᵐ y ∂μY,
    (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ => gowersNorm (s + 1) N
    (truncSeq N (twistedProdSeq sys.T i j A a₀ b₀ g y))) atTop (nhds 0)) ∧ (∀ w : ℤ → ℂ, IsNilsequence w →
    Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (twistedProdSeq sys.T i j A a₀ b₀ g y) N)
    atTop (nhds 0))) ∧ (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) → ∀ᵐ y ∂μY, Tendsto
    (fun N : ℕ => multAvg w (twistedProdSeq sys.T i j A a₀ b₀ g y) N) atTop (nhds 0)))) := by sorry
/-- **Theorem 4(b) (`thm:zeroent`(b), Ledrappier's three-dot system).** Hypotheses: cited published inputs `HostKraLocalCriterion` `[HK]` and `LeibmanNilsequenceConvergence` `[Leibman]`. Establishes: (1) `ledrappierPoly = 1 + u_1 + u_2 ∈ 𝔽_2[u_1^{±1}, u_2^{±1}]` is irreducible; (2) the compact Pontryagin dual `X_Led = paperAlgDualSpace (R_2 / (1 + u_1 + u_2))` carries normalized Borel Haar probability measure `μ_Led` and canonical commuting shifts `T_1, T_2, T_12` dual to `u_1, u_2, u_1 u_2`; (3) on any commuting extension `(Y, μY, sys)` factoring onto `(X_Led, T_1, T_2, T_1 T_2)`, subtracting `∫ f_3` from slot `2` produces a.e. vanishing of all `U^{s+1}` norms, all nilsequence-weighted averages, and every bounded-weight average (untwisted and twisted); (4) on `X_Led`, for all bounded measurable `f_1, f_2, f_3`, almost every `x` simultaneously satisfies `N⁻¹ ∑_{n=1}^N w(n) f_1(T_1^n x) f_2(T_2^n x) f_3((T_1 T_2)^n x) → L_w ∫ f_1 ∫ f_2 ∫ f_3` for every nilsequence `w`. -/
theorem theorem_4_b_ledrappier_square (hHK : HostKraLocalCriterion)
    (hLeib : LeibmanNilsequenceConvergence) :
    let X_Led := paperAlgDualSpace (LaurentRing (ZMod 2) 2 ⧸ Ideal.span {ledrappierPoly})
    letI : MeasurableSpace X_Led := borel X_Led
    Irreducible ledrappierPoly ∧ CompactSpace X_Led ∧
    ∃ (μ_Led : Measure X_Led) (_ : IsProbabilityMeasure μ_Led) (_ : Measure.IsHaarMeasure μ_Led)
    (T₁ T₂ T₁₂ : X_Led ≃ᵐ X_Led), (∀ (x : X_Led) (a : LaurentRing (ZMod 2) 2),
    T₁ x (Multiplicative.ofAdd (Ideal.Quotient.mk (Ideal.span {ledrappierPoly}) a)) =
    x (Multiplicative.ofAdd (Ideal.Quotient.mk (Ideal.span {ledrappierPoly})
    (AddMonoidAlgebra.single ![1, 0] 1 * a))) ∧
    T₂ x (Multiplicative.ofAdd (Ideal.Quotient.mk (Ideal.span {ledrappierPoly}) a)) =
    x (Multiplicative.ofAdd (Ideal.Quotient.mk (Ideal.span {ledrappierPoly})
    (AddMonoidAlgebra.single ![0, 1] 1 * a))) ∧
    T₁₂ x (Multiplicative.ofAdd (Ideal.Quotient.mk (Ideal.span {ledrappierPoly}) a)) =
    x (Multiplicative.ofAdd (Ideal.Quotient.mk (Ideal.span {ledrappierPoly})
    (AddMonoidAlgebra.single ![1, 1] 1 * a)))) ∧
    (∀ {Y : Type u} [MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    (sys : CommutingMPS Y μY 3) (π : Y → X_Led), MeasurePreserving π μY μ_Led →
    (∀ y, π (sys.T 0 y) = T₁ (π y)) → (∀ y, π (sys.T 1 y) = T₂ (π y)) → (∀ y, π (sys.T 2 y) = T₁₂ (π y)) →
    ∀ (f₀ f₁ : Y → ℂ), Measurable f₀ → Measurable f₁ →
    (∃ C : ℝ, ∀ y, ‖f₀ y‖ ≤ C) → (∃ C : ℝ, ∀ y, ‖f₁ y‖ ≤ C) →
    ∀ (f₃ : X_Led → ℂ), Measurable f₃ → (∃ C : ℝ, ∀ x, ‖f₃ x‖ ≤ C) →
    let f : Fin 3 → Y → ℂ := ![f₀, f₁, fun y => f₃ (π y) - ∫ x, f₃ x ∂μ_Led]
    ((∀ᵐ y ∂μY, (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ =>
    gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T f y))) atTop (nhds 0)) ∧ (∀ w : ℤ → ℂ, IsNilsequence w →
    Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq sys.T f y) N) atTop (nhds 0))) ∧
    (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f y) N) atTop (nhds 0))) ∧
    (∀ (d₀ : ℕ) (i j : Fin 3), i ≠ j → i ≠ 2 → j ≠ 2 →
    ∀ (A : Y → Matrix.unitaryGroup (Fin d₀) ℂ), Measurable A → ∀ (a₀ b₀ : Fin d₀), (∀ᵐ y ∂μY,
    (∀ s : ℕ, 1 ≤ s → Tendsto (fun N : ℕ => gowersNorm (s + 1) N
    (truncSeq N (twistedProdSeq sys.T i j A a₀ b₀ f y))) atTop (nhds 0)) ∧ (∀ w : ℤ → ℂ, IsNilsequence w →
    Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (twistedProdSeq sys.T i j A a₀ b₀ f y) N)
    atTop (nhds 0))) ∧ (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) → ∀ᵐ y ∂μY, Tendsto
    (fun N : ℕ => multAvg w (twistedProdSeq sys.T i j A a₀ b₀ f y) N) atTop (nhds 0)))) ∧
    (∀ (f₁ f₂ f₃ : X_Led → ℂ), Measurable f₁ → Measurable f₂ → Measurable f₃ → (∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) →
    (∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C) → (∃ C : ℝ, ∀ x, ‖f₃ x‖ ≤ C) → ∀ᵐ x ∂μ_Led, ∀ w : ℤ → ℂ, IsNilsequence w →
    ∃ Lw : ℂ, Tendsto (fun N : ℕ => ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n)
    atTop (nhds Lw) ∧ Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
    (prodSeq ![T₁, T₂, T₁₂] ![f₁, f₂, f₃] x) N)
    atTop (nhds (Lw * (∫ y, f₁ y ∂μ_Led) * (∫ y, f₂ y ∂μ_Led) * (∫ y, f₃ y ∂μ_Led)))) := by sorry
/-- **Theorem 5(a) (`thm:gaussian`(a), untwisted) — Gaussian product factor reduction.** Hypotheses: `r ≥ 1`, stationary real Gaussian `ℤ^r`-action `gauss` with spectral measure `σ_dec` satisfying `HasLogSpectralDecay σ_dec C₀ α`, arbitrary `ℤ^r`-action `actZ`, commuting extension `(Y, μY, sys)` factoring onto `Z × X_dec` along `v : Fin (k + 1) → ℤ^r` with `v l ≠ 0` and `v l ≠ v m` (`m ≠ l`), bounded measurable observables with `f l = f_l ∘ π` and `E[f_l | Z] = 0` a.e., and cited input `HostKraLocalCriterion` `[HK]`. -/
theorem theorem_5_a_untwisted {k r : ℕ} (hr : 1 ≤ r)
    {Z X_dec Y : Type*} [MeasurableSpace Z] [MeasurableSpace X_dec] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν] {μ_dec : Measure X_dec} [IsProbabilityMeasure μ_dec]
    {μY : Measure Y} [IsProbabilityMeasure μY] {σ_dec : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X_dec μ_dec σ_dec) (hdecay : HasLogSpectralDecay σ_dec C₀ α)
    (actZ : AbelianMPS (Multiplicative (Fin r → ℤ)) Z ν)
    {π : Y → Z × X_dec} (hπ : MeasurePreserving π μY (ν.prod μ_dec))
    (sys : CommutingMPS Y μY (k + 1)) (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = (actZ.act (Multiplicative.ofAdd (v m)) (π y).1,
    gauss.action.act (Multiplicative.ofAdd (v m)) (π y).2))
    (hvl0 : v l ≠ 0) (hvldist : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (f_l : Z × X_dec → ℂ) (hf_l_meas : Measurable f_l) (hf_l_bdd : ∃ M : ℝ, ∀ p, ‖f_l p‖ ≤ M)
    (hf_l_ce : (ν.prod μ_dec)[f_l | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ν.prod μ_dec] 0)
    (f : Fin (k + 1) → Y → ℂ) (hf_meas : ∀ m, m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m, m ≠ l → ∃ M : ℝ, ∀ y, ‖f m y‖ ≤ M) (hf_l_eq : ∀ y, f l y = f_l (π y))
    (hHK : HostKraLocalCriterion) : (∀ᵐ y ∂μY, (∀ q : ℕ, 1 ≤ q →
    Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (prodSeq sys.T f y))) atTop (nhds 0)) ∧
    (∀ w : ℤ → ℂ, IsNilsequence w →
    Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq sys.T f y) N) atTop (nhds 0))) ∧
    (1 < α → ∀ (w : ℕ → ℂ), (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f y) N) atTop (nhds 0)) := by sorry
/-- **Theorem 5(a) (`thm:gaussian`(a), twisted) — Unitary-cocycle Gaussian product factor reduction.** Hypotheses: same as `theorem_5_a_untwisted`, plus indices `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable unitary cocycle `A : Y → U(d)`, matrix entry `(ia, ib)`, and cited input `HostKraLocalCriterion` `[HK]`. -/
theorem theorem_5_a_twisted {k r d : ℕ} (hr : 1 ≤ r)
    {Z X_dec Y : Type*} [MeasurableSpace Z] [MeasurableSpace X_dec] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν] {μ_dec : Measure X_dec} [IsProbabilityMeasure μ_dec]
    {μY : Measure Y} [IsProbabilityMeasure μY] {σ_dec : Measure (Torus r)} {C₀ α : ℝ}
    (gauss : StationaryGaussianAction r X_dec μ_dec σ_dec) (hdecay : HasLogSpectralDecay σ_dec C₀ α)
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
    (f : Fin (k + 1) → Y → ℂ) (hf_meas : ∀ m, m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m, m ≠ l → ∃ M : ℝ, ∀ y, ‖f m y‖ ≤ M) (hf_l_eq : ∀ y, f l y = f_l (π y))
    (hHK : HostKraLocalCriterion) : (∀ᵐ y ∂μY, (∀ q : ℕ, 1 ≤ q →
    Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N
    (twistedProdSeq sys.T i j A ia ib f y))) atTop (nhds 0)) ∧ (∀ w : ℤ → ℂ, IsNilsequence w →
    Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ))
    (twistedProdSeq sys.T i j A ia ib f y) N) atTop (nhds 0))) ∧
    (1 < α → ∀ (w : ℕ → ℂ), (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) → ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w
    (twistedProdSeq sys.T i j A ia ib f y) N) atTop (nhds 0)) := by sorry
/-- **Theorem 5(b) (`thm:gaussian`(b), mixed Gaussian convergence) — Mixed atomic + decaying Gaussian actions.** Hypotheses: `r ≥ 1`, stationary Gaussian `ℤ^r`-action `gauss_at` with purely atomic finite spectral measure `σ_at` (`∃ A, A.Countable ∧ σ_at Aᶜ = 0`), independent stationary Gaussian `ℤ^r`-action `gauss_dec` with logarithmic spectral decay `HasLogSpectralDecay σ_dec C₀ α`, pairwise distinct nonzero vectors `v : Fin (k + 1) → ℤ^r`, bounded measurable observables `f`, and cited inputs `HostKraLocalCriterion` `[HK]` and `LeibmanNilsequenceConvergence` `[Leibman]`. -/
theorem theorem_5_b_mixed_gaussian {k r : ℕ} (hr : 1 ≤ r)
    {X_at X_dec : Type*} [MeasurableSpace X_at] [MeasurableSpace X_dec]
    {μ_at : Measure X_at} [IsProbabilityMeasure μ_at] {μ_dec : Measure X_dec} [IsProbabilityMeasure μ_dec]
    {σ_at σ_dec : Measure (Torus r)} [IsFiniteMeasure σ_at] {C₀ α : ℝ}
    (hσ_at : ∃ A : Set (Torus r), A.Countable ∧ σ_at Aᶜ = 0)
    (gauss_at : StationaryGaussianAction r X_at μ_at σ_at)
    (gauss_dec : StationaryGaussianAction r X_dec μ_dec σ_dec) (hdecay : HasLogSpectralDecay σ_dec C₀ α)
    (v : Fin (k + 1) → Fin r → ℤ) (hv0 : ∀ m : Fin (k + 1), v m ≠ 0) (hv_inj : Function.Injective v)
    (f : Fin (k + 1) → (X_at × X_dec) → ℂ) (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ M : ℝ, ∀ p, ‖f m p‖ ≤ M) (hHK : HostKraLocalCriterion)
    (hLeib : LeibmanNilsequenceConvergence) :
    let T : Fin (k + 1) → (X_at × X_dec) ≃ᵐ (X_at × X_dec) := fun m => (gauss_at.action.act (Multiplicative.ofAdd (v m))).prodCongr (gauss_dec.action.act (Multiplicative.ofAdd (v m)))
    let T_at : Fin (k + 1) → X_at ≃ᵐ X_at := fun m => gauss_at.action.act (Multiplicative.ofAdd (v m))
    let g : Fin (k + 1) → X_at → ℂ := fun m z => ∫ x, f m (z, x) ∂μ_dec
    ∀ᵐ p ∂(μ_at.prod μ_dec), ∀ w : ℤ → ℂ, IsNilsequence w → ∃ L : ℂ,
    Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq T f p) N) atTop (nhds L) ∧
    Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq T_at g p.1) N) atTop (nhds L) := by sorry
/-- **Theorem 5(b) (`thm:gaussian`(b), Riesz separation witness) — Singular zero-entropy Gaussian actions with logarithmic decay.** Hypotheses: `0 < α < 1 / 2` and `d : ℕ`. Constructs an explicit symmetric product probability measure `σ_dec` on `𝕋^{d+1}` (`IsProbabilityMeasure σ_dec`, matching the `d + 1`-fold product of `σ₁` on `𝕋¹`, `IsProbabilityMeasure σ₁`) and stationary Gaussian `ℤ^{d+1}`- and `ℤ`-actions `G` and `G₁` such that: (1) `σ_dec ⟂ₘ volume`, `σ_dec.map Neg.neg = σ_dec`, `fourierCoeffTorus σ_dec w = ∏ c, fourierCoeffTorus σ₁ ![w c]`, and `HasLogSpectralDecay σ_dec C₀ α`, (2) `G` has zero `ℤ^{d+1}`-entropy (`dynEntropyZr G.action P = 0`) for every finite measurable partition `P`, (3) for `r = 1`, `σ₁ ⟂ₘ volume`, `σ₁.map Neg.neg = σ₁`, `HasLogSpectralDecay σ₁ C₁ α`, and every finite measurable partition `P` has zero directional entropy `paperDirEntropy1D G₁.action v P = 0` for all `v ≠ 0` and full half-space tail `halfSpaceTail G₁.action φ P` modulo null sets for every nonzero `φ : ℤ → ℤ`. Unconditional (standard axioms only). -/
theorem theorem_5_b_riesz_separation {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (d : ℕ) :
    ∃ (σ_dec : Measure (Torus (d + 1))) (_ : IsProbabilityMeasure σ_dec)
    (μ_dec : Measure ((Fin (d + 1) → ℤ) → ℝ)) (_ : IsProbabilityMeasure μ_dec)
    (G : StationaryGaussianAction (d + 1) ((Fin (d + 1) → ℤ) → ℝ) μ_dec σ_dec)
    (σ₁ : Measure (Torus 1)) (_ : IsProbabilityMeasure σ₁)
    (μ₁ : Measure ((Fin 1 → ℤ) → ℝ)) (_ : IsProbabilityMeasure μ₁)
    (G₁ : StationaryGaussianAction 1 ((Fin 1 → ℤ) → ℝ) μ₁ σ₁), (σ_dec ⟂ₘ volume) ∧
    (σ_dec.map Neg.neg = σ_dec) ∧
    (∀ w : Fin (d + 1) → ℤ, fourierCoeffTorus σ_dec w = ∏ c : Fin (d + 1), fourierCoeffTorus σ₁ ![w c]) ∧
    (∃ C₀ : ℝ, HasLogSpectralDecay σ_dec C₀ α) ∧
    (∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (P : ((Fin (d + 1) → ℤ) → ℝ) → ι), Measurable P → dynEntropyZr G.action P = 0) ∧ (σ₁ ⟂ₘ volume) ∧
    (σ₁.map Neg.neg = σ₁) ∧ (∃ C₁ : ℝ, HasLogSpectralDecay σ₁ C₁ α) ∧
    (∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (P : ((Fin 1 → ℤ) → ℝ) → ι), Measurable P →
    (∀ v : Fin 1 → ℤ, v ≠ 0 → paperDirEntropy1D G₁.action v P = 0) ∧
    (∀ (φ : GroupHomZ (Multiplicative (Fin 1 → ℤ))), (∃ g, φ g ≠ 0) → ∀ A : Set ((Fin 1 → ℤ) → ℝ),
    MeasurableSet[⨆ g : Multiplicative (Fin 1 → ℤ),
    MeasurableSpace.comap (fun x => P (G₁.action.act g x)) inferInstance] A → ∃ B : Set ((Fin 1 → ℤ) → ℝ),
    MeasurableSet[halfSpaceTail G₁.action φ P] B ∧ μ₁ (symmDiff A B) = 0)) := by sorry
/-- **Theorem 6(a) (`thm:mixing`(a), `s = 0`) — Fixed-weight a.e. vanishing (untwisted & twisted).** Hypotheses: `r ≥ 1`, `ℤ^r`-action `actX` on `(X, μ)`, commuting extension `(Y, μY, sys)` factoring along `v : Fin (k + 1) → ℤ^r` with `v l ≠ 0` and `v l ≠ v m` (`m ≠ l`), dense mean-zero family `𝒟` satisfying `paperHasDenseMeanZeroSpan μ 𝒟` and `paperHasQuantMixing actX k 0 𝒟`, bounded measurable observables with `f l = f_l ∘ π` and `∫ f_l = 0`, and any bounded weight sequence `w`. Unconditional (standard axioms only). -/
theorem theorem_6_a_s0 {r k : ℕ} (hr : 1 ≤ r) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ) (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1))
    (hv0 : v l ≠ 0) (hvd : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m) (π : Y → X) (hπ : MeasurePreserving π μY μ)
    (sys : CommutingMPS Y μY (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = actX.act (Multiplicative.ofAdd (v m)) (π y))
    (𝒟 : Set (X → ℂ)) (h𝒟 : paperHasDenseMeanZeroSpan μ 𝒟) (hmix : paperHasQuantMixing actX k 0 𝒟)
    (f : Fin (k + 1) → Y → ℂ) (f_l : X → ℂ) (hf_meas : ∀ m : Fin (k + 1), m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m : Fin (k + 1), m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hfl_meas : Measurable f_l) (hfl_bdd : ∃ C : ℝ, ∀ x, ‖f_l x‖ ≤ C)
    (hfl_zero : ∫ x, f_l x ∂μ = 0) (hfl_eq : ∀ y, f l y = f_l (π y))
    (w : ℕ → ℂ) (hw_bdd : ∃ C : ℝ, ∀ n, ‖w n‖ ≤ C) :
    (∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f y) N) atTop (nhds 0)) ∧
    (∀ (d : ℕ) (i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l →
    ∀ (A : Y → Matrix.unitaryGroup (Fin d) ℂ), Measurable A → ∀ (a b : Fin d),
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (twistedProdSeq sys.T i j A a b f y) N)
    atTop (nhds 0)) := by sorry
/-- **Theorem 6(a) (`thm:mixing`(a), infinitely many `s ≥ 1`) — Simultaneous `U^q` and polynomial-phase vanishing (untwisted & twisted).** Hypotheses: same as `theorem_6_a_s0`, replacing `s = 0` mixing by `paperHasQuantMixing actX k s 𝒟` for arbitrarily large `s ≥ 1`. Yields a single full-measure set on which `‖·‖_{U^q([1, N])} → 0` for all `q ≥ 1` and polynomial-phase weighted averages vanish for all `P : Polynomial ℝ`. Unconditional (standard axioms only). -/
theorem theorem_6_a_inf {r k : ℕ} (hr : 1 ≤ r) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ) (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1))
    (hv0 : v l ≠ 0) (hvd : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m) (π : Y → X) (hπ : MeasurePreserving π μY μ)
    (sys : CommutingMPS Y μY (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = actX.act (Multiplicative.ofAdd (v m)) (π y))
    (𝒟 : Set (X → ℂ)) (h𝒟 : paperHasDenseMeanZeroSpan μ 𝒟)
    (hmix : ∀ S : ℕ, ∃ s : ℕ, S ≤ s ∧ 1 ≤ s ∧ paperHasQuantMixing actX k s 𝒟)
    (f : Fin (k + 1) → Y → ℂ) (f_l : X → ℂ) (hf_meas : ∀ m : Fin (k + 1), m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m : Fin (k + 1), m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hfl_meas : Measurable f_l) (hfl_bdd : ∃ C : ℝ, ∀ x, ‖f_l x‖ ≤ C)
    (hfl_zero : ∫ x, f_l x ∂μ = 0) (hfl_eq : ∀ y, f l y = f_l (π y)) : (∀ᵐ y ∂μY, (∀ q : ℕ, 1 ≤ q →
    Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (prodSeq sys.T f y))) atTop (nhds 0)) ∧
    (∀ P : Polynomial ℝ,
    Tendsto (fun N : ℕ => multAvg (fun n => ePhase (P.eval (n : ℝ))) (prodSeq sys.T f y) N)
    atTop (nhds 0))) ∧ (∀ (d : ℕ) (i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l →
    ∀ (A : Y → Matrix.unitaryGroup (Fin d) ℂ), Measurable A → ∀ (a b : Fin d), ∀ᵐ y ∂μY, (∀ q : ℕ, 1 ≤ q →
    Tendsto (fun N : ℕ =>
    gowersNorm q N (truncSeq N (twistedProdSeq sys.T i j A a b f y))) atTop (nhds 0)) ∧ (∀ P : Polynomial ℝ,
    Tendsto (fun N : ℕ => multAvg (fun n => ePhase (P.eval (n : ℝ))) (twistedProdSeq sys.T i j A a b f y) N)
    atTop (nhds 0))) := by sorry
/-- **Theorem 6(b) (`thm:mixing`(b)) — Sharpness of `l`-transversality even with trivial `Π(T_3)`.** On `X = (ℤ → Bool) × (ℤ → Bool)` with fair Bernoulli product measure `μ = paperBernoulliMeasure Bool × paperBernoulliMeasure Bool`, constructs a commuting `ℤ^2`-action `act`, three generators `gens = (T_1, T_2, T_3)` with `T_3`-action `actT3`, homomorphism `φ`, full covariant filtration `ℱ`, and measurable `1`-bounded observables `f_1, f_2, f_3` such that: (1) `l`-transversality fails at slot `l = 2` solely at index `1` (`φ(T_3) ≠ 0`, `φ(T_3) ≠ φ(T_1)`, `φ(T_3) = φ(T_2)`), (2) `ℱ` is full (`ℱ.join = inferInstance`) with tail `ℱ.tail = B(X_1)` mod null sets, (3) `E[f_3 | ℱ.tail] = 0` a.e., (4) `Π(T_3)` is trivial (`μ s ∈ {0, 1}` for all `s ∈ pinskerFactor actT3`) and `E[f_3 | pinskerFactor actT3] = 0` a.e., (5) `f_1(T_1^n x) f_2(T_2^n x) f_3(T_3^n x) = 1` identically for all `n ∈ ℤ` and `x ∈ X`. Unconditional (standard axioms only). -/
theorem theorem_6_b_sharpness :
    let X := (ℤ → Bool) × (ℤ → Bool)
    let μ : Measure X := (paperBernoulliMeasure Bool).prod (paperBernoulliMeasure Bool)
    ∃ (act : AbelianMPS (Multiplicative (Fin 2 → ℤ)) X μ) (actT3 : AbelianMPS (Multiplicative ℤ) X μ)
    (gens : Fin 3 → Multiplicative (Fin 2 → ℤ)) (φ : GroupHomZ (Multiplicative (Fin 2 → ℤ)))
    (ℱ : CovariantFiltration act φ) (f₁ f₂ f₃ : X → ℂ),
    (∀ x, actT3.act (Multiplicative.ofAdd (1 : ℤ)) x = act.act (gens 2) x) ∧
    Measurable f₁ ∧ Measurable f₂ ∧ Measurable f₃ ∧
    (∀ x, ‖f₁ x‖ ≤ 1) ∧ (∀ x, ‖f₂ x‖ ≤ 1) ∧ (∀ x, ‖f₃ x‖ ≤ 1) ∧ (¬ IsLTransverse gens 2 φ) ∧
    (φ (gens 2) ≠ 0 ∧ φ (gens 2) ≠ φ (gens 0) ∧ φ (gens 2) = φ (gens 1)) ∧
    ℱ.join = (inferInstance : MeasurableSpace X) ∧ (∀ s, MeasurableSet[ℱ.tail] s →
    ∃ A : Set (ℤ → Bool), MeasurableSet A ∧ s =ᵐ[μ] Prod.fst ⁻¹' A) ∧
    (∀ A : Set (ℤ → Bool), MeasurableSet A → MeasurableSet[ℱ.tail] (Prod.fst ⁻¹' A)) ∧ (μ[f₃ | ℱ.tail] =ᵐ[μ] 0) ∧
    (∀ s, MeasurableSet[pinskerFactor actT3] s → μ s = 0 ∨ μ s = 1) ∧
    (μ[f₃ | pinskerFactor actT3] =ᵐ[μ] 0) ∧ (∀ n : ℤ, ∀ x : X, f₁ (zpowMap (act.act (gens 0)) n x) *
    f₂ (zpowMap (act.act (gens 1)) n x) * f₃ (zpowMap (act.act (gens 2)) n x) = 1) := by sorry

end BoxGowers.Paper
