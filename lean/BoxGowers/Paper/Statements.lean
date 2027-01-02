-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoxGowers.Defs
public import BoxGowers.StatementDefs
import BoxGowers.Proofs.Lemma7_Gowers
import BoxGowers.Proofs.Remark8_Lacunary
import BoxGowers.Proofs.Lemma9_CRS
import BoxGowers.Proofs.Lemma10_EdgeCover
import BoxGowers.Proofs.Lemma11_Collision
import BoxGowers.Proofs.Theorem1_Box
import BoxGowers.Proofs.Theorem2_Halfspace
import BoxGowers.Proofs.Corollary3_Pinsker
import BoxGowers.Proofs.Theorem4a_QuasigroupCA
import BoxGowers.Proofs.Theorem4b_AlgebraicCore
import BoxGowers.Proofs.Theorem4_ZeroEnt
import BoxGowers.Proofs.Theorem5a_GaussianBoost
import BoxGowers.Proofs.RieszMeasure
import BoxGowers.Proofs.Theorem5b_RieszCore
import BoxGowers.Proofs.Theorem5b_MixedGaussian
import BoxGowers.Proofs.Theorem6a_Mixing
import BoxGowers.Proofs.Theorem6b_Sharpness

/-!
# BoxGowers.Paper.Statements — Complete Comparator-ready Headline Statements for the paper

Contains all 24 compared main theorems (Theorems 1, 2, 4, 5, 6 and Corollary 3) plus
the 6 supporting library declarations (Lemmas 7, 9, 10, 11 and Remark 8) of the paper
("Finite-Scale Box Seminorms Control Gowers Uniformity for Commuting Maps").

The comments above the compared theorems name all hypotheses. All other comments of the
library, also those at the head of a file, are short descriptions. They do not always
repeat each hypothesis. What is proved is the Lean statement below the comment.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Topology

set_option warn.classDefReducibility false

namespace BoxGowers.Paper

universe u v w

/-! ### Private bridge lemmas equating `StatementDefs` primitives with internal proof definitions -/

private lemma paperHkCorrAvg_eq (r H N : ℕ) (a : ℤ → ℂ) :
    paperHkCorrAvg r H N a = hkCorrAvg r H N a := rfl

private lemma paperCovEdge_eq {V : Type*} (cov : V → V → ℝ) (e : Sym2 V) :
    paperCovEdge cov e = covEdge cov e := by
  induction e using Sym2.inductionOn with
  | mk u w => rfl

private lemma paperNatExtPhi_eq {X₀ : Type*} [MeasurableSpace X₀] (Φ : X₀ → X₀) :
    paperNatExtPhi Φ = natExtPhi Φ :=
  MeasurableEquiv.ext (funext fun _ => rfl)

private lemma paperNatExtLiftAut_eq {X₀ : Type*} [MeasurableSpace X₀] {Φ : X₀ → X₀}
    (h : X₀ ≃ᵐ X₀) (hcomm : ∀ x : X₀, Φ (h x) = h (Φ x)) :
    paperNatExtLiftAut h hcomm = natExtLiftAut h hcomm :=
  MeasurableEquiv.ext (funext fun _ => rfl)

private lemma paperNegLastCoordHom_eq (d : ℕ) :
    paperNegLastCoordHom d = AdaptedLaurentPoly.negLastCoordHom d := rfl

private lemma laurentSuccEquiv_paperLastBasisVec {K : Type*} [CommRing K] (d : ℕ) (n : ℤ) :
    laurentSuccEquiv K d (AddMonoidAlgebra.single (paperLastBasisVec d n) (1 : K)) =
      LaurentPolynomial.T n := by
  rw [laurentSuccEquiv_single]
  have hinit : Fin.init (paperLastBasisVec d n) = (0 : Fin d → ℤ) := by
    ext i; exact Fin.snoc_castSucc (α := fun _ => ℤ) n (0 : Fin d → ℤ) i
  have hlast : (paperLastBasisVec d n) (Fin.last d) = n :=
    Fin.snoc_last (α := fun _ => ℤ) n (0 : Fin d → ℤ)
  rw [hinit, hlast]
  have hone : AddMonoidAlgebra.single (0 : Fin d → ℤ) (1 : K) = 1 := rfl
  rw [hone, map_one, one_mul]

private lemma laurentSuccEquiv_single_paperLift {K : Type*} [CommRing K] (d : ℕ)
    (g : LaurentRing K d) :
    laurentSuccEquiv K d (paperLiftLaurentHom K d g) = LaurentPolynomial.C g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | single a r =>
    rw [paperLiftLaurentHom, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, laurentSuccEquiv_single]
    have hinit : Fin.init (paperSnocZeroAddHom d a) = a := by
      ext i; exact Fin.snoc_castSucc (α := fun _ => ℤ) (0 : ℤ) a i
    have hlast : (paperSnocZeroAddHom d a) (Fin.last d) = 0 :=
      Fin.snoc_last (α := fun _ => ℤ) (0 : ℤ) a
    rw [hinit, hlast, LaurentPolynomial.T_zero, mul_one]

/-! ### 1. Theorem 1 (Finite-Scale Box Seminorm Control, Unconditional) -/

/-- **Theorem 1(a) (`thm:box`(a), eq. (1.4)) — Untwisted weighted `L^2` box control.**
Hypotheses: a commuting probability-preserving system `sys` of `k + 1` transformations on
`(X, μ)`, a distinguished slot `l`, measurable `1`-bounded observables `f`, scale `N ≥ 1`,
and arbitrary `1`-bounded weights `w`. Unconditional (standard axioms only). -/
theorem theorem_1_a_l2
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (sys : CommutingMPS X μ (k + 1)) (l : Fin (k + 1))
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    (∫ x, ‖multAvg w (prodSeq sys.T f x) N‖ ^ 2 ∂μ) ^ (2 ^ k) ≤
      (Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
        ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖ :=
  theorem1a_l2 sys l f hf_meas hf_bdd hN w hw

/-- **Theorem 1(a) (`thm:box`(a), eq. (1.5)) — Untwisted finite-interval Gowers `U^{s+1}` box control.**
Hypotheses: a commuting probability-preserving system `sys` of `k + 1` transformations on
`(X, μ)`, a distinguished slot `l`, measurable `1`-bounded observables `f`, scale `N ≥ 1`,
and Gowers order `s ≥ 1`. Unconditional (standard axioms only). -/
theorem theorem_1_a_gowers
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (sys : CommutingMPS X μ (k + 1)) (l : Fin (k + 1))
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    (∫ x, (gowersPow (s + 1) N (truncSeq N (prodSeq sys.T f x))).re ∂μ) ^ (2 ^ k) ≤
      (Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
        ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ‖∫ x, iterMapMulDiff
              (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                (fun m : Fin k => slotDirections sys.T l m.succ))
              (Fin.append (fun j => (h j).1) (fun m => (u m).1))
              (f l) x ∂μ‖ :=
  theorem1a_gowers sys l f hf_meas hf_bdd hN hs

/-- **Theorem 1(b) (`thm:box`(b), eq. (1.6)) — Unitary-cocycle twisted weighted `L^2` box control.**
Hypotheses: a commuting probability-preserving system `sys` of `k + 1` transformations on
`(X, μ)`, indices `l, i, j` with `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable unitary cocycle
`A : X → U(d)`, matrix coordinates `a, b : Fin d`, measurable `1`-bounded observables `f`,
scale `N ≥ 1`, and `1`-bounded weights `w`. Unconditional (standard axioms only). -/
theorem theorem_1_b_cocycle_l2
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (a b : Fin d) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    (∫ x, ‖multAvg w (twistedProdSeq sys.T i j A a b f x) N‖ ^ 2 ∂μ) ^ (2 ^ k) ≤
      ((d : ℝ) ^ (2 ^ (k + 1)) * Bconst (k + 1) / (N : ℝ) ^ (k + 1)) *
        ∑ u : Fin (k + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖∫ x, iterMapMulDiff (slotDirections sys.T l) (fun r => (u r).1) (f l) x ∂μ‖ :=
  theorem1b_cocycle_l2 sys l i j hij hil hjl A hA a b f hf_meas hf_bdd hN w hw

/-- **Theorem 1(b) (`thm:box`(b), eq. (1.7)) — Unitary-cocycle twisted Gowers `U^{s+1}` box control.**
Hypotheses: a commuting probability-preserving system `sys` of `k + 1` transformations on
`(X, μ)`, indices `l, i, j` with `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable unitary cocycle
`A : X → U(d)`, matrix coordinates `a, b : Fin d`, measurable `1`-bounded observables `f`,
scale `N ≥ 1`, and Gowers order `s ≥ 1`. Unconditional (standard axioms only; discharges
positivity and the `U^{s+1}` triangle inequality from Lemma 7(a)). -/
theorem theorem_1_b_cocycle_gowers
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k d : ℕ} (sys : CommutingMPS X μ (k + 1)) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (A : X → Matrix.unitaryGroup (Fin d) ℂ) (hA : Measurable A)
    (a b : Fin d) (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m x, ‖f m x‖ ≤ 1)
    {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    (∫ x, (gowersPow (s + 1) N (truncSeq N (twistedProdSeq sys.T i j A a b f x))).re ∂μ) ^ (2 ^ k) ≤
      ((d : ℝ) ^ (2 ^ (s + (k + 1))) * Dconst (k + 1) s / (N : ℝ) ^ (s + (k + 1))) *
        ∑ h : Fin (s + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∑ u : Fin k → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ‖∫ x, iterMapMulDiff
              (Fin.append (fun _ : Fin (s + 1) => slotDirections sys.T l 0)
                (fun m : Fin k => slotDirections sys.T l m.succ))
              (Fin.append (fun j => (h j).1) (fun m => (u m).1))
              (f l) x ∂μ‖ :=
  theorem1b_cocycle_gowers_of_triangle sys l i j hij hil hjl A hA a b f hf_meas hf_bdd hN hs
    (fun _ hg => lemma7a_re_nonneg hN (by omega) hg)
    (fun _ _ hg₁ hg₂ => lemma7a_triangle hN (by omega) hg₁ hg₂)

/-! ### 2. Theorem 2 (Half-Space Tail Reduction) -/

/-- **Theorem 2(a) (`thm:halfspace`(a), untwisted) — Martingale-difference power-saving decay.**
Hypotheses: `k : ℕ` (for `k + 1` commuting maps). For a constant `C ≥ 0` depending only on `k`
(respectively `k, s`), every probability-preserving abelian action `α`, `l`-transverse
homomorphism `φ`, `G`-covariant `φ`-filtration `ℱ`, `1`-bounded observables `f` with `f l` a
`φ`-martingale difference at level `m₀`, scale `N ≥ 1`, and `1`-bounded weights `w` satisfy
`O(N^{-2^{-k}})` decay in `L^2` and `U^{s+1}`. Unconditional (standard axioms only). -/
theorem theorem_2_a_untwisted (k : ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ {G : Type u} [CommGroup G] {X : Type v} {_mX : MeasurableSpace X} {μ : Measure X}
        [IsProbabilityMeasure μ] (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
        (φ : GroupHomZ G), IsLTransverse T l φ →
        ∀ (ℱ : CovariantFiltration α φ) (m₀ : ℤ) (f : Fin (k + 1) → X → ℂ),
          (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) → IsMartingaleDiff ℱ m₀ (f l) →
          ∀ (N : ℕ), 1 ≤ N → ∀ (w : ℕ → ℂ), (∀ n, ‖w n‖ ≤ 1) →
            ∫ x, ‖multAvg w (prodSeq (fun m => α.act (T m)) f x) N‖ ^ 2 ∂μ ≤
              C * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) ∧
    (∀ (s : ℕ), 1 ≤ s → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {G : Type u} [CommGroup G] {X : Type v} {_mX : MeasurableSpace X} {μ : Measure X}
        [IsProbabilityMeasure μ] (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
        (φ : GroupHomZ G), IsLTransverse T l φ →
        ∀ (ℱ : CovariantFiltration α φ) (m₀ : ℤ) (f : Fin (k + 1) → X → ℂ),
          (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) → IsMartingaleDiff ℱ m₀ (f l) →
          ∀ (N : ℕ), 1 ≤ N →
            ∫ x, (gowersNorm (s + 1) N
                (truncSeq N (prodSeq (fun m => α.act (T m)) f x))) ^ (2 ^ (s + 1)) ∂μ ≤
              C * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) := by
  refine ⟨⟨thm2L2Const k 1, ?_, ?_⟩, fun s hs => ⟨thm2GowersConst k s 1, ?_, ?_⟩⟩
  · unfold thm2L2Const Bconst; positivity
  · intro G _ X mX μ _ α T l φ hφ ℱ m₀ f hf_meas hf_bdd hd N hN w hw
    exact (theorem2a_martingale_decay_untwisted α T l φ hφ ℱ f hf_meas hf_bdd hd hN).1 w hw
  · unfold thm2GowersConst Dconst Bconst
    split_ifs <;> positivity
  · intro G _ X mX μ _ α T l φ hφ ℱ m₀ f hf_meas hf_bdd hd N hN
    exact (theorem2a_martingale_decay_untwisted α T l φ hφ ℱ f hf_meas hf_bdd hd hN).2 s hs

/-- **Theorem 2(a) (`thm:halfspace`(a), twisted) — Unitary-cocycle martingale-difference decay.**
Hypotheses: `k, d₀ : ℕ`. For a constant `C ≥ 0` depending only on `k, d₀` (respectively
`k, s, d₀`), every probability-preserving abelian action `α`, `l`-transverse `φ`, `G`-covariant
`φ`-filtration `ℱ`, distinct indices `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable unitary cocycle
`A : X → U(d₀)`, matrix entry `(a, b)`, `1`-bounded observables `f` with `f l` a `φ`-martingale
difference, scale `N ≥ 1`, and `1`-bounded weights `w` satisfy `O(N^{-2^{-k}})` decay.
Unconditional (standard axioms only). -/
theorem theorem_2_a_twisted (k d₀ : ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ {G : Type u} [CommGroup G] {X : Type v} {_mX : MeasurableSpace X} {μ : Measure X}
        [IsProbabilityMeasure μ] (α : AbelianMPS G X μ) (T : Fin (k + 1) → G)
        (l i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l →
        ∀ (φ : GroupHomZ G), IsLTransverse T l φ →
        ∀ (ℱ : CovariantFiltration α φ) (m₀ : ℤ)
          (A : X → Matrix.unitaryGroup (Fin d₀) ℂ), Measurable A →
        ∀ (a b : Fin d₀) (f : Fin (k + 1) → X → ℂ),
          (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) → IsMartingaleDiff ℱ m₀ (f l) →
          ∀ (N : ℕ), 1 ≤ N → ∀ (w : ℕ → ℂ), (∀ n, ‖w n‖ ≤ 1) →
            ∫ x, ‖multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f x) N‖ ^ 2 ∂μ ≤
              C * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) ∧
    (∀ (s : ℕ), 1 ≤ s → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {G : Type u} [CommGroup G] {X : Type v} {_mX : MeasurableSpace X} {μ : Measure X}
        [IsProbabilityMeasure μ] (α : AbelianMPS G X μ) (T : Fin (k + 1) → G)
        (l i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l →
        ∀ (φ : GroupHomZ G), IsLTransverse T l φ →
        ∀ (ℱ : CovariantFiltration α φ) (m₀ : ℤ)
          (A : X → Matrix.unitaryGroup (Fin d₀) ℂ), Measurable A →
        ∀ (a b : Fin d₀) (f : Fin (k + 1) → X → ℂ),
          (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) → IsMartingaleDiff ℱ m₀ (f l) →
          ∀ (N : ℕ), 1 ≤ N →
            ∫ x, (gowersNorm (s + 1) N
                (truncSeq N (twistedProdSeq (fun m => α.act (T m)) i j A a b f x))) ^ (2 ^ (s + 1)) ∂μ ≤
              C * (N : ℝ) ^ (-(2 : ℝ) ^ (-(k : ℤ)))) := by
  refine ⟨⟨thm2L2Const k d₀, ?_, ?_⟩, fun s hs => ⟨thm2GowersConst k s d₀, ?_, ?_⟩⟩
  · unfold thm2L2Const Bconst; positivity
  · intro G _ X mX μ _ α T l i j hij hil hjl φ hφ ℱ m₀ A hA a b f hf_meas hf_bdd hd N hN w hw
    exact (theorem2a_martingale_decay_twisted α T l i j hij hil hjl φ hφ ℱ A hA a b f
      hf_meas hf_bdd hd hN).1 w hw
  · unfold thm2GowersConst Dconst Bconst
    split_ifs <;> positivity
  · intro G _ X mX μ _ α T l i j hij hil hjl φ hφ ℱ m₀ A hA a b f hf_meas hf_bdd hd N hN
    exact (theorem2a_martingale_decay_twisted α T l i j hij hil hjl φ hφ ℱ A hA a b f
      hf_meas hf_bdd hd hN).2 s hs

/-- **Theorem 2(b) (`thm:halfspace`(b), untwisted) — Single-filtration half-space tail reduction.**
Hypotheses: probability-preserving abelian action `α`, `l`-transverse homomorphism `φ`,
`G`-covariant `φ`-filtration `ℱ`, bounded measurable observables `f` with `f l` measurable for
`ℱ.join` and `E[f l | ℱ.tail] = 0` a.e., plus cited published input `HostKraLocalCriterion` `[HK]`. -/
theorem theorem_2_b_untwisted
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
        atTop (nhds 0)) :=
  theorem2b_tail_reduction_untwisted α T l φ hφ ℱ f hf_meas hf_bdd hfl_sm hfl_tail hHK

/-- **Theorem 2(b) (`thm:halfspace`(b), twisted) — Unitary-cocycle single-filtration tail reduction.**
Hypotheses: same as `theorem_2_b_untwisted`, plus indices `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable
unitary cocycle `A : X → U(d₀)`, matrix coordinates `a, b`, and cited input
`HostKraLocalCriterion` `[HK]`. -/
theorem theorem_2_b_twisted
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
        atTop (nhds 0)) :=
  theorem2b_tail_reduction_twisted α T l i j hij hil hjl φ hφ ℱ A hA a b f
    hf_meas hf_bdd hfl_sm hfl_tail hHK

/-- **Theorem 2(c) (`thm:halfspace`(c), untwisted) — Joint half-space tail `Π_{half,l}(X)` reduction.**
Hypotheses: probability-preserving abelian action `α`, `k + 1` group elements `T`, slot `l`,
bounded measurable observables `f` with `E[f l | piHalf α T l] = 0` a.e., and cited input
`HostKraLocalCriterion` `[HK]`. -/
theorem theorem_2_c_untwisted
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_orth : μ[f l | piHalf α T l] =ᵐ[μ] 0)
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
        atTop (nhds 0)) :=
  theorem2c_joint_halfspace_untwisted α T l f hf_meas hf_bdd hfl_orth hHK

/-- **Theorem 2(c) (`thm:halfspace`(c), twisted) — Unitary-cocycle joint half-space tail reduction.**
Hypotheses: same as `theorem_2_c_untwisted`, plus indices `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable
unitary cocycle `A : X → U(d₀)`, matrix coordinates `a, b`, and cited input
`HostKraLocalCriterion` `[HK]`. -/
theorem theorem_2_c_twisted
    {G : Type*} [CommGroup G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k d₀ : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A)
    (a b : Fin d₀)
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_orth : μ[f l | piHalf α T l] =ᵐ[μ] 0)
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
        atTop (nhds 0)) :=
  theorem2c_joint_halfspace_twisted α T l i j hij hil hjl A hA a b f hf_meas hf_bdd hfl_orth hHK

/-! ### 3. Corollary 3 (Full-Group Pinsker Reduction) -/

/-- **Corollary 3 (`cor:pinsker`, untwisted) — Full-group Pinsker factor reduction.**
Hypotheses: finitely generated abelian group `G` acting via `α`, slot `l` with `T l` and all
differences `T l * (T m)⁻¹` (`m ≠ l`) of infinite order (`orderOf = 0`), bounded measurable
observables `f` with `E[f l | pinskerFactor α] = 0` a.e., and cited input
`HostKraLocalCriterion` `[HK]`. -/
theorem corollary_3_untwisted
    {G : Type*} [CommGroup G] [Group.FG G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l : Fin (k + 1))
    (hTl_inf : orderOf (T l) = 0)
    (hdiff_inf : ∀ m : Fin (k + 1), m ≠ l → orderOf (T l * (T m)⁻¹) = 0)
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_pinsker : μ[f l | pinskerFactor α] =ᵐ[μ] 0)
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
        atTop (nhds 0)) :=
  corollary3_pinsker_untwisted α T l hTl_inf hdiff_inf f hf_meas hf_bdd hfl_pinsker hHK

/-- **Corollary 3 (`cor:pinsker`, twisted) — Unitary-cocycle full-group Pinsker reduction.**
Hypotheses: same as `corollary_3_untwisted`, plus indices `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable
unitary cocycle `A : X → U(d₀)`, matrix coordinates `a, b`, and cited input
`HostKraLocalCriterion` `[HK]`. -/
theorem corollary_3_twisted
    {G : Type*} [CommGroup G] [Group.FG G]
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {k d₀ : ℕ} (α : AbelianMPS G X μ) (T : Fin (k + 1) → G) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hTl_inf : orderOf (T l) = 0)
    (hdiff_inf : ∀ m : Fin (k + 1), m ≠ l → orderOf (T l * (T m)⁻¹) = 0)
    (A : X → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A)
    (a b : Fin d₀)
    (f : Fin (k + 1) → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl_pinsker : μ[f l | pinskerFactor α] =ᵐ[μ] 0)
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
        atTop (nhds 0)) :=
  corollary3_pinsker_twisted α T l i j hij hil hjl hTl_inf hdiff_inf A hA a b f
    hf_meas hf_bdd hfl_pinsker hHK

/-! ### 4. Theorem 4 (Zero-Entropy Systems Beyond Pinsker) -/

/-- **Theorem 4(a) (`thm:zeroent`(a), extension reduction) — Natural extension reduction (untwisted & twisted).**
Hypotheses: measurable endomorphism `Φ : X₀ → X₀`, natural extension `(NaturalExtSpace Φ, μt)`
with `MeasurePreserving (paperNatExtProj 0) μt μ₀`, commuting extension `(Y, μY, sys)` with
factor map `π : Y → NaturalExtSpace Φ` satisfying `π(T_m y) = h̃_m(Φ̃^{a_m}(π y))` where `h_m`
commute with `Φ`, slot `l` satisfies `a l ≠ 0` and `a l ≠ a m` (`m ≠ l`), bounded measurable
observables with `f l = fl ∘ π` and `E[fl | π₀⁻¹(T(Φ))] = 0` a.e., and cited input
`HostKraLocalCriterion` `[HK]`. -/
theorem theorem_4_a_extension
    {X₀ : Type*} [mX₀ : MeasurableSpace X₀] {μ₀ : Measure X₀}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    {μt : Measure (NaturalExtSpace Φ)}
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    {k : ℕ} (sys : CommutingMPS Y μY (k + 1))
    (π : Y → NaturalExtSpace Φ) (hπ : Measurable π)
    (hπ_mp : MeasurePreserving π μY μt)
    (hπ0_mp : MeasurePreserving (paperNatExtProj (Φ := Φ) 0) μt μ₀)
    (a : Fin (k + 1) → ℤ) (l : Fin (k + 1))
    (hl0 : a l ≠ 0) (hldist : ∀ m : Fin (k + 1), m ≠ l → a l ≠ a m)
    (h : Fin (k + 1) → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hlift : ∀ (m : Fin (k + 1)) (y : Y),
      π (sys.T m y) =
        paperNatExtLiftAut (h m) (hcomm m) (((paperNatExtPhi Φ).toEquiv ^ a m) (π y)))
    (fl : NaturalExtSpace Φ → ℂ) (hfl_meas : Measurable fl)
    (hfl_bdd : ∃ C : ℝ, ∀ x, ‖fl x‖ ≤ C)
    (hfl_tail : μt[fl | MeasurableSpace.comap (paperNatExtProj 0) (paperEndoTailSigma Φ)] =ᵐ[μt] 0)
    (f : Fin (k + 1) → Y → ℂ) (hf_slot : f l = fl ∘ π)
    (hf_meas : ∀ m, m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m, m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hHK : HostKraLocalCriterion) :
    ((∀ᵐ y ∂μY,
      (∀ s : ℕ, 1 ≤ s →
        Tendsto (fun N : ℕ =>
          gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T f y)))
          atTop (nhds 0)) ∧
      (∀ w : ℤ → ℂ, IsNilsequence w →
        Tendsto (fun N : ℕ =>
          multAvg (fun n => w (n : ℤ)) (prodSeq sys.T f y) N)
          atTop (nhds 0))) ∧
     (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
      ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f y) N)
        atTop (nhds 0))) ∧
    (∀ (d₀ : ℕ) (i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l →
      ∀ (A : Y → Matrix.unitaryGroup (Fin d₀) ℂ), Measurable A →
      ∀ (a₀ b₀ : Fin d₀),
      (∀ᵐ y ∂μY,
        (∀ s : ℕ, 1 ≤ s →
          Tendsto (fun N : ℕ =>
            gowersNorm (s + 1) N
              (truncSeq N (twistedProdSeq sys.T i j A a₀ b₀ f y)))
            atTop (nhds 0)) ∧
        (∀ w : ℤ → ℂ, IsNilsequence w →
          Tendsto (fun N : ℕ =>
            multAvg (fun n => w (n : ℤ))
              (twistedProdSeq sys.T i j A a₀ b₀ f y) N)
            atTop (nhds 0))) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ y ∂μY, Tendsto
          (fun N : ℕ => multAvg w (twistedProdSeq sys.T i j A a₀ b₀ f y) N)
          atTop (nhds 0))) := by
  have hlift' : ∀ (m : Fin (k + 1)) (y : Y),
      π (sys.T m y) = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) (π y)) := by
    intro m y
    simpa only [paperNatExtLiftAut_eq, paperNatExtPhi_eq] using hlift m y
  refine ⟨theorem4a_natural_extension_untwisted Φ hΦ sys π hπ hπ_mp hπ0_mp a l hl0 hldist h hcomm
    hlift' fl hfl_meas hfl_bdd hfl_tail f hf_slot hf_meas hf_bdd hHK,
    fun d₀ i j hij hil hjl A hA a₀ b₀ =>
      theorem4a_natural_extension_twisted Φ hΦ sys π hπ hπ_mp hπ0_mp a l i j hij hil hjl
        hl0 hldist h hcomm hlift' A hA a₀ b₀ fl hfl_meas hfl_bdd hfl_tail f hf_slot
        hf_meas hf_bdd hHK⟩

/-- **Theorem 4(a) (`thm:zeroent`(a), exact convergence) — Simultaneous nilsequence convergence on exact natural extensions.**
Hypotheses: exact measurable endomorphism `Φ` (trivial tail `paperEndoTailSigma Φ`), natural
extension `(NaturalExtSpace Φ, μt)` with commuting maps `T_m = h̃_m ∘ Φ̃^{a_m}` for pairwise
distinct nonzero exponents `a_m`, bounded measurable observables `f`, and cited inputs
`HostKraLocalCriterion` `[HK]` and `LeibmanNilsequenceConvergence` `[Leibman]`. -/
theorem theorem_4_a_exact_convergence
    {X₀ : Type*} [mX₀ : MeasurableSpace X₀] {μ₀ : Measure X₀}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    {μt : Measure (NaturalExtSpace Φ)} [IsProbabilityMeasure μt]
    (hπ0_mp : MeasurePreserving (paperNatExtProj (Φ := Φ) 0) μt μ₀)
    (hexact : ∀ E : Set X₀, MeasurableSet[paperEndoTailSigma Φ] E → μ₀ E = 0 ∨ μ₀ E = 1)
    {k : ℕ} (sys : CommutingMPS (NaturalExtSpace Φ) μt (k + 1))
    (a : Fin (k + 1) → ℤ) (ha_ne : ∀ m, a m ≠ 0) (ha_inj : Function.Injective a)
    (h : Fin (k + 1) → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hsys : ∀ (m : Fin (k + 1)) (x : NaturalExtSpace Φ),
      sys.T m x = paperNatExtLiftAut (h m) (hcomm m) (((paperNatExtPhi Φ).toEquiv ^ a m) x))
    (f : Fin (k + 1) → NaturalExtSpace Φ → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hHK : HostKraLocalCriterion)
    (hLeib : LeibmanNilsequenceConvergence) :
    ∀ᵐ x ∂μt, ∀ w : ℤ → ℂ, IsNilsequence w →
      ∃ Lw : ℂ,
        Tendsto (fun N : ℕ =>
          ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n)
          atTop (nhds Lw) ∧
        Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq sys.T f x) N)
          atTop (nhds (Lw * ∏ m : Fin (k + 1), ∫ y, f m y ∂μt)) := by
  have hsys' : ∀ (m : Fin (k + 1)) (x : NaturalExtSpace Φ),
      sys.T m x = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) x) := by
    intro m x
    simpa only [paperNatExtLiftAut_eq, paperNatExtPhi_eq] using hsys m x
  exact theorem4a_exact_convergence Φ hΦ hπ0_mp hexact sys a ha_ne ha_inj h hcomm hsys'
    f hf_meas hf_bdd hHK hLeib

/-- **Theorem 4(a) (`thm:zeroent`(a), quasigroup CA & order-5 loop) — Bipermutive quasigroup cellular automata.**
Hypotheses: a finite quasigroup `(A, op)` with `2 ≤ |A|`. Establishes:
(1) `bipermutiveCA op` preserves the uniform Bernoulli measure `paperBernoulliMeasure A`,
(2) commutes with `leftShift`,
(3) is exact (trivial tail `paperEndoTailSigma`),
(4) its natural extension carries an invariant probability measure `μt` and commuting `ℤ^2`-action
generated by spatial `leftShift` and time shift `paperNatExtPhi` whose generating time-0
coordinate partition has zero `ℤ^2`-entropy (`dynEntropyZr = 0`),
(5) `order5LoopOp` is a non-associative loop of order `5` not isotopic to any group.
Unconditional (standard axioms only). -/
theorem theorem_4_a_quasigroup_ca
    {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (op : A → A → A) (hop : IsQuasigroup op) (hcard : 2 ≤ Fintype.card A) :
    MeasurePreserving (bipermutiveCA op) (paperBernoulliMeasure A) (paperBernoulliMeasure A) ∧
    (bipermutiveCA op ∘ leftShift = leftShift ∘ bipermutiveCA op) ∧
    (∀ E : Set (ℤ → A), MeasurableSet[paperEndoTailSigma (bipermutiveCA op)] E →
      paperBernoulliMeasure A E = 0 ∨ paperBernoulliMeasure A E = 1) ∧
    (∃ (μt : Measure (NaturalExtSpace (bipermutiveCA op)))
       (_ : IsProbabilityMeasure μt)
       (act : AbelianMPS (Multiplicative (Fin 2 → ℤ)) (NaturalExtSpace (bipermutiveCA op)) μt),
      MeasurePreserving (paperNatExtProj 0) μt (paperBernoulliMeasure A) ∧
      (∀ x, act.act (Multiplicative.ofAdd ![0, 1]) x = paperNatExtPhi (bipermutiveCA op) x) ∧
      (∀ x n, (act.act (Multiplicative.ofAdd ![1, 0]) x).1 n = leftShift (x.1 n)) ∧
      (⨆ g : Multiplicative (Fin 2 → ℤ),
        MeasurableSpace.comap (fun x => (act.act g x).1 0 0) ⊤) =
        (inferInstance : MeasurableSpace (NaturalExtSpace (bipermutiveCA op))) ∧
      dynEntropyZr act (fun x => x.1 0 0) = 0) ∧
    IsQuasigroup order5LoopOp ∧
    ((∀ x : Fin 5, order5LoopOp 0 x = x) ∧ (∀ x : Fin 5, order5LoopOp x 0 = x)) ∧
    (order5LoopOp (order5LoopOp 1 2) 3 ≠ order5LoopOp 1 (order5LoopOp 2 3)) ∧
    (∀ (G : Type) [Group G], ¬ IsIsotopic order5LoopOp (fun x y : G => x * y)) := by
  have hsum := theorem4a_quasigroup_ca_summary op hop hcard
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  refine ⟨hsum.1, hsum.2.1, hsum.2.2.1, ?_, hsum.2.2.2.2.1, hsum.2.2.2.2.2.1,
    hsum.2.2.2.2.2.2.1, hsum.2.2.2.2.2.2.2⟩
  have hprob : IsProbabilityMeasure (natExtMeasure op hop) :=
    natExtMeasure_isProbabilityMeasure op hop hA
  refine ⟨natExtMeasure op hop, hprob, natExtAction op hop hA,
    natExtProj0_measurePreserving op hop hA, ?_, ?_, natExtPartition0_generates op hop hA,
    bipermutiveCA_zero_Z2_entropy op hop hcard⟩
  · intro x
    apply Subtype.ext; funext t; funext j
    rw [natExtAction_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]
    rfl
  · intro x n
    funext j
    rw [natExtAction_apply]
    simp [leftShift]

/-- **Theorem 4(b) (`thm:zeroent`(b), principal algebraic `ℤ^{d+1}`-actions).**
Hypotheses: countable Noetherian UFD `K`, `d : ℕ`, irreducible `f : LaurentRing K (d + 1)` in
adapted-coordinate form `paperIsAdaptedLaurentForm f`, and cited input `HostKraLocalCriterion` `[HK]`.
Establishes that the compact Pontryagin dual `X_f = paperAlgDualSpace (R_{d+1} / (f))` carries
normalized Borel Haar probability measure `μX`, canonical `ℤ^{d+1}`-shift action `act` dual to
multiplication by `u^v`, a full `(-φ)`-covariant filtration `ℱ` (`ℱ.join = borel X_f`) with
trivial tail (every `L^2` tail-measurable function is a.e. constant), and unconditional
single-slot reduction (untwisted and unitary-cocycle twisted) on arbitrary commuting extensions
`(Y, μY, sys)` whenever `v l (Fin.last d) ∉ {0} ∪ {v m (Fin.last d) : m ≠ l}`. -/
theorem theorem_4_b_principal_algebraic
    {K : Type} [CommRing K] [IsDomain K] [IsNoetherianRing K]
    [UniqueFactorizationMonoid K] [Countable K] {d : ℕ}
    (f : LaurentRing K (d + 1)) (hf_irr : Irreducible f)
    (hf_adapt : paperIsAdaptedLaurentForm f)
    (hHK : HostKraLocalCriterion) :
    let X_f := paperAlgDualSpace (LaurentRing K (d + 1) ⧸ Ideal.span {f})
    letI : MeasurableSpace X_f := borel X_f
    CompactSpace X_f ∧
    ∃ (μX : Measure X_f) (_ : IsProbabilityMeasure μX) (_ : Measure.IsHaarMeasure μX)
      (act : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X_f μX)
      (ℱ : CovariantFiltration act (paperNegLastCoordHom d)),
      (∀ (v : Fin (d + 1) → ℤ) (x : X_f) (a : LaurentRing K (d + 1)),
        (act.act (Multiplicative.ofAdd v) x)
          (Multiplicative.ofAdd (Ideal.Quotient.mk (Ideal.span {f}) a)) =
        x (Multiplicative.ofAdd
          (Ideal.Quotient.mk (Ideal.span {f}) (AddMonoidAlgebra.single v 1 * a)))) ∧
      ℱ.join = borel X_f ∧
      (∀ g : X_f → ℂ, MemLp g 2 μX → StronglyMeasurable[ℱ.tail] g →
        g =ᵐ[μX] fun _ => ∫ x, g x ∂μX) ∧
      (∀ {Y : Type u} [MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
        {k : ℕ} (sys : CommutingMPS Y μY (k + 1))
        (π : Y → X_f), MeasurePreserving π μY μX →
        ∀ (v : Fin (k + 1) → Fin (d + 1) → ℤ),
        (∀ (m : Fin (k + 1)) (y : Y),
          π (sys.T m y) = act.act (Multiplicative.ofAdd (v m)) (π y)) →
        ∀ (l : Fin (k + 1)),
        v l (Fin.last d) ≠ 0 →
        (∀ m : Fin (k + 1), m ≠ l → v l (Fin.last d) ≠ v m (Fin.last d)) →
        ∀ (fl : X_f → ℂ), Measurable fl → (∃ C : ℝ, ∀ x, ‖fl x‖ ≤ C) →
        (∫ x, fl x ∂μX = 0) →
        ∀ (g : Fin (k + 1) → Y → ℂ), g l = fl ∘ π →
        (∀ m, m ≠ l → Measurable (g m)) →
        (∀ m, m ≠ l → ∃ C : ℝ, ∀ y, ‖g m y‖ ≤ C) →
        ((∀ᵐ y ∂μY,
          (∀ s : ℕ, 1 ≤ s →
            Tendsto (fun N : ℕ =>
              gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T g y)))
              atTop (nhds 0)) ∧
          (∀ w : ℤ → ℂ, IsNilsequence w →
            Tendsto (fun N : ℕ =>
              multAvg (fun n => w (n : ℤ)) (prodSeq sys.T g y) N)
              atTop (nhds 0))) ∧
         (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
          ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T g y) N)
            atTop (nhds 0))) ∧
        (∀ (d₀ : ℕ) (i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l →
          ∀ (A : Y → Matrix.unitaryGroup (Fin d₀) ℂ), Measurable A →
          ∀ (a₀ b₀ : Fin d₀),
          (∀ᵐ y ∂μY,
            (∀ s : ℕ, 1 ≤ s →
              Tendsto (fun N : ℕ =>
                gowersNorm (s + 1) N
                  (truncSeq N (twistedProdSeq sys.T i j A a₀ b₀ g y)))
                atTop (nhds 0)) ∧
            (∀ w : ℤ → ℂ, IsNilsequence w →
              Tendsto (fun N : ℕ =>
                multAvg (fun n => w (n : ℤ))
                  (twistedProdSeq sys.T i j A a₀ b₀ g y) N)
                atTop (nhds 0))) ∧
          (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
            ∀ᵐ y ∂μY, Tendsto
              (fun N : ℕ => multAvg w (twistedProdSeq sys.T i j A a₀ b₀ g y) N)
              atTop (nhds 0)))) := by
  rcases hf_adapt with ⟨q, r, coeffs, hr, hf_eq, hlead, hconst_ne, hconst_nu⟩
  have hform : laurentSuccEquiv K d f =
      LaurentPolynomial.T q *
        ∑ j : Fin (r + 1), LaurentPolynomial.C (coeffs j) * LaurentPolynomial.T (j.1 : ℤ) := by
    rw [hf_eq, map_mul, laurentSuccEquiv_paperLastBasisVec, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, laurentSuccEquiv_single_paperLift, laurentSuccEquiv_paperLastBasisVec]
  let D : AdaptedLaurentPoly K d :=
    { f := f
      irr := hf_irr
      q := q
      r := r
      hr := hr
      coeffs := coeffs
      hform := hform
      hlead := hlead
      hconst_ne := hconst_ne
      hconst_nu := hconst_nu }
  let _ : TopologicalSpace (Multiplicative D.Mring) := ⊥
  have _ : DiscreteTopology (Multiplicative D.Mring) := ⟨rfl⟩
  let _ : MeasurableSpace D.Xf := D.measXf
  have _ : BorelSpace D.Xf := ⟨rfl⟩
  have hHaar : @Measure.IsHaarMeasure D.Xf _ _ D.measXf D.haarXf :=
    Measure.isHaarMeasure_haarMeasure _
  have hProb : @IsProbabilityMeasure D.Xf D.measXf D.haarXf := ⟨dualHaarMeasure_univ D.Mring⟩
  refine ⟨inferInstance, D.haarXf, hProb, hHaar, D.algAction, D.algFiltration,
    ?_, D.algFiltration_join_eq_borel, fun g hg hsm => D.algFiltration_tail_trivial hg hsm, ?_⟩
  · intro v x a
    change evalChar (Ideal.Quotient.mk (Ideal.span {f}) a) (D.dualShiftHom v x) =
      evalChar (Ideal.Quotient.mk (Ideal.span {f}) (AddMonoidAlgebra.single v 1 * a)) x
    rw [D.dualShiftHom_apply]
    rfl
  · intro Y mY μY _ k sys π hπ_mp v hlift l hl0 hldist fl hfl_meas hfl_bdd hfl_zero
      g hg_slot hg_meas hg_bdd
    have hlift' : ∀ (m : Fin (k + 1)) (y : Y), π (sys.T m y) = D.dualShiftHom (v m) (π y) :=
      hlift
    refine ⟨theorem4b_principal_algebraic_untwisted D sys π hπ_mp v hlift' l hl0 hldist
        fl hfl_meas hfl_bdd hfl_zero g hg_slot hg_meas hg_bdd hHK,
      fun d₀ i j hij hil hjl A hA a₀ b₀ =>
        theorem4b_principal_algebraic_twisted D sys π hπ_mp v hlift' l i j hij hil hjl
          hl0 hldist A hA a₀ b₀ fl hfl_meas hfl_bdd hfl_zero g hg_slot hg_meas hg_bdd hHK⟩

/-- **Theorem 4(b) (`thm:zeroent`(b), Ledrappier's three-dot system).**
Hypotheses: cited published inputs `HostKraLocalCriterion` `[HK]` and
`LeibmanNilsequenceConvergence` `[Leibman]`. Establishes:
(1) `ledrappierPoly = 1 + u_1 + u_2 ∈ 𝔽_2[u_1^{±1}, u_2^{±1}]` is irreducible;
(2) the compact Pontryagin dual `X_Led = paperAlgDualSpace (R_2 / (1 + u_1 + u_2))` carries
normalized Borel Haar probability measure `μ_Led` and canonical commuting shifts
`T_1, T_2, T_12` dual to `u_1, u_2, u_1 u_2`;
(3) on any commuting extension `(Y, μY, sys)` factoring onto `(X_Led, T_1, T_2, T_1 T_2)`,
subtracting `∫ f_3` from slot `2` produces a.e. vanishing of all `U^{s+1}` norms, all
nilsequence-weighted averages, and every bounded-weight average (untwisted and twisted);
(4) on `X_Led`, for all bounded measurable `f_1, f_2, f_3`, almost every `x` simultaneously
satisfies `N⁻¹ ∑_{n=1}^N w(n) f_1(T_1^n x) f_2(T_2^n x) f_3((T_1 T_2)^n x) → L_w ∫ f_1 ∫ f_2 ∫ f_3`
for every nilsequence `w`. -/
theorem theorem_4_b_ledrappier_square
    (hHK : HostKraLocalCriterion)
    (hLeib : LeibmanNilsequenceConvergence) :
    let X_Led := paperAlgDualSpace (LaurentRing (ZMod 2) 2 ⧸ Ideal.span {ledrappierPoly})
    letI : MeasurableSpace X_Led := borel X_Led
    Irreducible ledrappierPoly ∧
    CompactSpace X_Led ∧
    ∃ (μ_Led : Measure X_Led) (_ : IsProbabilityMeasure μ_Led) (_ : Measure.IsHaarMeasure μ_Led)
      (T₁ T₂ T₁₂ : X_Led ≃ᵐ X_Led),
      (∀ (x : X_Led) (a : LaurentRing (ZMod 2) 2),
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
        (sys : CommutingMPS Y μY 3) (π : Y → X_Led),
        MeasurePreserving π μY μ_Led →
        (∀ y, π (sys.T 0 y) = T₁ (π y)) →
        (∀ y, π (sys.T 1 y) = T₂ (π y)) →
        (∀ y, π (sys.T 2 y) = T₁₂ (π y)) →
        ∀ (f₀ f₁ : Y → ℂ), Measurable f₀ → Measurable f₁ →
        (∃ C : ℝ, ∀ y, ‖f₀ y‖ ≤ C) → (∃ C : ℝ, ∀ y, ‖f₁ y‖ ≤ C) →
        ∀ (f₃ : X_Led → ℂ), Measurable f₃ → (∃ C : ℝ, ∀ x, ‖f₃ x‖ ≤ C) →
        let f : Fin 3 → Y → ℂ := ![f₀, f₁, fun y => f₃ (π y) - ∫ x, f₃ x ∂μ_Led]
        ((∀ᵐ y ∂μY,
          (∀ s : ℕ, 1 ≤ s →
            Tendsto (fun N : ℕ =>
              gowersNorm (s + 1) N (truncSeq N (prodSeq sys.T f y)))
              atTop (nhds 0)) ∧
          (∀ w : ℤ → ℂ, IsNilsequence w →
            Tendsto (fun N : ℕ =>
              multAvg (fun n => w (n : ℤ)) (prodSeq sys.T f y) N)
              atTop (nhds 0))) ∧
         (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
          ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f y) N)
            atTop (nhds 0))) ∧
        (∀ (d₀ : ℕ) (i j : Fin 3), i ≠ j → i ≠ 2 → j ≠ 2 →
          ∀ (A : Y → Matrix.unitaryGroup (Fin d₀) ℂ), Measurable A →
          ∀ (a₀ b₀ : Fin d₀),
          (∀ᵐ y ∂μY,
            (∀ s : ℕ, 1 ≤ s →
              Tendsto (fun N : ℕ =>
                gowersNorm (s + 1) N
                  (truncSeq N (twistedProdSeq sys.T i j A a₀ b₀ f y)))
                atTop (nhds 0)) ∧
            (∀ w : ℤ → ℂ, IsNilsequence w →
              Tendsto (fun N : ℕ =>
                multAvg (fun n => w (n : ℤ))
                  (twistedProdSeq sys.T i j A a₀ b₀ f y) N)
                atTop (nhds 0))) ∧
          (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
            ∀ᵐ y ∂μY, Tendsto
              (fun N : ℕ => multAvg w (twistedProdSeq sys.T i j A a₀ b₀ f y) N)
              atTop (nhds 0)))) ∧
      (∀ (f₁ f₂ f₃ : X_Led → ℂ),
        Measurable f₁ → Measurable f₂ → Measurable f₃ →
        (∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) →
        (∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C) →
        (∃ C : ℝ, ∀ x, ‖f₃ x‖ ≤ C) →
        ∀ᵐ x ∂μ_Led, ∀ w : ℤ → ℂ, IsNilsequence w →
          ∃ Lw : ℂ,
            Tendsto (fun N : ℕ =>
              ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n)
              atTop (nhds Lw) ∧
            Tendsto (fun N : ℕ =>
              multAvg (fun n => w (n : ℤ))
                (prodSeq ![T₁, T₂, T₁₂] ![f₁, f₂, f₃] x) N)
              atTop (nhds (Lw * (∫ y, f₁ y ∂μ_Led) * (∫ y, f₂ y ∂μ_Led) * (∫ y, f₃ y ∂μ_Led)))) := by
  let _ : TopologicalSpace (Multiplicative ledrappierAdapted_phi2.Mring) := ⊥
  have _ : DiscreteTopology (Multiplicative ledrappierAdapted_phi2.Mring) := ⟨rfl⟩
  let _ : MeasurableSpace LedrappierSpace := ledMeas
  have _ : BorelSpace LedrappierSpace := ⟨rfl⟩
  have hComp : CompactSpace LedrappierSpace := inferInstance
  have hHaar : @Measure.IsHaarMeasure LedrappierSpace _ _ ledMeas ledHaar :=
    Measure.isHaarMeasure_haarMeasure _
  have hProb : @IsProbabilityMeasure LedrappierSpace ledMeas ledHaar := ⟨dualHaarMeasure_univ _⟩
  refine ⟨ledrappierPoly_irreducible, hComp, ledHaar, hProb, hHaar,
    ledT1, ledT2, ledT12, ?_, ?_, ?_⟩
  · intro x a
    refine ⟨?_, ?_, ?_⟩
    · exact ledrappierAdapted_phi2.dualShiftHom_apply ![1, 0] x _
    · exact ledrappierAdapted_phi2.dualShiftHom_apply ![0, 1] x _
    · exact ledrappierAdapted_phi2.dualShiftHom_apply ![1, 1] x _
  · intro Y mY μY _ sys π hπ_mp h0 h1 h2 f₀ f₁ hf₀ hf₁ hb₀ hb₁ f₃ hf₃ hb₃
    exact theorem4b_ledrappier_extension_reduction sys π hπ_mp ⟨h0, h1, h2⟩
      f₀ f₁ hf₀ hf₁ hb₀ hb₁ f₃ hf₃ hb₃ hHK
  · intro f₁ f₂ f₃ hf₁ hf₂ hf₃ hb₁ hb₂ hb₃
    exact theorem4b_ledrappier_square_convergence f₁ f₂ f₃ hf₁ hf₂ hf₃ hb₁ hb₂ hb₃ hHK hLeib

/-! ### 5. Theorem 5 (Logarithmic-Decay Gaussian Actions) -/

/-- **Theorem 5(a) (`thm:gaussian`(a), untwisted) — Gaussian product factor reduction.**
Hypotheses: `r ≥ 1`, stationary real Gaussian `ℤ^r`-action `gauss` with spectral measure `σ_dec`
satisfying `HasLogSpectralDecay σ_dec C₀ α`, arbitrary `ℤ^r`-action `actZ`, commuting extension
`(Y, μY, sys)` factoring onto `Z × X_dec` along `v : Fin (k + 1) → ℤ^r` with `v l ≠ 0` and
`v l ≠ v m` (`m ≠ l`), bounded measurable observables with `f l = f_l ∘ π` and
`E[f_l | Z] = 0` a.e., and cited input `HostKraLocalCriterion` `[HK]`. -/
theorem theorem_5_a_untwisted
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
      ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f y) N) atTop (nhds 0)) :=
  theorem5a_gaussian_reduction_untwisted hr gauss hdecay actZ hπ sys v l hlift hvl0 hvldist
    f_l hf_l_meas hf_l_bdd hf_l_ce f hf_meas hf_bdd hf_l_eq hHK

/-- **Theorem 5(a) (`thm:gaussian`(a), twisted) — Unitary-cocycle Gaussian product factor reduction.**
Hypotheses: same as `theorem_5_a_untwisted`, plus indices `i ≠ j`, `i ≠ l`, `j ≠ l`, measurable
unitary cocycle `A : Y → U(d)`, matrix entry `(ia, ib)`, and cited input
`HostKraLocalCriterion` `[HK]`. -/
theorem theorem_5_a_twisted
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
        (twistedProdSeq sys.T i j A ia ib f y) N) atTop (nhds 0)) :=
  theorem5a_gaussian_reduction_twisted hr gauss hdecay actZ hπ sys v l i j hij hil hjl
    hlift hvl0 hvldist A hA ia ib f_l hf_l_meas hf_l_bdd hf_l_ce f hf_meas hf_bdd hf_l_eq hHK

/-- **Theorem 5(b) (`thm:gaussian`(b), mixed Gaussian convergence) — Mixed atomic + decaying Gaussian actions.**
Hypotheses: `r ≥ 1`, stationary Gaussian `ℤ^r`-action `gauss_at` with purely atomic finite
spectral measure `σ_at` (`∃ A, A.Countable ∧ σ_at Aᶜ = 0`), independent stationary Gaussian
`ℤ^r`-action `gauss_dec` with logarithmic spectral decay `HasLogSpectralDecay σ_dec C₀ α`,
pairwise distinct nonzero vectors `v : Fin (k + 1) → ℤ^r`, bounded measurable observables `f`,
and cited inputs `HostKraLocalCriterion` `[HK]` and `LeibmanNilsequenceConvergence` `[Leibman]`. -/
theorem theorem_5_b_mixed_gaussian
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
  theorem5b_mixed_atomic_gaussian_convergence hr hσ_at gauss_at gauss_dec hdecay v hv0 hv_inj
    f hf_meas hf_bdd hHK hLeib

/-- **Theorem 5(b) (`thm:gaussian`(b), Riesz separation witness) — Singular zero-entropy Gaussian actions with logarithmic decay.**
Hypotheses: `0 < α < 1 / 2` and `d : ℕ`. Constructs an explicit symmetric probability measure
`σ_dec` on `𝕋^{d+1}` (and `σ₁` on `𝕋¹`) and stationary Gaussian `ℤ^{d+1}`- and `ℤ`-actions
`G` and `G₁` such that:
(1) `σ_dec ⟂ₘ volume`, `σ_dec.map Neg.neg = σ_dec`, and `HasLogSpectralDecay σ_dec C₀ α`,
(2) `G` has zero `ℤ^{d+1}`-entropy (`dynEntropyZr G.action P = 0`) for every finite measurable
partition `P`,
(3) for `r = 1`, `σ₁ ⟂ₘ volume`, `σ₁.map Neg.neg = σ₁`, `HasLogSpectralDecay σ₁ C₀ α`, and every
finite measurable partition `P` has zero directional entropy `paperDirEntropy1D G₁.action v P = 0`
for all `v ≠ 0` and full half-space tail `halfSpaceTail G₁.action φ P` modulo null sets for every
nonzero `φ : ℤ → ℤ`. Unconditional (standard axioms only). -/
theorem theorem_5_b_riesz_separation {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (d : ℕ) :
    ∃ (σ_dec : Measure (Torus (d + 1))) (_ : IsProbabilityMeasure σ_dec)
      (μ_dec : Measure ((Fin (d + 1) → ℤ) → ℝ)) (_ : IsProbabilityMeasure μ_dec)
      (G : StationaryGaussianAction (d + 1) ((Fin (d + 1) → ℤ) → ℝ) μ_dec σ_dec)
      (σ₁ : Measure (Torus 1)) (_ : IsProbabilityMeasure σ₁)
      (μ₁ : Measure ((Fin 1 → ℤ) → ℝ)) (_ : IsProbabilityMeasure μ₁)
      (G₁ : StationaryGaussianAction 1 ((Fin 1 → ℤ) → ℝ) μ₁ σ₁),
      (σ_dec ⟂ₘ volume) ∧
      (σ_dec.map Neg.neg = σ_dec) ∧
      (∀ w : Fin (d + 1) → ℤ,
        fourierCoeffTorus σ_dec w = ∏ c : Fin (d + 1), fourierCoeffTorus σ₁ ![w c]) ∧
      (∃ C₀ : ℝ, HasLogSpectralDecay σ_dec C₀ α) ∧
      (∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
          (P : ((Fin (d + 1) → ℤ) → ℝ) → ι), Measurable P → dynEntropyZr G.action P = 0) ∧
      (σ₁ ⟂ₘ volume) ∧
      (σ₁.map Neg.neg = σ₁) ∧
      (∃ C₁ : ℝ, HasLogSpectralDecay σ₁ C₁ α) ∧
      (∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
          (P : ((Fin 1 → ℤ) → ℝ) → ι), Measurable P →
          (∀ v : Fin 1 → ℤ, v ≠ 0 → paperDirEntropy1D G₁.action v P = 0) ∧
          (∀ (φ : GroupHomZ (Multiplicative (Fin 1 → ℤ))), (∃ g, φ g ≠ 0) →
            ∀ A : Set ((Fin 1 → ℤ) → ℝ),
              MeasurableSet[⨆ g : Multiplicative (Fin 1 → ℤ),
                MeasurableSpace.comap (fun x => P (G₁.action.act g x)) inferInstance] A →
              ∃ B : Set ((Fin 1 → ℤ) → ℝ),
                MeasurableSet[halfSpaceTail G₁.action φ P] B ∧
                μ₁ (symmDiff A B) = 0)) := by
  have hw := theorem5b_riesz_separation_witness hα0 hα1 d
  refine ⟨rieszProductMeasure α hα0 (d + 1), inferInstance,
    stationaryGaussianMeasure (rieszProductMeasure_map_neg α hα0 (d + 1)), inferInstance,
    mkStationaryGaussianAction (rieszProductMeasure_map_neg α hα0 (d + 1)),
    rieszProductMeasure α hα0 1, inferInstance,
    stationaryGaussianMeasure (rieszProductMeasure_map_neg α hα0 1), inferInstance,
    mkStationaryGaussianAction (rieszProductMeasure_map_neg α hα0 1),
    hw.1, hw.2.1, ?_, ⟨max 1 ((2 * Real.log 3) ^ α), hw.2.2.1⟩, hw.2.2.2.1,
    rieszProductMeasure_mutuallySingular_volume hα0 hα1 le_rfl,
    rieszProductMeasure_map_neg α hα0 1,
    ⟨max 1 ((2 * Real.log 3) ^ α), rieszProductMeasure_hasLogSpectralDecay hα0 1⟩,
    hw.2.2.2.2⟩
  intro w
  rw [fourierCoeffTorus_rieszProductMeasure]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [fourierCoeffTorus_rieszProductMeasure]
  simp

/-! ### 6. Theorem 6 (Quantitative Multiple-Mixing Criterion and Sharpness) -/

/-- **Theorem 6(a) (`thm:mixing`(a), `s = 0`) — Fixed-weight a.e. vanishing (untwisted & twisted).**
Hypotheses: `r ≥ 1`, `ℤ^r`-action `actX` on `(X, μ)`, commuting extension `(Y, μY, sys)` factoring
along `v : Fin (k + 1) → ℤ^r` with `v l ≠ 0` and `v l ≠ v m` (`m ≠ l`), dense mean-zero family `𝒟`
satisfying `paperHasDenseMeanZeroSpan μ 𝒟` and `paperHasQuantMixing actX k 0 𝒟`, bounded
measurable observables with `f l = f_l ∘ π` and `∫ f_l = 0`, and any bounded weight sequence `w`.
Unconditional (standard axioms only). -/
theorem theorem_6_a_s0
    {r k : ℕ} (hr : 1 ≤ r)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1))
    (hv0 : v l ≠ 0) (hvd : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (π : Y → X) (hπ : MeasurePreserving π μY μ)
    (sys : CommutingMPS Y μY (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = actX.act (Multiplicative.ofAdd (v m)) (π y))
    (𝒟 : Set (X → ℂ)) (h𝒟 : paperHasDenseMeanZeroSpan μ 𝒟)
    (hmix : paperHasQuantMixing actX k 0 𝒟)
    (f : Fin (k + 1) → Y → ℂ) (f_l : X → ℂ)
    (hf_meas : ∀ m : Fin (k + 1), m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m : Fin (k + 1), m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hfl_meas : Measurable f_l) (hfl_bdd : ∃ C : ℝ, ∀ x, ‖f_l x‖ ≤ C)
    (hfl_zero : ∫ x, f_l x ∂μ = 0) (hfl_eq : ∀ y, f l y = f_l (π y))
    (w : ℕ → ℂ) (hw_bdd : ∃ C : ℝ, ∀ n, ‖w n‖ ≤ C) :
    (∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (prodSeq sys.T f y) N) atTop (nhds 0)) ∧
    (∀ (d : ℕ) (i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l →
      ∀ (A : Y → Matrix.unitaryGroup (Fin d) ℂ), Measurable A →
      ∀ (a b : Fin d),
        ∀ᵐ y ∂μY, Tendsto (fun N : ℕ => multAvg w (twistedProdSeq sys.T i j A a b f y) N)
          atTop (nhds 0)) :=
  ⟨theorem6a_mixing_s0_untwisted hr actX v l hv0 hvd π hπ sys hlift 𝒟 h𝒟 hmix f f_l
      hf_meas hf_bdd hfl_meas hfl_bdd hfl_zero hfl_eq w hw_bdd,
   fun _ i j hij hil hjl A hA a b =>
     theorem6a_mixing_s0_twisted hr actX v l i j hij hil hjl hv0 hvd π hπ sys hlift
       A hA a b 𝒟 h𝒟 hmix f f_l hf_meas hf_bdd hfl_meas hfl_bdd hfl_zero hfl_eq w hw_bdd⟩

/-- **Theorem 6(a) (`thm:mixing`(a), infinitely many `s ≥ 1`) — Simultaneous `U^q` and polynomial-phase vanishing (untwisted & twisted).**
Hypotheses: same as `theorem_6_a_s0`, replacing `s = 0` mixing by `paperHasQuantMixing actX k s 𝒟`
for arbitrarily large `s ≥ 1`. Yields a single full-measure set on which `‖·‖_{U^q([1, N])} → 0`
for all `q ≥ 1` and polynomial-phase weighted averages vanish for all `P : Polynomial ℝ`.
Unconditional (standard axioms only). -/
theorem theorem_6_a_inf
    {r k : ℕ} (hr : 1 ≤ r)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μY : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure μY]
    (actX : AbelianMPS (Multiplicative (Fin r → ℤ)) X μ)
    (v : Fin (k + 1) → Fin r → ℤ) (l : Fin (k + 1))
    (hv0 : v l ≠ 0) (hvd : ∀ m : Fin (k + 1), m ≠ l → v l ≠ v m)
    (π : Y → X) (hπ : MeasurePreserving π μY μ)
    (sys : CommutingMPS Y μY (k + 1))
    (hlift : ∀ m y, π (sys.T m y) = actX.act (Multiplicative.ofAdd (v m)) (π y))
    (𝒟 : Set (X → ℂ)) (h𝒟 : paperHasDenseMeanZeroSpan μ 𝒟)
    (hmix : ∀ S : ℕ, ∃ s : ℕ, S ≤ s ∧ 1 ≤ s ∧ paperHasQuantMixing actX k s 𝒟)
    (f : Fin (k + 1) → Y → ℂ) (f_l : X → ℂ)
    (hf_meas : ∀ m : Fin (k + 1), m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m : Fin (k + 1), m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hfl_meas : Measurable f_l) (hfl_bdd : ∃ C : ℝ, ∀ x, ‖f_l x‖ ≤ C)
    (hfl_zero : ∫ x, f_l x ∂μ = 0) (hfl_eq : ∀ y, f l y = f_l (π y)) :
    (∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (prodSeq sys.T f y))) atTop (nhds 0)) ∧
      (∀ P : Polynomial ℝ,
        Tendsto (fun N : ℕ => multAvg (fun n => ePhase (P.eval (n : ℝ))) (prodSeq sys.T f y) N)
          atTop (nhds 0))) ∧
    (∀ (d : ℕ) (i j : Fin (k + 1)), i ≠ j → i ≠ l → j ≠ l →
      ∀ (A : Y → Matrix.unitaryGroup (Fin d) ℂ), Measurable A →
      ∀ (a b : Fin d),
        ∀ᵐ y ∂μY,
          (∀ q : ℕ, 1 ≤ q →
            Tendsto (fun N : ℕ =>
              gowersNorm q N (truncSeq N (twistedProdSeq sys.T i j A a b f y))) atTop (nhds 0)) ∧
          (∀ P : Polynomial ℝ,
            Tendsto (fun N : ℕ =>
              multAvg (fun n => ePhase (P.eval (n : ℝ))) (twistedProdSeq sys.T i j A a b f y) N)
              atTop (nhds 0))) :=
  ⟨theorem6a_mixing_inf_untwisted hr actX v l hv0 hvd π hπ sys hlift 𝒟 h𝒟 hmix f f_l
      hf_meas hf_bdd hfl_meas hfl_bdd hfl_zero hfl_eq,
   fun _ i j hij hil hjl A hA a b =>
     theorem6a_mixing_inf_twisted hr actX v l i j hij hil hjl hv0 hvd π hπ sys hlift
       A hA a b 𝒟 h𝒟 hmix f f_l hf_meas hf_bdd hfl_meas hfl_bdd hfl_zero hfl_eq⟩

/-- **Theorem 6(b) (`thm:mixing`(b)) — Sharpness of `l`-transversality even with trivial `Π(T_3)`.**
On `X = (ℤ → Bool) × (ℤ → Bool)` with fair Bernoulli product measure
`μ = paperBernoulliMeasure Bool × paperBernoulliMeasure Bool`, constructs a commuting
`ℤ^2`-action `act`, three generators `gens = (T_1, T_2, T_3)` with `T_3`-action `actT3`,
homomorphism `φ`, full covariant filtration `ℱ`, and measurable `1`-bounded observables
`f_1, f_2, f_3` such that:
(1) `l`-transversality fails at slot `l = 2` solely at index `1` (`φ(T_3) ≠ 0`,
`φ(T_3) ≠ φ(T_1)`, `φ(T_3) = φ(T_2)`),
(2) `ℱ` is full (`ℱ.join = inferInstance`) with tail `ℱ.tail = B(X_1)` mod null sets,
(3) `E[f_3 | ℱ.tail] = 0` a.e.,
(4) `Π(T_3)` is trivial (`μ s ∈ {0, 1}` for all `s ∈ pinskerFactor actT3`) and
`E[f_3 | pinskerFactor actT3] = 0` a.e.,
(5) `f_1(T_1^n x) f_2(T_2^n x) f_3(T_3^n x) = 1` identically for all `n ∈ ℤ` and `x ∈ X`.
Unconditional (standard axioms only). -/
theorem theorem_6_b_sharpness :
    let X := (ℤ → Bool) × (ℤ → Bool)
    let μ : Measure X := (paperBernoulliMeasure Bool).prod (paperBernoulliMeasure Bool)
    ∃ (act : AbelianMPS (Multiplicative (Fin 2 → ℤ)) X μ)
      (actT3 : AbelianMPS (Multiplicative ℤ) X μ)
      (gens : Fin 3 → Multiplicative (Fin 2 → ℤ))
      (φ : GroupHomZ (Multiplicative (Fin 2 → ℤ)))
      (ℱ : CovariantFiltration act φ)
      (f₁ f₂ f₃ : X → ℂ),
      (∀ x, actT3.act (Multiplicative.ofAdd (1 : ℤ)) x = act.act (gens 2) x) ∧
      Measurable f₁ ∧ Measurable f₂ ∧ Measurable f₃ ∧
      (∀ x, ‖f₁ x‖ ≤ 1) ∧ (∀ x, ‖f₂ x‖ ≤ 1) ∧ (∀ x, ‖f₃ x‖ ≤ 1) ∧
      (¬ IsLTransverse gens 2 φ) ∧
      (φ (gens 2) ≠ 0 ∧ φ (gens 2) ≠ φ (gens 0) ∧ φ (gens 2) = φ (gens 1)) ∧
      ℱ.join = (inferInstance : MeasurableSpace X) ∧
      (∀ s, MeasurableSet[ℱ.tail] s →
        ∃ A : Set (ℤ → Bool), MeasurableSet A ∧ s =ᵐ[μ] Prod.fst ⁻¹' A) ∧
      (∀ A : Set (ℤ → Bool), MeasurableSet A → MeasurableSet[ℱ.tail] (Prod.fst ⁻¹' A)) ∧
      (μ[f₃ | ℱ.tail] =ᵐ[μ] 0) ∧
      (∀ s, MeasurableSet[pinskerFactor actT3] s → μ s = 0 ∨ μ s = 1) ∧
      (μ[f₃ | pinskerFactor actT3] =ᵐ[μ] 0) ∧
      (∀ n : ℤ, ∀ x : X,
        f₁ (zpowMap (act.act (gens 0)) n x) *
          f₂ (zpowMap (act.act (gens 1)) n x) *
          f₃ (zpowMap (act.act (gens 2)) n x) = 1) := by
  have hbool : boolUnif = paperUnifMeasure Bool := by
    unfold boolUnif paperUnifMeasure
    norm_num
  have hmeas : sharpnessMeasure = (paperBernoulliMeasure Bool).prod (paperBernoulliMeasure Bool) := by
    unfold sharpnessMeasure sharpnessBernoulliMeasure paperBernoulliMeasure
    rw [hbool]
  rw [← hmeas]
  have h6b := theorem6b_sharpness
  have hg0 : sharpnessAction.act (sharpnessGens 0) = sharpnessT1 := by
    apply MeasurableEquiv.ext; funext p; ext n <;>
      simp [sharpnessAction, sharpnessGens, sharpnessActEquiv, sharpnessT1,
        shiftMeasEquiv, shiftZPowEquiv] <;> rfl
  have hg1 : sharpnessAction.act (sharpnessGens 1) = sharpnessT2 := by
    apply MeasurableEquiv.ext; funext p; ext n <;>
      simp [sharpnessAction, sharpnessGens, sharpnessActEquiv, sharpnessT2,
        shiftMeasEquiv, shiftZPowEquiv] <;> rfl
  have hg2 : sharpnessAction.act (sharpnessGens 2) = sharpnessT3 := by
    apply MeasurableEquiv.ext; funext p; ext n <;>
      simp [sharpnessAction, sharpnessGens, sharpnessActEquiv, sharpnessT3,
        shiftMeasEquiv, shiftZPowEquiv]
  refine ⟨sharpnessAction, sharpnessT3Action, sharpnessGens, sharpnessPhi, sharpnessFiltration,
    sharpnessF1, sharpnessF2, sharpnessF3, ?_, measurable_sharpnessF1, measurable_sharpnessF2,
    measurable_sharpnessF3, ?_, ?_, ?_, h6b.1, sharpness_transverse_except_index_one,
    h6b.2.1, h6b.2.2.1,
    fun A hA => MeasurableSpace.measurableSet_iInf.mpr fun m =>
      (le_sup_left : MeasurableSpace.comap Prod.fst inferInstance ≤ sharpnessF m) _ ⟨A, hA, rfl⟩,
    h6b.2.2.2.1, fun _ hs => pinskerFactor_sharpnessT3_trivial hs,
    h6b.2.2.2.2.1, ?_⟩
  · intro x; rw [hg2]; rfl
  · intro x; simp [sharpnessF1, boolSign]; split_ifs <;> norm_num
  · intro x; simp [sharpnessF2, boolSign]; split_ifs <;> norm_num
  · intro x; simp [sharpnessF3, boolSign]; split_ifs <;> norm_num
  · intro n x
    rw [hg0, hg1, hg2]
    exact h6b.2.2.2.2.2 n x

/-! ### 7. Lemma 7 (Finite-Interval Gowers Norms, Stability, and Nilsequence Criterion) -/

/-- **Lemma 7(a)–(b) (`lem:gowers`(a)–(b)) — Finite-interval Gowers seminorm properties and `L^1`-stability.**
Hypotheses: scale `N ≥ 1`. Establishes for sequences supported on `[1, N]`:
(1) reality and nonnegativity of `gowersPow r N a` for `r ≥ 2`,
(2) Gowers–Cauchy–Schwarz inequality for `r ≥ 2`,
(3) triangle inequality for `r ≥ 1`,
(4) monotonicity `‖a‖_{U^r} ≤ 2^{1/4} ‖a‖_{U^{r+1}}` for `r ≥ 1`,
(5) uniform bound `‖a‖_{U^r} ≤ 2^{r / 2^r} M` for `r ≥ 1` and `‖a‖_∞ ≤ M`,
(6) asymmetric single-slot `L^1`-stability for `r ≥ 1`,
(7) symmetric `L^1`-stability for `r ≥ 1`.
Unconditional (standard axioms only). -/
theorem lemma_7_ab {N : ℕ} (hN : 1 ≤ N) :
    (∀ {r : ℕ}, 2 ≤ r → ∀ {a : ℤ → ℂ}, IsSupportedOnIcc N a →
      (gowersPow r N a).im = 0 ∧ 0 ≤ (gowersPow r N a).re) ∧
    (∀ {r : ℕ}, 2 ≤ r → ∀ (f : (Fin r → Bool) → ℤ → ℂ), (∀ ε, IsSupportedOnIcc N (f ε)) →
      ‖gowersInner N f‖ ≤ ∏ ε : Fin r → Bool, gowersNorm r N (f ε)) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ {a b : ℤ → ℂ}, IsSupportedOnIcc N a → IsSupportedOnIcc N b →
      gowersNorm r N (a + b) ≤ gowersNorm r N a + gowersNorm r N b) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ {a : ℤ → ℂ}, IsSupportedOnIcc N a →
      gowersNorm r N a ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (r + 1) N a) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ {a : ℤ → ℂ}, IsSupportedOnIcc N a →
      ∀ {M : ℝ}, 0 ≤ M → (∀ n, ‖a n‖ ≤ M) →
        gowersNorm r N a ≤ (2 : ℝ) ^ ((r : ℝ) / (2 ^ r : ℝ)) * M) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ {a b : ℤ → ℂ}, IsSupportedOnIcc N a → IsSupportedOnIcc N b →
      ∀ {M : ℝ}, 0 ≤ M → (∀ n, ‖a n‖ ≤ M) →
        (gowersNorm r N a) ^ (2 ^ r) ≤
          gowersNorm r N b * (gowersNorm r N a) ^ (2 ^ r - 1) +
            (2 : ℝ) ^ r * M ^ (2 ^ r - 1) *
              (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖)) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ {a b : ℤ → ℂ}, IsSupportedOnIcc N a → IsSupportedOnIcc N b →
      ∀ {M : ℝ}, 0 ≤ M → (∀ n, ‖a n‖ ≤ M) → (∀ n, ‖b n‖ ≤ M) →
        (gowersNorm r N (a - b)) ^ (2 ^ r) ≤
          (2 : ℝ) ^ r * (2 * M) ^ (2 ^ r - 1) *
            (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖)) :=
  ⟨fun {_} hr {_} ha => ⟨lemma7a_im_eq_zero hN hr ha, lemma7a_re_nonneg hN hr ha⟩,
   fun {_} hr f hf => lemma7a_gcs hN hr f hf,
   fun {_} hr {_ _} ha hb => lemma7a_triangle hN hr ha hb,
   fun {_} hr {_} ha => lemma7a_mono hN hr ha,
   fun {_} hr {_} ha {_} hM haM => lemma7b_bound hN hr ha hM haM,
   fun {_} hr {_ _} ha hb {_} hM haM => lemma7b_asym_l1 hN hr ha hb hM haM,
   fun {_} hr {_ _} ha hb {_} hM haM hbM => lemma7b_sym_l1 hN hr ha hb hM haM hbM⟩

/-- **Lemma 7(c) (`lem:gowers`(c)) — Van der Corput (`r = 1`) and Host–Kra nilsequence criterion (`r ≥ 2`).**
Hypotheses: `1`-bounded sequence `a : ℤ → ℂ`.
(1) Unconditionally (`r = 1`), vanishing of `lim_{H→∞} limsup_{N→∞} paperHkCorrAvg 1 H N a`
implies `N⁻¹ ∑_{n=1}^N a(n) → 0`.
(2) Given cited input `HostKraLocalCriterion` `[HK]`, for every `r ≥ 2`, vanishing of
`lim_{H→∞} limsup_{N→∞} paperHkCorrAvg r H N a` implies `N⁻¹ ∑_{n=1}^N w(n) a(n) → 0` for
every `(r - 1)`-step nilsequence `w`. -/
theorem lemma_7_c {a : ℤ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) :
    (Tendsto (fun H : ℕ => limsup (fun N : ℕ => paperHkCorrAvg 1 H N a) atTop) atTop (nhds 0) →
      Tendsto (fun N : ℕ => ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n)
        atTop (nhds 0)) ∧
    (HostKraLocalCriterion → ∀ {r : ℕ}, 2 ≤ r →
      Tendsto (fun H : ℕ => limsup (fun N : ℕ => paperHkCorrAvg r H N a) atTop) atTop (nhds 0) →
      ∀ {w : ℤ → ℂ}, IsStepNilsequence (r - 1) w →
        Tendsto (fun N : ℕ => ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * a n)
          atTop (nhds 0)) :=
  ⟨fun hcond => lemma7c_r1 ha hcond,
   fun hHK {_} hr hcond {_} hw => lemma7c_nilsequence hHK hr ha hcond hw⟩

/-! ### 8. Remark 8 (Lacunary Subsequence to Full-Sequence A.E. Vanishing) -/

/-- **Remark 8 (`rem:lacunary`) — Lacunary subsequence to full-sequence a.e. vanishing.**
Hypotheses: finite measure space `(X, μ)`, measurable `1`-bounded random sequence `a : X → ℤ → ℂ`.
(1) For `q ≥ 1`, summability of `∫ ‖a_x‖_{U^q([1, ⌊(1+η)^j⌋])}^{2^q} dμ` for every rational
`η ∈ (0, 1)` implies `‖a_x‖_{U^q([1, N])} → 0` along all `N` for `μ`-a.e. `x`.
(2) For any `1`-bounded weights `w`, summability of `∫ |multAvg w (a x) ⌊(1+η)^j⌋|^2 dμ` for
every rational `η ∈ (0, 1)` implies `multAvg w (a x) N → 0` along all `N` for `μ`-a.e. `x`.
Unconditional (standard axioms only). -/
theorem remark_8_lacunary {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ]
    {a : X → ℤ → ℂ} (ha_meas : ∀ n : ℤ, Measurable (fun x => a x n))
    (ha_bdd : ∀ x n, ‖a x n‖ ≤ 1) :
    (∀ {q : ℕ}, 1 ≤ q →
      (∀ η : ℚ, 0 < (η : ℝ) → (η : ℝ) < 1 →
        Summable (fun j : ℕ =>
          ∫ x, (gowersNorm q (Nat.floor ((1 + (η : ℝ)) ^ j))
            (truncSeq (Nat.floor ((1 + (η : ℝ)) ^ j)) (a x))) ^ (2 ^ q) ∂μ)) →
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => gowersNorm q N (truncSeq N (a x))) atTop (nhds 0)) ∧
    (∀ {w : ℕ → ℂ}, (∀ n, ‖w n‖ ≤ 1) →
      (∀ η : ℚ, 0 < (η : ℝ) → (η : ℝ) < 1 →
        Summable (fun j : ℕ =>
          ∫ x, ‖multAvg w (a x) (Nat.floor ((1 + (η : ℝ)) ^ j))‖ ^ 2 ∂μ)) →
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (a x) N) atTop (nhds 0)) :=
  ⟨fun {_} hq hsum => remark8_lacunary_gowers hq ha_meas ha_bdd hsum,
   fun {_} hw hsum => remark8_lacunary_avg hw ha_meas ha_bdd hsum⟩

/-! ### 9. Lemma 9 (Conze / Kamiński / Rudolph–Weiss Half-Space Tail in Pinsker) -/

/-- **Lemma 9 (`lem:crs`) — Half-space tails lie inside the full-group Pinsker factor.**
Hypotheses: probability-preserving `ℤ^{d+1}`-action `α`, surjective homomorphism
`φ : ℤ^{d+1} → ℤ`, and finite measurable partition `P : X → ι`. Establishes
`halfSpaceTail α φ P ≤ pinskerFactorZr α` and zero `ℤ^{d+1}`-entropy for every finite partition
`Q` measurable with respect to `halfSpaceTail α φ P`. Unconditional (standard axioms only). -/
theorem lemma_9_crs {d : ℕ}
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (α : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ)
    (φ : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ)))
    (hφ : Function.Surjective φ)
    {ι : Type v} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : X → ι} (hP : Measurable P) :
    halfSpaceTail α φ P ≤ pinskerFactorZr α ∧
    (∀ {κ : Type w} [Fintype κ] (Q : X → κ),
      MeasurableSpace.comap Q ⊤ ≤ halfSpaceTail α φ P → dynEntropyZr α Q = 0) :=
  ⟨lemma9_halfspace_tail_in_pinsker α φ hφ hP,
   fun _ hQ => lemma9_halfspace_tail_dynEntropyZr_eq_zero α φ hφ hP hQ⟩

/-! ### 10. Lemma 10 (Gaussian Edge-Cover Identity and Bound) -/

/-- **Lemma 10 (`lem:edgecover`, displays (24)–(25)) — Exact Gaussian edge-cover identity and bound.**
Hypotheses: centered jointly Gaussian family `(Y_v)_{v ∈ V}` on a probability space `(Ω, μ)`.
Establishes:
(1) exact identity (24): `E[∏_v (e^{i Y_v} - c_v)] = (∏_v c_v) ∑_{E ∈ edgeCovers V} ∏_{e ∈ E} (e^{-cov(e)} - 1)`,
(2) quantitative bound (25): for even `|V| ≥ 2` and `|Cov(Y_u, Y_w)| ≤ δ ≤ 1/2` (`u ≠ w`),
`|E[∏_v (e^{i Y_v} - c_v)]| ≤ 2^{C(|V|, 2)} (e - 1)^{|V|/2} δ^{|V|/2}`.
Unconditional (standard axioms only). -/
theorem lemma_10_edgecover {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype V] [DecidableEq V]
    {Y : V → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω v => Y v ω) μ)
    (h0 : ∀ v : V, ∫ ω, Y v ω ∂μ = 0) :
    let var : V → ℝ := fun v => ∫ ω, (Y v ω) ^ 2 ∂μ
    let cov : V → V → ℝ := fun u w => ∫ ω, Y u ω * Y w ω ∂μ
    let c : V → ℝ := fun v => Real.exp (-(1 / 2 : ℝ) * var v)
    (∫ ω, (∏ v : V, (Complex.exp (Complex.I * (Y v ω : ℂ)) - (c v : ℂ))) ∂μ =
      (∏ v : V, (c v : ℂ)) *
        ∑ E ∈ edgeCovers (Finset.univ : Finset V),
          ∏ e ∈ E, (Complex.exp (-(paperCovEdge cov e : ℂ)) - 1)) ∧
    (2 ≤ Fintype.card V → Even (Fintype.card V) →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 →
        (∀ u w : V, u ≠ w → |∫ ω, Y u ω * Y w ω ∂μ| ≤ δ) →
        ‖∫ ω, (∏ v : V, (Complex.exp (Complex.I * (Y v ω : ℂ)) - (c v : ℂ))) ∂μ‖ ≤
          (2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) *
            (Real.exp 1 - 1) ^ (Fintype.card V / 2) * δ ^ (Fintype.card V / 2)) := by
  refine ⟨?_, fun hcard heven {_} hδ0 hδ1 hcov =>
    lemma10_edgecover_bound hG h0 hcard heven hδ0 hδ1 hcov⟩
  have hid := lemma10_edgecover_identity hG h0
  simpa only [paperCovEdge_eq] using hid

/-! ### 11. Lemma 11 (Cube-Vertex Separation Count) -/

/-- **Lemma 11 (`lem:collision`) — Bad collision count for cube vertices.**
Hypotheses: `m ≥ 1`, `r ≥ 1`, nonzero direction vectors `w : Fin m → ℤ^r`, and scale `N ≥ 2`.
Establishes `|B_N| ≤ 6^{m + 1} N^{m - 1/2}`. Unconditional (standard axioms only). -/
theorem lemma_11_collision {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (w : Fin m → Fin r → ℤ) (hw : ∀ j : Fin m, w j ≠ 0)
    (N : ℕ) (hN : 2 ≤ N) :
    ((badCollisionSet w N).card : ℝ) ≤ (6 : ℝ) ^ (m + 1) * (N : ℝ) ^ ((m : ℝ) - 1 / 2) :=
  lemma11_collision_count hm hr w hw N hN

end BoxGowers.Paper
