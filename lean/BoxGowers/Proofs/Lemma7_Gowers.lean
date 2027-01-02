/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# BoxGowers.Proofs.Lemma7_Gowers — Finite-interval Gowers norms, stability, and Host–Kra criterion

Complete Lean 4 formalization of Lemma 7 (`lem:gowers`) of the paper:
- Part (a): Positivity (`lemma7a_im_eq_zero`, `lemma7a_re_nonneg`), recursion (16),
  Gowers–Cauchy–Schwarz (`lemma7a_gcs`), triangle inequality (`lemma7a_triangle`),
  and monotonicity (`lemma7a_mono`, `gowersNorm_le_of_le`).
- Part (b): Sup-norm bound (`lemma7b_bound`), asymmetric single-slot `L^1`-stability
  (`lemma7b_asym_l1`), symmetric `L^1`-stability (`lemma7b_sym_l1`), and scale-down
  monotonicity (`gowersNorm_scale_down`).
- Part (c): Van der Corput `r = 1` criterion (`lemma7c_r1`) and Host–Kra `(r-1)`-step
  nilsequence orthogonality criterion (`lemma7c_nilsequence`).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate
open Finset Filter Topology

namespace BoxGowers

/-! ### Helper lemmas for `parityConj`, `cubeWeight`, `cubeDot`, and support on `[1, N]` -/

lemma parityConj_add (m : ℕ) (x y : ℂ) :
    parityConj m (x + y) = parityConj m x + parityConj m y := by
  unfold parityConj
  split_ifs <;> simp

lemma parityConj_mul (m : ℕ) (x y : ℂ) :
    parityConj m (x * y) = parityConj m x * parityConj m y := by
  unfold parityConj
  split_ifs <;> simp

lemma parityConj_zero (m : ℕ) : parityConj m 0 = 0 := by
  unfold parityConj
  split_ifs <;> simp

lemma parityConj_norm (m : ℕ) (z : ℂ) : ‖parityConj m z‖ = ‖z‖ := by
  unfold parityConj
  split_ifs <;> simp

lemma parityConj_succ (m : ℕ) (z : ℂ) :
    parityConj (m + 1) z = starRingEnd ℂ (parityConj m z) := by
  unfold parityConj
  by_cases hm : Even m
  · have hodd : ¬Even (m + 1) := by
      rcases hm with ⟨k, rfl⟩
      intro ⟨l, hl⟩
      omega
    simp [hm, hodd]
  · have heven : Even (m + 1) := by
      rw [Nat.not_even_iff_odd] at hm
      exact hm.add_one
    simp [hm, heven]

lemma parityConj_conj (m : ℕ) (z : ℂ) :
    starRingEnd ℂ (parityConj m z) = parityConj m (starRingEnd ℂ z) := by
  unfold parityConj
  split_ifs <;> simp

lemma parityConj_zero_idx (z : ℂ) : parityConj 0 z = z := by
  simp [parityConj]

lemma cubeWeight_false {r : ℕ} : cubeWeight (fun _ : Fin r => false) = 0 := by
  simp [cubeWeight]

lemma cubeDot_false {r : ℕ} (h : Fin r → ℤ) : cubeDot (fun _ : Fin r => false) h = 0 := by
  simp [cubeDot]

lemma cubeWeight_update_true {r : ℕ} (ε : Fin r → Bool) (k : Fin r) (hk : ε k = false) :
    cubeWeight (Function.update ε k true) = cubeWeight ε + 1 := by
  unfold cubeWeight
  have hset :
      Finset.univ.filter (fun j : Fin r => Function.update ε k true j = true) =
        insert k (Finset.univ.filter (fun j : Fin r => ε j = true)) := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update, hjk]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hk]

lemma cubeDot_update_true {r : ℕ} (ε : Fin r → Bool) (k : Fin r) (hk : ε k = false)
    (h : Fin r → ℤ) :
    cubeDot (Function.update ε k true) h = cubeDot ε h + h k := by
  unfold cubeDot
  have h1 :
      ∑ j : Fin r, (if Function.update ε k true j then h j else 0) =
        (if Function.update ε k true k then h k else 0) +
          ∑ j ∈ Finset.univ.erase k, (if Function.update ε k true j then h j else 0) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
  have h2 :
      ∑ j : Fin r, (if ε j then h j else 0) =
        (if ε k then h k else 0) +
          ∑ j ∈ Finset.univ.erase k, (if ε j then h j else 0) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
  rw [h1, h2]
  have hsum :
      ∑ j ∈ Finset.univ.erase k, (if Function.update ε k true j then h j else 0) =
        ∑ j ∈ Finset.univ.erase k, (if ε j then h j else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    simp [Function.update, hjk]
  rw [hsum]
  simp [hk, add_comm]

lemma cubeDot_congr_off {r : ℕ} (ε : Fin r → Bool) (k : Fin r) (hk : ε k = false)
    {h₁ h₂ : Fin r → ℤ} (h_eq : ∀ j : Fin r, j ≠ k → h₁ j = h₂ j) :
    cubeDot ε h₁ = cubeDot ε h₂ := by
  unfold cubeDot
  apply Finset.sum_congr rfl
  intro j _
  by_cases hjk : j = k
  · subst hjk; simp [hk]
  · simp [h_eq j hjk]

lemma IsSupportedOnIcc.add {N : ℕ} {a b : ℤ → ℂ}
    (ha : IsSupportedOnIcc N a) (hb : IsSupportedOnIcc N b) :
    IsSupportedOnIcc N (a + b) := by
  intro n hn
  simp [ha n hn, hb n hn]

lemma IsSupportedOnIcc.sub {N : ℕ} {a b : ℤ → ℂ}
    (ha : IsSupportedOnIcc N a) (hb : IsSupportedOnIcc N b) :
    IsSupportedOnIcc N (a - b) := by
  intro n hn
  simp [ha n hn, hb n hn]

lemma IsSupportedOnIcc.zero {N : ℕ} : IsSupportedOnIcc N (0 : ℤ → ℂ) := by
  intro n _; rfl

lemma IsSupportedOnIcc.seqMulDiff {N : ℕ} {a : ℤ → ℂ} (h : ℤ) (ha : IsSupportedOnIcc N a) :
    IsSupportedOnIcc N (seqMulDiff h a) := by
  intro n hn
  simp [BoxGowers.seqMulDiff, ha n hn]

lemma IsSupportedOnIcc.truncSeq (N : ℕ) (a : ℤ → ℂ) : IsSupportedOnIcc N (truncSeq N a) := by
  intro n hn
  simp [BoxGowers.truncSeq, hn]

lemma IsSupportedOnIcc.mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {a : ℤ → ℂ}
    (ha : IsSupportedOnIcc N₁ a) : IsSupportedOnIcc N₂ a := by
  intro n hn
  apply ha n
  intro h1
  exact hn ⟨h1.1, le_trans h1.2 (Int.ofNat_le.mpr hN)⟩

lemma card_Icc_int_nat (N : ℕ) : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
  rw [Int.card_Icc]
  omega

lemma card_Ioo_neg_nat_le (N : ℕ) : (Finset.Ioo (-(N : ℤ)) (N : ℤ)).card ≤ 2 * N := by
  rw [Int.card_Ioo]
  omega

lemma card_Ioo_neg_nat (N : ℕ) (hN : 1 ≤ N) :
    (Finset.Ioo (-(N : ℤ)) (N : ℤ)).card = 2 * N - 1 := by
  rw [Int.card_Ioo]
  omega

/-! ### Face-splitting identity for `gowersInner` -/

/-- Duplicate the `b`-face in coordinate `k` across both values of `ε k`. -/
def dupFace {r : ℕ} (k : Fin r) (b : Bool) (f : (Fin r → Bool) → ℤ → ℂ) :
    (Fin r → Bool) → ℤ → ℂ :=
  fun ε => f (Function.update ε k b)

lemma IsSupportedOnIcc.dupFace {r N : ℕ} (k : Fin r) (b : Bool)
    {f : (Fin r → Bool) → ℤ → ℂ} (hf : ∀ ε, IsSupportedOnIcc N (f ε)) :
    ∀ ε, IsSupportedOnIcc N (BoxGowers.dupFace k b f ε) :=
  fun ε => hf (Function.update ε k b)

/-- Split the `2^r`-fold cube product into the `ε k = false` face and the conjugate of the
`ε k = true` face. -/
lemma prod_cube_split {r : ℕ} (k : Fin r) (f : (Fin r → Bool) → ℤ → ℂ) (n : ℤ) (h : Fin r → ℤ) :
    (∏ ε : Fin r → Bool, parityConj (cubeWeight ε) (f ε (n + cubeDot ε h))) =
      (∏ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool => ε k = false),
        parityConj (cubeWeight ε) (f ε (n + cubeDot ε h))) *
      starRingEnd ℂ
        (∏ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool => ε k = false),
          parityConj (cubeWeight ε)
            (f (Function.update ε k true) ((n + h k) + cubeDot ε h))) := by
  classical
  let E₀ : Finset (Fin r → Bool) := Finset.univ.filter (fun ε : Fin r → Bool => ε k = false)
  let E₁ : Finset (Fin r → Bool) := Finset.univ.filter (fun ε : Fin r → Bool => ε k = true)
  have hdisj : Disjoint E₀ E₁ := by
    rw [Finset.disjoint_left]
    intro ε h0 h1
    simp only [E₀, E₁, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1
    exact Bool.false_ne_true h1
  have hunion : E₀ ∪ E₁ = Finset.univ := by
    ext ε
    simp only [E₀, E₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases ε k <;> simp
  conv_lhs => rw [← hunion, Finset.prod_union hdisj]
  congr 1
  rw [map_prod]
  refine Finset.prod_bij (fun ε _ => Function.update ε k false) ?_ ?_ ?_ ?_
  · intro ε _
    simp
  · intro ε₁ h₁ ε₂ h₂ heq
    simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    ext j
    by_cases hjk : j = k
    · subst hjk; rw [h₁, h₂]
    · have := congr_fun heq j
      simpa [Function.update, hjk] using this
  · intro ε hε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
    refine ⟨Function.update ε k true, ?_, ?_⟩
    · simp [E₁]
    · ext j
      by_cases hjk : j = k
      · subst hjk; simp [hε]
      · simp [Function.update, hjk]
  · intro ε hε
    simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at hε
    set ε' := Function.update ε k false
    have hε'k : ε' k = false := by simp [ε']
    have hupd : Function.update ε' k true = ε := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [hε]
      · simp [ε', Function.update, hjk]
    rw [hupd]
    conv_lhs => rw [← hupd]
    rw [cubeWeight_update_true ε' k hε'k, parityConj_succ, cubeDot_update_true ε' k hε'k]
    rw [hupd]
    ring_nf

/-- Key inner-product factorization of `gowersInner` along any coordinate `k : Fin r`:
`gowersInner N f` equals `(1 / N^(r+1)) * ∑ h', S₀(h') * conj(S₁(h'))` where `h'` ranges over
the remaining `r - 1` coordinates. -/
lemma gowersInner_split_coord {r N : ℕ} (hN : 1 ≤ N) (k : Fin r)
    (f : (Fin r → Bool) → ℤ → ℂ) (hf : ∀ ε, IsSupportedOnIcc N (f ε)) :
    let E₀ : Finset (Fin r → Bool) := Finset.univ.filter (fun ε : Fin r → Bool => ε k = false)
    let Hk := { j : Fin r // j ≠ k } → Finset.Ioo (-(N : ℤ)) (N : ℤ)
    let liftH : Hk → Fin r → ℤ := fun h' j => if hj : j = k then 0 else (h' ⟨j, hj⟩).1
    let S₀ : Hk → ℂ := fun h' =>
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ ε ∈ E₀, parityConj (cubeWeight ε) (f ε (n + cubeDot ε (liftH h')))
    let S₁ : Hk → ℂ := fun h' =>
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ ε ∈ E₀, parityConj (cubeWeight ε)
          (f (Function.update ε k true) (n + cubeDot ε (liftH h')))
    gowersInner N f =
      ((1 : ℂ) / (N : ℂ) ^ (r + 1)) * ∑ h' : Hk, S₀ h' * starRingEnd ℂ (S₁ h') := by
  classical
  intro E₀ Hk liftH S₀ S₁
  have hN0 : N ≠ 0 := by omega
  unfold gowersInner
  rw [ite_eq_right (fun h => (hN0 h).elim)]
  congr 1
  -- Split the function space `Fin r → Ioo (-N) N` into `Hk × Ioo (-N) N`
  let e : (Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ)) ≃
      (Hk × Finset.Ioo (-(N : ℤ)) (N : ℤ)) :=
    { toFun := fun h => (fun j => h j.1, h k)
      invFun := fun p j => if hj : j = k then p.2 else p.1 ⟨j, hj⟩
      left_inv := fun h => by
        ext j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · funext j; simp [j.2]
        · simp }
  -- Swap sum over `n` and `h`, then reindex `h` via `e`
  rw [Finset.sum_comm]
  rw [Fintype.sum_equiv e _
    (fun p => ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∏ ε : Fin r → Bool,
        parityConj (cubeWeight ε) (f ε (n + cubeDot ε (fun j => (e.symm p j).1))))]
  swap
  · intro h
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.prod_congr rfl fun ε _ => ?_
    have he : e.symm (e h) = h := e.left_inv h
    simp [he]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h' _ => ?_
  -- Now for fixed `h'`, evaluate `∑ hk, ∑ n, ∏ ε, ...`
  rw [Finset.sum_comm]
  -- Define `A n` and `B m`
  let A : ℤ → ℂ := fun n =>
    ∏ ε ∈ E₀, parityConj (cubeWeight ε) (f ε (n + cubeDot ε (liftH h')))
  let B : ℤ → ℂ := fun m =>
    ∏ ε ∈ E₀, parityConj (cubeWeight ε)
      (f (Function.update ε k true) (m + cubeDot ε (liftH h')))
  have hB_supp : ∀ m : ℤ, m ∉ Finset.Icc (1 : ℤ) (N : ℤ) → B m = 0 := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have h0_mem : (fun _ : Fin r => false) ∈ E₀ := by simp [E₀]
    refine Finset.prod_eq_zero h0_mem ?_
    rw [cubeDot_false, add_zero]
    rw [hf (Function.update (fun _ : Fin r => false) k true) m hm, parityConj_zero]
  have hterm :
      ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ hk : Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∏ ε : Fin r → Bool,
            parityConj (cubeWeight ε)
              (f ε (n + cubeDot ε (fun j => (e.symm (h', hk) j).1))) =
        A n * starRingEnd ℂ (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), B m) := by
    intro n hn
    have hstep1 :
        ∑ hk : Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∏ ε : Fin r → Bool,
            parityConj (cubeWeight ε)
              (f ε (n + cubeDot ε (fun j => (e.symm (h', hk) j).1))) =
        ∑ hk ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), A n * starRingEnd ℂ (B (n + hk)) := by
      rw [← Finset.sum_coe_sort (Finset.Ioo (-(N : ℤ)) (N : ℤ))]
      refine Finset.sum_congr rfl fun hk _ => ?_
      rw [prod_cube_split k]
      have hk_val : (e.symm (h', hk) k).1 = hk.1 := by simp [e]
      have hoff : ∀ j : Fin r, j ≠ k → (e.symm (h', hk) j).1 = liftH h' j := by
        intro j hjk; simp [e, liftH, hjk]
      congr 1
      · refine Finset.prod_congr rfl fun ε hε => ?_
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hε
        rw [cubeDot_congr_off ε k hε hoff]
      · congr 1
        refine Finset.prod_congr rfl fun ε hε => ?_
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hε
        rw [hk_val, cubeDot_congr_off ε k hε hoff]
    rw [hstep1, ← Finset.mul_sum, ← map_sum]
    congr 2
    -- Show `∑ hk ∈ Ioo (-N) N, B (n + hk) = ∑ m ∈ Icc 1 N, B m`
    have hshift :
        ∑ hk ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), B (n + hk) =
          ∑ m ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).image (fun hk => n + hk), B m := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      exact add_left_cancel hxy
    rw [hshift]
    have hsub : Finset.Icc (1 : ℤ) (N : ℤ) ⊆
        (Finset.Ioo (-(N : ℤ)) (N : ℤ)).image (fun hk => n + hk) := by
      intro m hm
      simp only [Finset.mem_Icc] at hn hm
      simp only [Finset.mem_image, Finset.mem_Ioo]
      exact ⟨m - n, ⟨by omega, by omega⟩, by omega⟩
    symm
    exact Finset.sum_subset hsub (fun m _ hm => hB_supp m hm)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]

/-- Duplicating face `b` along coordinate `k` produces a nonnegative real `gowersInner`. -/
lemma gowersInner_dupFace_im_re {r N : ℕ} (hN : 1 ≤ N) (k : Fin r) (b : Bool)
    (f : (Fin r → Bool) → ℤ → ℂ) (hf : ∀ ε, IsSupportedOnIcc N (f ε)) :
    (gowersInner N (dupFace k b f)).im = 0 ∧ 0 ≤ (gowersInner N (dupFace k b f)).re := by
  classical
  have hsplit := gowersInner_split_coord hN k (dupFace k b f) (IsSupportedOnIcc.dupFace k b hf)
  dsimp only at hsplit
  -- Notice S₁ = S₀ for `dupFace k b f`!
  have hS_eq :
      ∀ (h' : { j : Fin r // j ≠ k } → Finset.Ioo (-(N : ℤ)) (N : ℤ)),
        (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∏ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool => ε k = false),
            parityConj (cubeWeight ε)
              (dupFace k b f (Function.update ε k true)
                (n + cubeDot ε (fun j => if hj : j = k then 0 else (h' ⟨j, hj⟩).1)))) =
        (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∏ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool => ε k = false),
            parityConj (cubeWeight ε)
              (dupFace k b f ε
                (n + cubeDot ε (fun j => if hj : j = k then 0 else (h' ⟨j, hj⟩).1)))) := by
    intro h'
    refine Finset.sum_congr rfl fun n _ => Finset.prod_congr rfl fun ε _ => ?_
    simp [dupFace]
  rw [hsplit]
  have hsum_real :
      (∑ h' : { j : Fin r // j ≠ k } → Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∏ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool => ε k = false),
            parityConj (cubeWeight ε)
              (dupFace k b f ε
                (n + cubeDot ε (fun j => if hj : j = k then 0 else (h' ⟨j, hj⟩).1)))) *
        starRingEnd ℂ
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool => ε k = false),
              parityConj (cubeWeight ε)
                (dupFace k b f (Function.update ε k true)
                  (n + cubeDot ε (fun j => if hj : j = k then 0 else (h' ⟨j, hj⟩).1))))) =
      ((∑ h' : { j : Fin r // j ≠ k } → Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∏ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool => ε k = false),
            parityConj (cubeWeight ε)
              (dupFace k b f ε
                (n + cubeDot ε (fun j => if hj : j = k then 0 else (h' ⟨j, hj⟩).1)))‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [hS_eq h', Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsum_real]
  have hcoeff : ((1 : ℂ) / (N : ℂ) ^ (r + 1)) = (((1 : ℝ) / (N : ℝ) ^ (r + 1) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcoeff, ← Complex.ofReal_mul]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  positivity

/-- Single-step Cauchy–Schwarz for `gowersInner` along coordinate `k : Fin r`. -/
lemma gowersInner_cs_step {r N : ℕ} (hN : 1 ≤ N) (k : Fin r)
    (f : (Fin r → Bool) → ℤ → ℂ) (hf : ∀ ε, IsSupportedOnIcc N (f ε)) :
    ‖gowersInner N f‖ ^ 2 ≤
      ‖gowersInner N (dupFace k false f)‖ * ‖gowersInner N (dupFace k true f)‖ := by
  classical
  set E₀ : Finset (Fin r → Bool) := Finset.univ.filter (fun ε : Fin r → Bool => ε k = false)
  let Hk := { j : Fin r // j ≠ k } → Finset.Ioo (-(N : ℤ)) (N : ℤ)
  let liftH : Hk → Fin r → ℤ := fun h' j => if hj : j = k then 0 else (h' ⟨j, hj⟩).1
  let S₀ : Hk → ℂ := fun h' =>
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∏ ε ∈ E₀, parityConj (cubeWeight ε) (f ε (n + cubeDot ε (liftH h')))
  let S₁ : Hk → ℂ := fun h' =>
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∏ ε ∈ E₀, parityConj (cubeWeight ε)
        (f (Function.update ε k true) (n + cubeDot ε (liftH h')))
  have hf_eq := gowersInner_split_coord hN k f hf
  dsimp only at hf_eq
  have hf0_eq := gowersInner_split_coord hN k (dupFace k false f)
    (IsSupportedOnIcc.dupFace k false hf)
  dsimp only at hf0_eq
  have hf1_eq := gowersInner_split_coord hN k (dupFace k true f)
    (IsSupportedOnIcc.dupFace k true hf)
  dsimp only at hf1_eq
  -- Simplify `dupFace k false f` and `dupFace k true f` sums in terms of `S₀` and `S₁`
  have hS0_dup : ∀ h' : Hk,
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ ε ∈ E₀, parityConj (cubeWeight ε)
          (dupFace k false f ε (n + cubeDot ε (liftH h')))) = S₀ h' := by
    intro h'
    refine Finset.sum_congr rfl fun n _ => Finset.prod_congr rfl fun ε hε => ?_
    simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hε
    have hupd : Function.update ε k false = ε := by
      ext j; by_cases hj : j = k
      · subst hj; simp [hε]
      · simp [Function.update, hj]
    simp [dupFace, hupd]
  have hS0_dup' : ∀ h' : Hk,
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ ε ∈ E₀, parityConj (cubeWeight ε)
          (dupFace k false f (Function.update ε k true) (n + cubeDot ε (liftH h')))) = S₀ h' := by
    intro h'
    refine Finset.sum_congr rfl fun n _ => Finset.prod_congr rfl fun ε hε => ?_
    simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hε
    have hupd : Function.update (Function.update ε k true) k false = ε := by
      ext j; by_cases hj : j = k
      · subst hj; simp [hε]
      · simp [Function.update, hj]
    simp [dupFace, hupd]
  have hS1_dup : ∀ h' : Hk,
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ ε ∈ E₀, parityConj (cubeWeight ε)
          (dupFace k true f ε (n + cubeDot ε (liftH h')))) = S₁ h' := by
    intro h'; rfl
  have hS1_dup' : ∀ h' : Hk,
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ ε ∈ E₀, parityConj (cubeWeight ε)
          (dupFace k true f (Function.update ε k true) (n + cubeDot ε (liftH h')))) = S₁ h' := by
    intro h'
    refine Finset.sum_congr rfl fun n _ => Finset.prod_congr rfl fun ε _ => ?_
    simp [dupFace]
  have h0_norm :
      ‖gowersInner N (dupFace k false f)‖ =
        ((1 : ℝ) / (N : ℝ) ^ (r + 1)) * ∑ h' : Hk, ‖S₀ h'‖ ^ 2 := by
    rw [hf0_eq]
    have hsum :
        (∑ h' : Hk,
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ε ∈ E₀, parityConj (cubeWeight ε)
              (dupFace k false f ε (n + cubeDot ε (liftH h')))) *
          starRingEnd ℂ
            (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∏ ε ∈ E₀, parityConj (cubeWeight ε)
                (dupFace k false f (Function.update ε k true) (n + cubeDot ε (liftH h'))))) =
        ((∑ h' : Hk, ‖S₀ h'‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [hS0_dup h', hS0_dup' h', Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum]
    have hc : ((1 : ℂ) / (N : ℂ) ^ (r + 1)) = (((1 : ℝ) / (N : ℝ) ^ (r + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1_norm :
      ‖gowersInner N (dupFace k true f)‖ =
        ((1 : ℝ) / (N : ℝ) ^ (r + 1)) * ∑ h' : Hk, ‖S₁ h'‖ ^ 2 := by
    rw [hf1_eq]
    have hsum :
        (∑ h' : Hk,
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ε ∈ E₀, parityConj (cubeWeight ε)
              (dupFace k true f ε (n + cubeDot ε (liftH h')))) *
          starRingEnd ℂ
            (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∏ ε ∈ E₀, parityConj (cubeWeight ε)
                (dupFace k true f (Function.update ε k true) (n + cubeDot ε (liftH h'))))) =
        ((∑ h' : Hk, ‖S₁ h'‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [hS1_dup h', hS1_dup' h', Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum]
    have hc : ((1 : ℂ) / (N : ℂ) ^ (r + 1)) = (((1 : ℝ) / (N : ℝ) ^ (r + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h0_norm, h1_norm, hf_eq]
  have hnorm_le :
      ‖((1 : ℂ) / (N : ℂ) ^ (r + 1)) * ∑ h' : Hk, S₀ h' * starRingEnd ℂ (S₁ h')‖ ≤
        ((1 : ℝ) / (N : ℝ) ^ (r + 1)) * ∑ h' : Hk, ‖S₀ h'‖ * ‖S₁ h'‖ := by
    rw [norm_mul]
    have hc : ‖((1 : ℂ) / (N : ℂ) ^ (r + 1))‖ = (1 : ℝ) / (N : ℝ) ^ (r + 1) := by
      simp [norm_pow]
    rw [hc]
    gcongr
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun h' _ => ?_
    simp
  calc
    ‖((1 : ℂ) / (N : ℂ) ^ (r + 1)) * ∑ h' : Hk, S₀ h' * starRingEnd ℂ (S₁ h')‖ ^ 2
      ≤ (((1 : ℝ) / (N : ℝ) ^ (r + 1)) * ∑ h' : Hk, ‖S₀ h'‖ * ‖S₁ h'‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = ((1 : ℝ) / (N : ℝ) ^ (r + 1)) ^ 2 * (∑ h' : Hk, ‖S₀ h'‖ * ‖S₁ h'‖) ^ 2 := by ring
    _ ≤ ((1 : ℝ) / (N : ℝ) ^ (r + 1)) ^ 2 *
          ((∑ h' : Hk, ‖S₀ h'‖ ^ 2) * (∑ h' : Hk, ‖S₁ h'‖ ^ 2)) := by
        gcongr
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun h' => ‖S₀ h'‖) (fun h' => ‖S₁ h'‖)
    _ = (((1 : ℝ) / (N : ℝ) ^ (r + 1)) * ∑ h' : Hk, ‖S₀ h'‖ ^ 2) *
          (((1 : ℝ) / (N : ℝ) ^ (r + 1)) * ∑ h' : Hk, ‖S₁ h'‖ ^ 2) := by ring

/-! ### Part (a): Positivity, recursion (16), Gowers–Cauchy–Schwarz, triangle inequality, monotonicity -/

lemma lemma7a_im_eq_zero {r N : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r)
    {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) :
    (gowersPow r N a).im = 0 := by
  have hN0 : N ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  have hr1 : r ≠ 1 := by omega
  simp only [gowersPow, hN0, hr0, hr1, or_self, ↓reduceIte]
  let k : Fin r := ⟨0, by omega⟩
  have hdup : dupFace k false (fun _ : Fin r → Bool => a) = (fun _ : Fin r → Bool => a) := by
    ext ε n; rfl
  rw [← hdup]
  exact (gowersInner_dupFace_im_re hN k false (fun _ => a) (fun _ => ha)).1

lemma lemma7a_re_nonneg {r N : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r)
    {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) :
    0 ≤ (gowersPow r N a).re := by
  have hN0 : N ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  have hr1 : r ≠ 1 := by omega
  simp only [gowersPow, hN0, hr0, hr1, or_self, ↓reduceIte]
  let k : Fin r := ⟨0, by omega⟩
  have hdup : dupFace k false (fun _ : Fin r → Bool => a) = (fun _ : Fin r → Bool => a) := by
    ext ε n; rfl
  rw [← hdup]
  exact (gowersInner_dupFace_im_re hN k false (fun _ => a) (fun _ => ha)).2

lemma gowersNorm_nonneg {r N : ℕ} {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) :
    0 ≤ gowersNorm r N a := by
  unfold gowersNorm
  split_ifs with h0 h1
  · exact le_rfl
  · exact norm_nonneg _
  · push Not at h0
    have hN : 1 ≤ N := by omega
    have hr : 2 ≤ r := by omega
    exact Real.rpow_nonneg (lemma7a_re_nonneg hN hr ha) _

lemma gowersNorm_pow_eq_re {r N : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) :
    (gowersNorm r N a) ^ (2 ^ r) = (gowersPow r N a).re := by
  have hN0 : N ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  simp only [gowersNorm, gowersPow, hN0, hr0, or_self, ↓reduceIte]
  by_cases hr1 : r = 1
  · subst hr1
    simp only [pow_one, ↓reduceIte, Complex.ofReal_re]
  · simp only [hr1, ↓reduceIte]
    have hr2 : 2 ≤ r := by omega
    have hre : 0 ≤ (gowersInner N (fun _ : Fin r → Bool => a)).re := by
      have := lemma7a_re_nonneg hN hr2 ha
      simpa only [gowersPow, hN0, hr0, hr1, or_self, ↓reduceIte] using this
    rw [← Real.rpow_natCast, ← Real.rpow_mul hre]
    have hpow : (1 : ℝ) / (2 ^ r : ℝ) * ((2 ^ r : ℕ) : ℝ) = 1 := by
      push_cast
      have hpos : (2 : ℝ) ^ r ≠ 0 := by positivity
      field_simp
    rw [hpow, Real.rpow_one]

lemma gowersNorm_pow_eq_norm_inner {r N : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r)
    {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) :
    (gowersNorm r N a) ^ (2 ^ r) = ‖gowersInner N (fun _ : Fin r → Bool => a)‖ := by
  rw [gowersNorm_pow_eq_re hN (by omega) ha]
  have him := lemma7a_im_eq_zero hN hr ha
  have hre := lemma7a_re_nonneg hN hr ha
  have hN0 : N ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  have hr1 : r ≠ 1 := by omega
  have hpow : gowersPow r N a = gowersInner N (fun _ : Fin r → Bool => a) := by
    simp only [gowersPow, hN0, hr0, hr1, or_self, ↓reduceIte]
  rw [hpow] at him hre ⊢
  have hEq : gowersInner N (fun _ : Fin r → Bool => a) =
      ((gowersInner N (fun _ : Fin r → Bool => a)).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  conv_rhs => rw [hEq]
  rw [Complex.norm_real, Real.norm_of_nonneg hre]

lemma gowersNorm_zero (r N : ℕ) : gowersNorm r N (0 : ℤ → ℂ) = 0 := by
  unfold gowersNorm
  split_ifs with h0 h1
  · rfl
  · simp
  · push Not at h0
    have hpow : gowersPow r N (0 : ℤ → ℂ) = 0 := by
      simp only [gowersPow, gowersInner, h0.1, h0.2, h1, or_self, ↓reduceIte]
      have hprod : ∀ (n : ℤ) (h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ)),
          ∏ ε : Fin r → Bool, parityConj (cubeWeight ε) ((0 : ℤ → ℂ) (n + cubeDot ε (fun j => (h j).1))) = 0 := by
        intro n h
        refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
        simp [parityConj_zero]
      simp_rw [hprod]
      simp
    rw [hpow]
    simp

/-- Inductive step of Gowers–Cauchy–Schwarz over the first `m ≤ r` coordinates. -/
private lemma gowersInner_gcs_aux {r N : ℕ} (hN : 1 ≤ N) :
    ∀ (m : ℕ), m ≤ r →
      ∀ (f : (Fin r → Bool) → ℤ → ℂ), (∀ ε, IsSupportedOnIcc N (f ε)) →
        ‖gowersInner N f‖ ^ (2 ^ m) ≤
          ∏ δ : Fin m → Bool,
            ‖gowersInner N (fun ε => f (fun j => if hj : j.1 < m then δ ⟨j.1, hj⟩ else ε j))‖
  | 0, _, f, _ => by
      simp
  | m + 1, hm, f, hf => by
      have ih := gowersInner_gcs_aux hN m (by omega) f hf
      let k : Fin r := ⟨m, hm⟩
      have hpow : ‖gowersInner N f‖ ^ (2 ^ (m + 1)) = (‖gowersInner N f‖ ^ (2 ^ m)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      rw [hpow]
      have h1 :
          (‖gowersInner N f‖ ^ (2 ^ m)) ^ 2 ≤
            (∏ δ : Fin m → Bool,
              ‖gowersInner N (fun ε => f (fun j => if hj : j.1 < m then δ ⟨j.1, hj⟩ else ε j))‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih 2
      rw [← Finset.prod_pow] at h1
      have h2 :
          (∏ δ : Fin m → Bool,
            ‖gowersInner N (fun ε => f (fun j => if hj : j.1 < m then δ ⟨j.1, hj⟩ else ε j))‖ ^ 2) ≤
          ∏ δ : Fin m → Bool,
            (‖gowersInner N (dupFace k false (fun ε => f (fun j => if hj : j.1 < m then δ ⟨j.1, hj⟩ else ε j)))‖ *
             ‖gowersInner N (dupFace k true (fun ε => f (fun j => if hj : j.1 < m then δ ⟨j.1, hj⟩ else ε j)))‖) := by
        gcongr with δ _
        exact gowersInner_cs_step hN k _ (fun ε => hf _)
      -- Reindex `(Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool)` via `Fin.snoc`
      let e : ((Fin m → Bool) × Bool) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
          invFun := fun δ => (Fin.init δ, δ (Fin.last m))
          left_inv := fun p => by
            refine Prod.ext ?_ ?_
            · funext i; simp [Fin.init, Fin.snoc]
            · simp [Fin.snoc]
          right_inv := fun δ => by
            ext i
            dsimp only
            by_cases hi : i.1 < m
            · have : i = (⟨i.1, hi⟩ : Fin m).castSucc := by ext; rfl
              rw [this, Fin.snoc_castSucc]; rfl
            · have : i = Fin.last m := by ext; simp [Fin.last]; omega
              rw [this, Fin.snoc_last] }
      have h3 :
          (∏ δ : Fin m → Bool,
            (‖gowersInner N (dupFace k false (fun ε => f (fun j => if hj : j.1 < m then δ ⟨j.1, hj⟩ else ε j)))‖ *
             ‖gowersInner N (dupFace k true (fun ε => f (fun j => if hj : j.1 < m then δ ⟨j.1, hj⟩ else ε j)))‖)) =
          ∏ δ' : Fin (m + 1) → Bool,
            ‖gowersInner N (fun ε => f (fun j => if hj : j.1 < m + 1 then δ' ⟨j.1, hj⟩ else ε j))‖ := by
        rw [← Fintype.prod_equiv e _ _ (fun _ => rfl)]
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun δ _ => ?_
        conv_rhs => rw [Fintype.prod_bool, mul_comm]
        congr 1
        · congr 2; ext ε n
          simp only [dupFace]
          congr 2; ext j
          by_cases hj1 : j.1 < m
          · have hjk : j ≠ k := by intro h; subst h; simp only [k] at hj1; omega
            have hj2 : j.1 < m + 1 := by omega
            have hsnoc : (e (δ, false)) ⟨j.1, hj2⟩ = δ ⟨j.1, hj1⟩ := by
              change Fin.snoc (α := fun _ => Bool) δ false (Fin.castSucc ⟨j.1, hj1⟩) = δ ⟨j.1, hj1⟩
              rw [Fin.snoc_castSucc]
            simp [hj1, hj2, hsnoc]
          · by_cases hjk : j = k
            · subst hjk
              have hj2 : k.1 < m + 1 := by simp [k]
              have hsnoc : (e (δ, false)) ⟨k.1, hj2⟩ = false := by
                change Fin.snoc (α := fun _ => Bool) δ false (Fin.last m) = false
                simp [Fin.snoc_last]
              simp [k, hsnoc]
            · have hj2 : ¬ j.1 < m + 1 := by
                have : j.1 ≠ m := fun h => hjk (Fin.ext h)
                omega
              simp [hj1, hj2, Function.update, hjk]
        · congr 2; ext ε n
          simp only [dupFace]
          congr 2; ext j
          by_cases hj1 : j.1 < m
          · have hjk : j ≠ k := by intro h; subst h; simp only [k] at hj1; omega
            have hj2 : j.1 < m + 1 := by omega
            have hsnoc : (e (δ, true)) ⟨j.1, hj2⟩ = δ ⟨j.1, hj1⟩ := by
              change Fin.snoc (α := fun _ => Bool) δ true (Fin.castSucc ⟨j.1, hj1⟩) = δ ⟨j.1, hj1⟩
              rw [Fin.snoc_castSucc]
            simp [hj1, hj2, hsnoc]
          · by_cases hjk : j = k
            · subst hjk
              have hj2 : k.1 < m + 1 := by simp [k]
              have hsnoc : (e (δ, true)) ⟨k.1, hj2⟩ = true := by
                change Fin.snoc (α := fun _ => Bool) δ true (Fin.last m) = true
                simp [Fin.snoc_last]
              simp [k, hsnoc]
            · have hj2 : ¬ j.1 < m + 1 := by
                have : j.1 ≠ m := fun h => hjk (Fin.ext h)
                omega
              simp [hj1, hj2, Function.update, hjk]
      exact le_trans h1 (le_trans h2 h3.le)

/-- **Lemma 7(a) — Gowers–Cauchy–Schwarz inequality (display (17)).** -/
theorem lemma7a_gcs {r N : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r)
    (f : (Fin r → Bool) → ℤ → ℂ) (hf : ∀ ε, IsSupportedOnIcc N (f ε)) :
    ‖gowersInner N f‖ ≤ ∏ ε : Fin r → Bool, gowersNorm r N (f ε) := by
  have haux := gowersInner_gcs_aux hN r le_rfl f hf
  have hrhs :
      (∏ δ : Fin r → Bool,
        ‖gowersInner N (fun ε => f (fun j => if hj : j.1 < r then δ ⟨j.1, hj⟩ else ε j))‖) =
      (∏ δ : Fin r → Bool, gowersNorm r N (f δ)) ^ (2 ^ r) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun δ _ => ?_
    have hfun : (fun ε : Fin r → Bool => f (fun j => if hj : j.1 < r then δ ⟨j.1, hj⟩ else ε j)) =
        (fun _ => f δ) := by
      ext ε n
      congr 2; ext j
      simp [j.2]
    rw [hfun, ← gowersNorm_pow_eq_norm_inner hN hr (hf δ)]
  rw [hrhs] at haux
  exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ r ≠ 0)
    (Finset.prod_nonneg fun δ _ => gowersNorm_nonneg (hf δ)) haux

/-- **Lemma 7(a) — Triangle inequality for finite-interval Gowers norms.** -/
theorem lemma7a_triangle {r N : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {a b : ℤ → ℂ} (ha : IsSupportedOnIcc N a) (hb : IsSupportedOnIcc N b) :
    gowersNorm r N (a + b) ≤ gowersNorm r N a + gowersNorm r N b := by
  have hN0 : N ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  by_cases hr1 : r = 1
  · subst hr1
    simp only [gowersNorm, hN0, Nat.one_ne_zero, or_self, ↓reduceIte]
    have hsum :
        ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (a + b) n =
        ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n +
        ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b n := by
      simp [Finset.sum_add_distrib, mul_add]
    rw [hsum]
    exact norm_add_le _ _
  · have hr2 : 2 ≤ r := by omega
    classical
    have hexpand :
        gowersInner N (fun _ : Fin r → Bool => a + b) =
          ∑ T ∈ (Finset.univ : Finset (Fin r → Bool)).powerset,
            gowersInner N (fun ε => if ε ∈ T then a else b) := by
      simp only [gowersInner, hN0, ↓reduceIte]
      rw [← Finset.mul_sum]
      congr 1
      have hpoint :
          ∀ (n : ℤ) (h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ)),
            (∏ ε : Fin r → Bool,
              parityConj (cubeWeight ε) ((a + b) (n + cubeDot ε (fun j => (h j).1)))) =
            ∑ T ∈ (Finset.univ : Finset (Fin r → Bool)).powerset,
              ∏ ε : Fin r → Bool,
                parityConj (cubeWeight ε)
                  ((if ε ∈ T then a else b) (n + cubeDot ε (fun j => (h j).1))) := by
        intro n h
        have h1 :
            (∏ ε : Fin r → Bool,
              parityConj (cubeWeight ε) ((a + b) (n + cubeDot ε (fun j => (h j).1)))) =
            ∏ ε : Fin r → Bool,
              (parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1))) +
               parityConj (cubeWeight ε) (b (n + cubeDot ε (fun j => (h j).1)))) := by
          refine Finset.prod_congr rfl fun ε _ => ?_
          exact parityConj_add _ _ _
        rw [h1, Finset.prod_add]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ε => ε ∈ T)]
        congr 1
        · have hf1 : Finset.univ.filter (fun ε : Fin r → Bool => ε ∈ T) = T := by
            ext ε; simp
          rw [hf1]
          exact Finset.prod_congr rfl fun ε hε => by simp [hε]
        · have hf2 : Finset.univ.filter (fun ε : Fin r → Bool => ε ∉ T) = Finset.univ \ T := by
            ext ε; simp
          rw [hf2]
          exact Finset.prod_congr rfl fun ε hε => by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hε
            simp [hε]
      simp_rw [hpoint]
      trans ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ T ∈ (Finset.univ : Finset (Fin r → Bool)).powerset,
          ∑ h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ∏ ε : Fin r → Bool,
              parityConj (cubeWeight ε)
                ((if ε ∈ T then a else b) (n + cubeDot ε (fun j => (h j).1)))
      · refine Finset.sum_congr rfl fun n _ => ?_
        exact Finset.sum_comm
      · exact Finset.sum_comm
    have hpow_le :
        (gowersNorm r N (a + b)) ^ (2 ^ r) ≤
          (gowersNorm r N a + gowersNorm r N b) ^ (2 ^ r) := by
      rw [gowersNorm_pow_eq_norm_inner hN hr2 (ha.add hb), hexpand]
      calc
        ‖∑ T ∈ (Finset.univ : Finset (Fin r → Bool)).powerset,
            gowersInner N (fun ε => if ε ∈ T then a else b)‖
          ≤ ∑ T ∈ (Finset.univ : Finset (Fin r → Bool)).powerset,
              ‖gowersInner N (fun ε => if ε ∈ T then a else b)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin r → Bool)).powerset,
              ∏ ε : Fin r → Bool, gowersNorm r N (if ε ∈ T then a else b) := by
            refine Finset.sum_le_sum fun T _ => ?_
            exact lemma7a_gcs hN hr2 _ (fun ε => by split_ifs <;> assumption)
        _ = ∑ T ∈ (Finset.univ : Finset (Fin r → Bool)).powerset,
              (∏ _ε ∈ T, gowersNorm r N a) * (∏ _ε ∈ Finset.univ \ T, gowersNorm r N b) := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ε => ε ∈ T)]
            congr 1
            · have hf1 : Finset.univ.filter (fun ε : Fin r → Bool => ε ∈ T) = T := by
                ext ε; simp
              rw [hf1]
              exact Finset.prod_congr rfl fun ε hε => by simp [hε]
            · have hf2 : Finset.univ.filter (fun ε : Fin r → Bool => ε ∉ T) = Finset.univ \ T := by
                ext ε; simp
              rw [hf2]
              exact Finset.prod_congr rfl fun ε hε => by
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hε
                simp [hε]
        _ = ∏ _ε : Fin r → Bool, (gowersNorm r N a + gowersNorm r N b) :=
            (Finset.prod_add _ _ _).symm
        _ = (gowersNorm r N a + gowersNorm r N b) ^ (2 ^ r) := by
            simp [Fintype.card_fin]
    exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ r ≠ 0)
      (add_nonneg (gowersNorm_nonneg ha) (gowersNorm_nonneg hb)) hpow_le

/-- Recursion identity (16): for `N ≥ 1`, `r ≥ 1`, `IsSupportedOnIcc N a`,
`gowersPow (r + 1) N a = (1 / N) * ∑ h ∈ Ioo (-N) N, gowersPow r N (seqMulDiff h a)`. -/
lemma gowersPow_succ_eq {r N : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) :
    gowersPow (r + 1) N a =
      ((1 : ℂ) / (N : ℂ)) *
        ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), gowersPow r N (seqMulDiff h a) := by
  classical
  have hN0 : N ≠ 0 := by omega
  have hr1 : r + 1 ≠ 1 := by omega
  have hr0 : r ≠ 0 := by omega
  simp only [gowersPow, hN0, hr0, hr1, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self,
    ↓reduceIte]
  by_cases hreq1 : r = 1
  · subst hreq1
    -- Direct calculation for `r = 1`: `gowersPow 2 N a` via `gowersInner_split_coord` at `k = 1`
    have hsplit := gowersInner_split_coord hN (1 : Fin 2) (fun _ : Fin 2 → Bool => a) (fun _ => ha)
    dsimp only at hsplit
    rw [hsplit]
    simp only [↓reduceIte]
    -- Reindex `{ j : Fin 2 // j ≠ 1 } → Ioo (-N) N` to `Ioo (-N) N`
    let eH : ({ j : Fin 2 // j ≠ 1 } → Finset.Ioo (-(N : ℤ)) (N : ℤ)) ≃
        Finset.Ioo (-(N : ℤ)) (N : ℤ) :=
      { toFun := fun h' => h' ⟨0, by decide⟩
        invFun := fun hk j => hk
        left_inv := fun h' => by
          ext j
          have hj : j = ⟨0, by decide⟩ := by
            rcases j with ⟨j, hj⟩
            fin_cases j
            · rfl
            · exact (hj rfl).elim
          rw [hj]
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv eH _ (fun hk =>
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff hk.1 a n) *
        starRingEnd ℂ (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff hk.1 a n))]
    swap
    · intro h'
      have hE₀ : Finset.univ.filter (fun ε : Fin 2 → Bool => ε 1 = false) =
          {![false, false], ![true, false]} := by
        ext ε
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h1
          cases h0 : ε 0
          · left; ext i; fin_cases i <;> simp [h0, h1]
          · right; ext i; fin_cases i <;> simp [h0, h1]
        · rintro (rfl | rfl) <;> rfl
      have hS :
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ε ∈ Finset.univ.filter (fun ε : Fin 2 → Bool => ε 1 = false),
              parityConj (cubeWeight ε)
                (a (n + cubeDot ε (fun j => if hj : j = 1 then 0 else (h' ⟨j, hj⟩).1)))) =
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (eH h').1 a n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hE₀, Finset.prod_pair (by decide)]
        have hw0 : cubeWeight ![false, false] = 0 := by decide
        have hw1 : cubeWeight ![true, false] = 1 := by decide
        have hd0 : cubeDot ![false, false]
            (fun j => if hj : j = 1 then 0 else (h' ⟨j, hj⟩).1) = 0 := by
          simp [cubeDot]
        have hd1 : cubeDot ![true, false]
            (fun j => if hj : j = 1 then 0 else (h' ⟨j, hj⟩).1) = (eH h').1 := by
          simp [cubeDot, Fin.sum_univ_two, eH]
        rw [hw0, hw1, hd0, hd1]
        simp [parityConj, seqMulDiff]
      rw [hS]
    rw [Finset.sum_coe_sort (Finset.Ioo (-(N : ℤ)) (N : ℤ))
      (fun h => (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff h a n) *
        starRingEnd ℂ (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff h a n))]
    have hterm :
        ∀ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ((‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff h a n‖ ^ 2 : ℝ) : ℂ) =
          ((1 : ℂ) / (N : ℂ) ^ 2) *
            ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff h a n) *
              starRingEnd ℂ (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff h a n)) := by
      intro h _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
      have hNnorm : ‖((1 : ℂ) / (N : ℂ))‖ ^ 2 = (1 : ℝ) / (N : ℝ) ^ 2 := by
        simp
      rw [hNnorm]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  · -- `r ≥ 2`: split off the last coordinate `Fin.last r`
    simp only [hreq1, ↓reduceIte, gowersInner, hN0]
    rw [← Finset.mul_sum]
    have hcoeff :
        ((1 : ℂ) / (N : ℂ) ^ (r + 1 + 1)) =
          ((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ) ^ (r + 1)) := by
      rw [pow_succ]; ring
    rw [hcoeff, mul_assoc]
    congr 1
    -- Reindex `h : Fin (r + 1) → Ioo (-N) N` into `(Fin r → Ioo (-N) N) × Ioo (-N) N`
    let eH : (Fin (r + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ)) ≃
        ((Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ)) × Finset.Ioo (-(N : ℤ)) (N : ℤ)) :=
      { toFun := fun h => (Fin.init h, h (Fin.last r))
        invFun := fun p => Fin.snoc (α := fun _ => Finset.Ioo (-(N : ℤ)) (N : ℤ)) p.1 p.2
        left_inv := fun h => by
          ext i
          dsimp only
          by_cases hi : i.1 < r
          · have : i = (⟨i.1, hi⟩ : Fin r).castSucc := by ext; rfl
            rw [this, Fin.snoc_castSucc]; rfl
          · have : i = Fin.last r := by ext; simp [Fin.last]; omega
            rw [this, Fin.snoc_last]
        right_inv := fun p => by
          refine Prod.ext ?_ ?_
          · funext i; simp [Fin.init, Fin.snoc]
          · simp [Fin.snoc] }
    have hprod_eq :
        ∀ (n : ℤ) (h' : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ))
          (hr_val : Finset.Ioo (-(N : ℤ)) (N : ℤ)),
          (∏ ε : Fin (r + 1) → Bool,
            parityConj (cubeWeight ε)
              (a (n + cubeDot ε (fun j => (Fin.snoc (α := fun _ => Finset.Ioo (-(N : ℤ)) (N : ℤ)) h' hr_val j).1)))) =
          ∏ ε' : Fin r → Bool,
            parityConj (cubeWeight ε')
              (seqMulDiff hr_val.1 a (n + cubeDot ε' (fun j => (h' j).1))) := by
      intro n h' hr_val
      let eE : ((Fin r → Bool) × Bool) ≃ (Fin (r + 1) → Bool) :=
        { toFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
          invFun := fun ε => (Fin.init ε, ε (Fin.last r))
          left_inv := fun p => by
            refine Prod.ext ?_ ?_
            · funext i; simp [Fin.init, Fin.snoc]
            · simp [Fin.snoc]
          right_inv := fun ε => by
            ext i
            dsimp only
            by_cases hi : i.1 < r
            · have : i = (⟨i.1, hi⟩ : Fin r).castSucc := by ext; rfl
              rw [this, Fin.snoc_castSucc]; rfl
            · have : i = Fin.last r := by ext; simp [Fin.last]; omega
              rw [this, Fin.snoc_last] }
      rw [← Fintype.prod_equiv eE _ _ (fun _ => rfl)]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun ε' _ => ?_
      rw [Fintype.prod_bool, mul_comm]
      have hw_false : cubeWeight (Fin.snoc (α := fun _ => Bool) ε' false) = cubeWeight ε' := by
        unfold cubeWeight
        refine Finset.card_bij (fun j hj => ⟨j.1, ?_⟩) ?_ ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_contra hge
          have hj_last : j = Fin.last r := by ext; simp [Fin.last]; omega
          rw [hj_last, Fin.snoc_last] at hj
          exact Bool.false_ne_true hj
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hj_lt : j.1 < r := by
            by_contra hge
            have hj_last : j = Fin.last r := by ext; simp [Fin.last]; omega
            rw [hj_last, Fin.snoc_last] at hj
            exact Bool.false_ne_true hj
          have : j = (⟨j.1, hj_lt⟩ : Fin r).castSucc := by ext; rfl
          rw [this, Fin.snoc_castSucc] at hj
          exact hj
        · intro j₁ _ j₂ _ heq
          ext; exact congrArg (fun x : Fin r => x.1) heq
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨j.castSucc, ?_, by ext; rfl⟩
          simp [Fin.snoc_castSucc, hj]
      have hw_true : cubeWeight (Fin.snoc (α := fun _ => Bool) ε' true) = cubeWeight ε' + 1 := by
        have hupd : Fin.snoc (α := fun _ => Bool) ε' true =
            Function.update (Fin.snoc (α := fun _ => Bool) ε' false) (Fin.last r) true := by
          ext i
          by_cases hi : i.1 < r
          · have : i = (⟨i.1, hi⟩ : Fin r).castSucc := by ext; rfl
            have hne : i ≠ Fin.last r := by rw [this]; exact Fin.castSucc_ne_last _
            rw [this, Fin.snoc_castSucc, Function.update_of_ne (by rw [← this]; exact hne),
              Fin.snoc_castSucc]
          · have : i = Fin.last r := by ext; simp [Fin.last]; omega
            rw [this, Fin.snoc_last, Function.update_self]
        rw [hupd, cubeWeight_update_true _ (Fin.last r) (Fin.snoc_last _ _), hw_false]
      have hd_false : cubeDot (Fin.snoc (α := fun _ => Bool) ε' false)
          (fun j => (Fin.snoc (α := fun _ => Finset.Ioo (-(N : ℤ)) (N : ℤ)) h' hr_val j).1) =
          cubeDot ε' (fun j => (h' j).1) := by
        unfold cubeDot
        rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        simp [Fin.snoc_castSucc]
      have hd_true : cubeDot (Fin.snoc (α := fun _ => Bool) ε' true)
          (fun j => (Fin.snoc (α := fun _ => Finset.Ioo (-(N : ℤ)) (N : ℤ)) h' hr_val j).1) =
          cubeDot ε' (fun j => (h' j).1) + hr_val.1 := by
        unfold cubeDot
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      simp only [eE, Equiv.coe_fn_mk]
      rw [hw_false, hw_true, hd_false, hd_true, parityConj_succ, parityConj_conj, ← parityConj_mul]
      simp [seqMulDiff, add_assoc]
    -- Reorder sums to match RHS
    congr 1
    calc
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ h : Fin (r + 1) → Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∏ ε : Fin (r + 1) → Bool,
            parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))
        = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ p : (Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ)) × Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ∏ ε : Fin (r + 1) → Bool,
                parityConj (cubeWeight ε)
                  (a (n + cubeDot ε (fun j =>
                    (Fin.snoc (α := fun _ => Finset.Ioo (-(N : ℤ)) (N : ℤ)) p.1 p.2 j).1))) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          exact Fintype.sum_equiv eH _ _ (fun h => by
            refine Finset.prod_congr rfl fun ε _ => ?_
            have he : Fin.snoc (α := fun _ => Finset.Ioo (-(N : ℤ)) (N : ℤ)) (eH h).1 (eH h).2 = h :=
              eH.left_inv h
            simp [he])
      _ = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ hr_val : Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ∑ h' : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ∏ ε' : Fin r → Bool,
                  parityConj (cubeWeight ε')
                    (seqMulDiff hr_val.1 a (n + cubeDot ε' (fun j => (h' j).1))) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun hr_val _ => Finset.sum_congr rfl fun h' _ => ?_
          exact hprod_eq n h' hr_val
      _ = ∑ hr_val : Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ h' : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ∏ ε' : Fin r → Bool,
                  parityConj (cubeWeight ε')
                    (seqMulDiff hr_val.1 a (n + cubeDot ε' (fun j => (h' j).1))) :=
          Finset.sum_comm
      _ = ∑ hr_val ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ h' : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ∏ ε' : Fin r → Bool,
                  parityConj (cubeWeight ε')
                    (seqMulDiff hr_val a (n + cubeDot ε' (fun j => (h' j).1))) :=
          Finset.sum_coe_sort (Finset.Ioo (-(N : ℤ)) (N : ℤ))
            (fun hr_val => ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ h' : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ∏ ε' : Fin r → Bool,
                  parityConj (cubeWeight ε')
                    (seqMulDiff hr_val a (n + cubeDot ε' (fun j => (h' j).1))))

/-- Real-valued recursion (16): `(gowersNorm (r + 1) N a)^(2^(r+1)) = (1/N) * ∑_{|h|<N} (gowersNorm r N (Δ_h a))^(2^r)`. -/
lemma gowersNorm_pow_succ_eq {r N : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) :
    (gowersNorm (r + 1) N a) ^ (2 ^ (r + 1)) =
      ((1 : ℝ) / (N : ℝ)) *
        ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (gowersNorm r N (seqMulDiff h a)) ^ (2 ^ r) := by
  rw [gowersNorm_pow_eq_re hN (by omega) ha, gowersPow_succ_eq hN hr ha]
  have hc : ((1 : ℂ) / (N : ℂ)) = (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  exact (gowersNorm_pow_eq_re hN hr (ha.seqMulDiff h)).symm

/-- **Lemma 7(a) — Monotonicity (display (12))**:
for `N ≥ 1`, `r ≥ 1`, `IsSupportedOnIcc N a`,
`gowersNorm r N a ≤ 2^{1/4} * gowersNorm (r + 1) N a`. -/
theorem lemma7a_mono {r N : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    ∀ {a : ℤ → ℂ}, IsSupportedOnIcc N a →
      gowersNorm r N a ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (r + 1) N a := by
  have h2pow4 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  induction r with
  | zero => omega
  | succ m ih =>
    intro a ha
    by_cases hm : m = 0
    · -- Base case `r = 1`: `gowersNorm 1 N a ≤ 2^(1/4) * gowersNorm 2 N a`
      subst hm
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have h1sq :
          (gowersNorm 1 N a) ^ 2 =
            (((1 : ℂ) / (N : ℂ) ^ 2) *
              ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff h a n).re := by
        change (gowersNorm 1 N a) ^ (2 ^ 1) = _
        rw [gowersNorm_pow_eq_re hN (by omega) ha]
        have hN0 : N ≠ 0 := by omega
        simp only [gowersPow, hN0, Nat.one_ne_zero, or_self, ↓reduceIte]
        rw [Complex.ofReal_re]
        have hsq :
            ((‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖ ^ 2 : ℝ) : ℂ) =
            ((1 : ℂ) / (N : ℂ) ^ 2) *
              ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) *
                starRingEnd ℂ (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
          have : ‖((1 : ℂ) / (N : ℂ))‖ ^ 2 = (1 : ℝ) / (N : ℝ) ^ 2 := by simp
          rw [this]; push_cast; ring
        rw [← Complex.ofReal_re (‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖ ^ 2)]
        rw [hsq]
        congr 2
        rw [map_sum, Finset.sum_mul_sum]
        -- Reindex `(n, m) ∈ Icc 1 N × Icc 1 N` to `(h, n) ∈ Ioo (-N) N × Icc 1 N`
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hshift :
            ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), seqMulDiff h a n =
              ∑ m ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).image (fun h => n + h),
                a n * starRingEnd ℂ (a m) := by
          rw [Finset.sum_image]
          · rfl
          · intro x _ y _ hxy; exact add_left_cancel hxy
        rw [hshift]
        have hsub : Finset.Icc (1 : ℤ) (N : ℤ) ⊆
            (Finset.Ioo (-(N : ℤ)) (N : ℤ)).image (fun h => n + h) := by
          intro m hm
          simp only [Finset.mem_Icc] at hn hm
          simp only [Finset.mem_image, Finset.mem_Ioo]
          exact ⟨m - n, ⟨by omega, by omega⟩, by omega⟩
        exact Finset.sum_subset hsub (fun m _ hm => by
          simp only [Finset.mem_Icc] at hm
          simp [ha m hm])
      have h1_le :
          (gowersNorm 1 N a) ^ 2 ≤
            ((1 : ℝ) / (N : ℝ)) *
              ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), gowersNorm 1 N (seqMulDiff h a) := by
        rw [h1sq]
        calc
          (((1 : ℂ) / (N : ℂ) ^ 2) *
            ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff h a n).re
            ≤ ‖((1 : ℂ) / (N : ℂ) ^ 2) *
                ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff h a n‖ :=
              Complex.re_le_norm _
          _ = ‖((1 : ℂ) / (N : ℂ)) *
                ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  (((1 : ℂ) / (N : ℂ)) *
                    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff h a n)‖ := by
              congr 1; rw [← Finset.mul_sum]; ring
          _ ≤ ((1 : ℝ) / (N : ℝ)) *
                ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ‖((1 : ℂ) / (N : ℂ)) *
                    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff h a n‖ := by
              rw [norm_mul]
              have : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
              rw [this]
              gcongr
              exact norm_sum_le _ _
          _ = ((1 : ℝ) / (N : ℝ)) *
                ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), gowersNorm 1 N (seqMulDiff h a) := by
              refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
              unfold gowersNorm
              have hN0 : N ≠ 0 := by omega
              simp [hN0]
      -- Square both sides and apply Cauchy–Schwarz on `Ioo (-N) N`
      have hcard : ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast card_Ioo_neg_nat_le N
      have hcs :
          (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), gowersNorm 1 N (seqMulDiff h a)) ^ 2 ≤
            (2 * (N : ℝ)) *
              ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (gowersNorm 1 N (seqMulDiff h a)) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioo (-(N : ℤ)) (N : ℤ))
          (fun _ => (1 : ℝ)) (fun h => gowersNorm 1 N (seqMulDiff h a))
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
        exact le_trans h (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hpow4 :
          (gowersNorm 1 N a) ^ 4 ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm 2 N a) ^ 4 := by
        rw [mul_pow, h2pow4]
        have hrec := gowersNorm_pow_succ_eq hN (by omega : 1 ≤ 1) ha
        norm_num at hrec
        calc
          (gowersNorm 1 N a) ^ 4 = ((gowersNorm 1 N a) ^ 2) ^ 2 := by ring
          _ ≤ (((1 : ℝ) / (N : ℝ)) *
                ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), gowersNorm 1 N (seqMulDiff h a)) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) h1_le 2
          _ = ((1 : ℝ) / (N : ℝ) ^ 2) *
                (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), gowersNorm 1 N (seqMulDiff h a)) ^ 2 := by
              ring
          _ ≤ ((1 : ℝ) / (N : ℝ) ^ 2) *
                ((2 * (N : ℝ)) *
                  ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (gowersNorm 1 N (seqMulDiff h a)) ^ 2) := by
              gcongr
          _ = 2 * (((1 : ℝ) / (N : ℝ)) *
                ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (gowersNorm 1 N (seqMulDiff h a)) ^ 2) := by
              field_simp
          _ = 2 * (gowersNorm 2 N a) ^ 4 := by
              rw [hrec]; simp [one_div]
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
        (mul_nonneg (by positivity) (gowersNorm_nonneg ha)) hpow4
    · -- Inductive step: `m ≥ 1`, so `r = m + 1 ≥ 2`
      have hm1 : 1 ≤ m := by omega
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hrec1 := gowersNorm_pow_succ_eq hN hm1 ha
      have hrec2 := gowersNorm_pow_succ_eq hN (by omega : 1 ≤ m + 1) ha
      have hstep :
          (gowersNorm (m + 1) N a) ^ (2 ^ (m + 1)) ≤
            ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 ^ m) *
              (((1 : ℝ) / (N : ℝ)) *
                ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  (gowersNorm (m + 1) N (seqMulDiff h a)) ^ (2 ^ m)) := by
        rw [hrec1, mul_left_comm]
        gcongr
        rw [Finset.mul_sum]
        gcongr with h _
        rw [← mul_pow]
        exact pow_le_pow_left₀ (gowersNorm_nonneg (ha.seqMulDiff h))
          (ih hm1 (ha.seqMulDiff h)) (2 ^ m)
      have hcard : ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast card_Ioo_neg_nat_le N
      have hcs :
          (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            (gowersNorm (m + 1) N (seqMulDiff h a)) ^ (2 ^ m)) ^ 2 ≤
          (2 * (N : ℝ)) *
            ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
              (gowersNorm (m + 1) N (seqMulDiff h a)) ^ (2 ^ (m + 1)) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioo (-(N : ℤ)) (N : ℤ))
          (fun _ => (1 : ℝ)) (fun h => (gowersNorm (m + 1) N (seqMulDiff h a)) ^ (2 ^ m))
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
        refine le_trans h ?_
        have hsq : ∀ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ((gowersNorm (m + 1) N (seqMulDiff h a)) ^ (2 ^ m)) ^ 2 =
              (gowersNorm (m + 1) N (seqMulDiff h a)) ^ (2 ^ (m + 1)) := by
          intro h _; rw [← pow_mul, pow_succ]
        rw [Finset.sum_congr rfl hsq]
        exact mul_le_mul_of_nonneg_right hcard
          (Finset.sum_nonneg fun h _ => pow_nonneg (gowersNorm_nonneg (ha.seqMulDiff h)) _)
      -- Constant bound: `(2^(1/4))^(2^(m+1)) * 2 ≤ (2^(1/4))^(2^(m+2))`
      have hconst :
          ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 ^ (m + 1)) * 2 ≤
            ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 ^ (m + 2)) := by
        let k := 2 ^ (m - 1)
        have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by norm_num)
        have h2m1 : 2 ^ (m + 1) = 4 * k := by
          have : m + 1 = (m - 1) + 2 := by omega
          rw [this, pow_add]; ring
        have h2m2 : 2 ^ (m + 2) = 4 * (2 * k) := by
          have : m + 2 = (m - 1) + 3 := by omega
          rw [this, pow_add]; ring
        rw [h2m1, h2m2, pow_mul, pow_mul, h2pow4, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hpow_le :
          (gowersNorm (m + 1) N a) ^ (2 ^ (m + 2)) ≤
            ((2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (m + 2) N a) ^ (2 ^ (m + 2)) := by
        rw [mul_pow]
        calc
          (gowersNorm (m + 1) N a) ^ (2 ^ (m + 2))
            = ((gowersNorm (m + 1) N a) ^ (2 ^ (m + 1))) ^ 2 := by
              rw [← pow_mul, pow_succ]
          _ ≤ (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 ^ m) *
                (((1 : ℝ) / (N : ℝ)) *
                  ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
                    (gowersNorm (m + 1) N (seqMulDiff h a)) ^ (2 ^ m))) ^ 2 :=
              pow_le_pow_left₀ (pow_nonneg (gowersNorm_nonneg ha) _) hstep 2
          _ = ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 ^ (m + 1)) *
                ((1 : ℝ) / (N : ℝ) ^ 2) *
                (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  (gowersNorm (m + 1) N (seqMulDiff h a)) ^ (2 ^ m)) ^ 2 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_succ]; ring
          _ ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 ^ (m + 1)) *
                ((1 : ℝ) / (N : ℝ) ^ 2) *
                ((2 * (N : ℝ)) *
                  ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
                    (gowersNorm (m + 1) N (seqMulDiff h a)) ^ (2 ^ (m + 1))) := by
              gcongr
          _ = (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 ^ (m + 1)) * 2) *
                (((1 : ℝ) / (N : ℝ)) *
                  ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
                    (gowersNorm (m + 1) N (seqMulDiff h a)) ^ (2 ^ (m + 1))) := by
              field_simp
          _ = (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 ^ (m + 1)) * 2) *
                (gowersNorm (m + 2) N a) ^ (2 ^ (m + 2)) := by
              rw [← hrec2]
          _ ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 ^ (m + 2)) *
                (gowersNorm (m + 2) N a) ^ (2 ^ (m + 2)) :=
              mul_le_mul_of_nonneg_right hconst (pow_nonneg (gowersNorm_nonneg ha) _)
      exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ (m + 2) ≠ 0)
        (mul_nonneg (by positivity) (gowersNorm_nonneg ha)) hpow_le

/-- Iterated Gowers-norm monotonicity: for `1 ≤ q ≤ r`,
`gowersNorm q N a ≤ (2^(1/4))^(r - q) * gowersNorm r N a`. -/
theorem gowersNorm_le_of_le {q r N : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hqr : q ≤ r)
    {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) :
    gowersNorm q N a ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (r - q) * gowersNorm r N a := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hqm : q ≤ m
    · have h1 := ih hqm
      have h2 := lemma7a_mono hN (by omega : 1 ≤ m) ha
      have hsub : m + 1 - q = (m - q) + 1 := by omega
      rw [hsub, pow_succ]
      calc
        gowersNorm q N a
          ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (m - q) * gowersNorm m N a := h1
        _ ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (m - q) *
              ((2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (m + 1) N a) := by gcongr
        _ = ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (m - q) * (2 : ℝ) ^ ((1 : ℝ) / 4) *
              gowersNorm (m + 1) N a := by ring
    · have hqeq : q = m + 1 := by omega
      subst hqeq
      simp

/-! ### Part (b): Sup-norm bound, asymmetric & symmetric `L^1`-stability, and scale-down -/

/-- **Lemma 7(b) — Sup-norm bound**:
if `‖a n‖ ≤ M` for all `n`, then `gowersNorm r N a ≤ 2^{r / 2^r} * M`. -/
theorem lemma7b_bound {r N : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {a : ℤ → ℂ} (ha : IsSupportedOnIcc N a) {M : ℝ} (hM : 0 ≤ M) (haM : ∀ n, ‖a n‖ ≤ M) :
    gowersNorm r N a ≤ (2 : ℝ) ^ ((r : ℝ) / (2 ^ r : ℝ)) * M := by
  have hN0 : N ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hr1 : r = 1
  · subst hr1
    simp only [gowersNorm, hN0, Nat.one_ne_zero, or_self, ↓reduceIte]
    have hle1 : ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖ ≤ M := by
      rw [norm_mul]
      have h1 : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
      rw [h1]
      calc
        ((1 : ℝ) / (N : ℝ)) * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖
          ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), M := by
            gcongr with n _; exact haM n
        _ = M := by
            simp [mul_comm, hNpos.ne']
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / (2 ^ 1 : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    calc
      ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖
        ≤ 1 * M := by simpa using hle1
      _ ≤ (2 : ℝ) ^ (((1 : ℕ) : ℝ) / (2 ^ 1 : ℝ)) * M := by
          gcongr; simpa using h2ge1
  · have hr2 : 2 ≤ r := by omega
    have hpow_le :
        (gowersNorm r N a) ^ (2 ^ r) ≤ ((2 : ℝ) ^ ((r : ℝ) / (2 ^ r : ℝ)) * M) ^ (2 ^ r) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
      have hexp : ((r : ℝ) / (2 ^ r : ℝ)) * ((2 ^ r : ℕ) : ℝ) = (r : ℝ) := by
        push_cast; field_simp
      rw [hexp, Real.rpow_natCast]
      rw [gowersNorm_pow_eq_norm_inner hN hr2 ha]
      simp only [gowersInner, hN0, ↓reduceIte, norm_mul]
      have hc : ‖((1 : ℂ) / (N : ℂ) ^ (r + 1))‖ = (1 : ℝ) / (N : ℝ) ^ (r + 1) := by
        simp [norm_pow]
      rw [hc]
      have hterm :
          ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∀ h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ‖∏ ε : Fin r → Bool,
                parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))‖ ≤ M ^ (2 ^ r) := by
        intro n _ h
        rw [norm_prod]
        calc
          ∏ ε : Fin r → Bool, ‖parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))‖
            = ∏ ε : Fin r → Bool, ‖a (n + cubeDot ε (fun j => (h j).1))‖ := by
              refine Finset.prod_congr rfl fun ε _ => parityConj_norm _ _
          _ ≤ ∏ _ε : Fin r → Bool, M := by
              gcongr with ε _
              exact haM _
          _ = M ^ (2 ^ r) := by simp [Fintype.card_fin]
      have hsum_le :
          ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ∏ ε : Fin r → Bool,
                parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))‖ ≤
          (N : ℝ) * (2 * (N : ℝ)) ^ r * M ^ (2 ^ r) := by
        calc
          ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ∏ ε : Fin r → Bool,
                parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))‖
            ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∑ h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  ‖∏ ε : Fin r → Bool,
                    parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))‖ :=
              le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => norm_sum_le _ _)
          _ ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∑ _h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ), M ^ (2 ^ r) :=
              Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun h _ => hterm n hn h
          _ = ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ) *
                (((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ^ r * M ^ (2 ^ r)) := by
              simp [Fintype.card_fin, Fintype.card_coe]
          _ ≤ (N : ℝ) * ((2 * (N : ℝ)) ^ r * M ^ (2 ^ r)) := by
              rw [card_Icc_int_nat]
              gcongr
              exact_mod_cast card_Ioo_neg_nat_le N
          _ = (N : ℝ) * (2 * (N : ℝ)) ^ r * M ^ (2 ^ r) := by ring
      calc
        ((1 : ℝ) / (N : ℝ) ^ (r + 1)) *
          ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ∏ ε : Fin r → Bool,
                parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))‖
          ≤ ((1 : ℝ) / (N : ℝ) ^ (r + 1)) * ((N : ℝ) * (2 * (N : ℝ)) ^ r * M ^ (2 ^ r)) := by
            gcongr
        _ = (2 : ℝ) ^ r * M ^ (2 ^ r) := by
            rw [mul_pow, pow_succ]
            field_simp
    exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ r ≠ 0) (by positivity) hpow_le

/-- **Lemma 7(b) — Asymmetric single-slot `L^1`-stability (display (13))**:
NO `L^∞` bound assumed on `b`. -/
theorem lemma7b_asym_l1 {r N : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {a b : ℤ → ℂ} (ha : IsSupportedOnIcc N a) (hb : IsSupportedOnIcc N b)
    {M : ℝ} (hM : 0 ≤ M) (haM : ∀ n, ‖a n‖ ≤ M) :
    (gowersNorm r N a) ^ (2 ^ r) ≤
      gowersNorm r N b * (gowersNorm r N a) ^ (2 ^ r - 1) +
        (2 : ℝ) ^ r * M ^ (2 ^ r - 1) *
          (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hr1 : r = 1
  · subst hr1
    have htri : gowersNorm 1 N a ≤ gowersNorm 1 N b +
        ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖ := by
      have ha_eq : a = b + (a - b) := by ext n; simp
      have h1 := lemma7a_triangle hN (by omega : 1 ≤ 1) hb (ha.sub hb)
      rw [← ha_eq] at h1
      refine le_trans h1 (add_le_add le_rfl ?_)
      simp only [gowersNorm, hN0, Nat.one_ne_zero, or_self, ↓reduceIte, norm_mul]
      have : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
      rw [this]
      gcongr
      exact norm_sum_le _ _
    have ha_le_M : gowersNorm 1 N a ≤ M := by
      simp only [gowersNorm, hN0, Nat.one_ne_zero, or_self, ↓reduceIte, norm_mul]
      have : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
      rw [this]
      calc
        ((1 : ℝ) / (N : ℝ)) * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖
          ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), M := by
            gcongr with n _; exact haM n
        _ = M := by simp [mul_comm, hNpos.ne']
    have ha_nn := gowersNorm_nonneg (r := 1) ha
    simp only [pow_one, Nat.reduceSub]
    calc
      (gowersNorm 1 N a) ^ 2 = gowersNorm 1 N a * gowersNorm 1 N a := sq _
      _ ≤ (gowersNorm 1 N b +
            ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) *
            gowersNorm 1 N a := mul_le_mul_of_nonneg_right htri ha_nn
      _ = gowersNorm 1 N b * gowersNorm 1 N a +
            gowersNorm 1 N a * (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
          ring
      _ ≤ gowersNorm 1 N b * gowersNorm 1 N a +
            (2 * M) * (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
          gcongr
          linarith
  · have hr2 : 2 ≤ r := by omega
    classical
    let ε₀ : Fin r → Bool := fun _ => false
    let fb : (Fin r → Bool) → ℤ → ℂ := fun ε => if ε = ε₀ then b else a
    let fdiff : (Fin r → Bool) → ℤ → ℂ := fun ε => if ε = ε₀ then a - b else a
    have hsplit : gowersInner N (fun _ : Fin r → Bool => a) =
        gowersInner N fb + gowersInner N fdiff := by
      simp only [gowersInner, hN0, ↓reduceIte]
      rw [← mul_add]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ε₀)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ε₀)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ε₀)]
      have hrest_b :
          (∏ ε ∈ Finset.univ.erase ε₀,
            parityConj (cubeWeight ε) (fb ε (n + cubeDot ε (fun j => (h j).1)))) =
          ∏ ε ∈ Finset.univ.erase ε₀,
            parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1))) := by
        refine Finset.prod_congr rfl fun ε hε => ?_
        have hne : ε ≠ ε₀ := Finset.ne_of_mem_erase hε
        simp [fb, hne]
      have hrest_d :
          (∏ ε ∈ Finset.univ.erase ε₀,
            parityConj (cubeWeight ε) (fdiff ε (n + cubeDot ε (fun j => (h j).1)))) =
          ∏ ε ∈ Finset.univ.erase ε₀,
            parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1))) := by
        refine Finset.prod_congr rfl fun ε hε => ?_
        have hne : ε ≠ ε₀ := Finset.ne_of_mem_erase hε
        simp [fdiff, hne]
      rw [hrest_b, hrest_d, ← add_mul]
      congr 1
      simp only [fb, fdiff, ε₀, ↓reduceIte, cubeWeight_false, parityConj_zero_idx, cubeDot_false,
        add_zero, Pi.sub_apply]
      ring
    have hfb_bound :
        ‖gowersInner N fb‖ ≤ gowersNorm r N b * (gowersNorm r N a) ^ (2 ^ r - 1) := by
      have h1 := lemma7a_gcs hN hr2 fb (fun ε => by
        dsimp [fb]; split_ifs <;> assumption)
      refine le_trans h1 ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ε₀)]
      have h0 : gowersNorm r N (fb ε₀) = gowersNorm r N b := by simp [fb]
      have hrest :
          (∏ ε ∈ Finset.univ.erase ε₀, gowersNorm r N (fb ε)) =
            (gowersNorm r N a) ^ (2 ^ r - 1) := by
        have : ∀ ε ∈ Finset.univ.erase ε₀, gowersNorm r N (fb ε) = gowersNorm r N a := by
          intro ε hε; simp [fb, Finset.ne_of_mem_erase hε]
        rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp [Fintype.card_fin]
      rw [h0, hrest]
    have hfdiff_bound :
        ‖gowersInner N fdiff‖ ≤
          (2 : ℝ) ^ r * M ^ (2 ^ r - 1) *
            (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
      simp only [gowersInner, hN0, ↓reduceIte, norm_mul]
      have hc : ‖((1 : ℂ) / (N : ℂ) ^ (r + 1))‖ = (1 : ℝ) / (N : ℝ) ^ (r + 1) := by
        simp [norm_pow]
      rw [hc]
      have hterm :
          ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∀ h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ‖∏ ε : Fin r → Bool,
                parityConj (cubeWeight ε) (fdiff ε (n + cubeDot ε (fun j => (h j).1)))‖ ≤
              ‖a n - b n‖ * M ^ (2 ^ r - 1) := by
        intro n _ h
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ε₀), norm_mul, norm_prod]
        have h0 : ‖parityConj (cubeWeight ε₀) (fdiff ε₀ (n + cubeDot ε₀ (fun j => (h j).1)))‖ =
            ‖a n - b n‖ := by
          simp [fdiff, ε₀, cubeWeight_false, parityConj_zero_idx, cubeDot_false]
        rw [h0]
        gcongr
        calc
          ∏ ε ∈ Finset.univ.erase ε₀,
            ‖parityConj (cubeWeight ε) (fdiff ε (n + cubeDot ε (fun j => (h j).1)))‖
            ≤ ∏ _ε ∈ Finset.univ.erase ε₀, M := by
              gcongr with ε hε
              rw [parityConj_norm]
              simp only [fdiff, Finset.ne_of_mem_erase hε, ↓reduceIte]
              exact haM _
          _ = M ^ (2 ^ r - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
              simp [Fintype.card_fin]
      calc
        ((1 : ℝ) / (N : ℝ) ^ (r + 1)) *
          ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ∏ ε : Fin r → Bool,
                parityConj (cubeWeight ε) (fdiff ε (n + cubeDot ε (fun j => (h j).1)))‖
          ≤ ((1 : ℝ) / (N : ℝ) ^ (r + 1)) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∑ h : Fin r → Finset.Ioo (-(N : ℤ)) (N : ℤ),
                  (‖a n - b n‖ * M ^ (2 ^ r - 1)) := by
            gcongr
            exact le_trans (norm_sum_le _ _)
              (Finset.sum_le_sum fun n hn => le_trans (norm_sum_le _ _)
                (Finset.sum_le_sum fun h _ => hterm n hn h))
        _ = ((1 : ℝ) / (N : ℝ) ^ (r + 1)) *
              (((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ^ r * M ^ (2 ^ r - 1) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
            rw [← Finset.mul_sum, ← Finset.sum_mul]
            ring
        _ ≤ ((1 : ℝ) / (N : ℝ) ^ (r + 1)) *
              ((2 * (N : ℝ)) ^ r * M ^ (2 ^ r - 1) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
            gcongr
            exact_mod_cast card_Ioo_neg_nat_le N
        _ = (2 : ℝ) ^ r * M ^ (2 ^ r - 1) *
              (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
            rw [mul_pow, pow_succ]
            field_simp
    rw [gowersNorm_pow_eq_norm_inner hN hr2 ha, hsplit]
    exact le_trans (norm_add_le _ _) (add_le_add hfb_bound hfdiff_bound)

/-- **Lemma 7(b) — Symmetric `L^1`-stability (display (14))**. -/
theorem lemma7b_sym_l1 {r N : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {a b : ℤ → ℂ} (ha : IsSupportedOnIcc N a) (hb : IsSupportedOnIcc N b)
    {M : ℝ} (hM : 0 ≤ M) (haM : ∀ n, ‖a n‖ ≤ M) (hbM : ∀ n, ‖b n‖ ≤ M) :
    (gowersNorm r N (a - b)) ^ (2 ^ r) ≤
      (2 : ℝ) ^ r * (2 * M) ^ (2 ^ r - 1) *
        (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
  have hab : ∀ n, ‖(a - b) n‖ ≤ 2 * M := fun n => by
    calc
      ‖a n - b n‖ ≤ ‖a n‖ + ‖b n‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (haM n) (hbM n)
      _ = 2 * M := by ring
  have h := lemma7b_asym_l1 hN hr (ha.sub hb) IsSupportedOnIcc.zero (by linarith) hab
  rw [gowersNorm_zero, zero_mul, zero_add] at h
  simpa only [Pi.zero_apply, sub_zero, Pi.sub_apply] using h

/-- Scale-down monotonicity (used in Remark 8): normalizing over a larger interval `[1, N₂]`
only decreases the `U^q` norm of a sequence supported on `[1, N₁]`. -/
theorem gowersNorm_scale_down {q N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂)
    {a : ℤ → ℂ} (ha : IsSupportedOnIcc N₁ a) :
    gowersNorm q N₂ a ≤ gowersNorm q N₁ a := by
  have hN₂ : 1 ≤ N₂ := le_trans hN₁ hN
  have hN₁0 : N₁ ≠ 0 := by omega
  have hN₂0 : N₂ ≠ 0 := by omega
  by_cases hq0 : q = 0
  · subst hq0; simp [gowersNorm]
  by_cases hq1 : q = 1
  · subst hq1
    simp only [gowersNorm, hN₁0, hN₂0, Nat.one_ne_zero, or_self, ↓reduceIte]
    have hsum :
        ∑ n ∈ Finset.Icc (1 : ℤ) (N₂ : ℤ), a n = ∑ n ∈ Finset.Icc (1 : ℤ) (N₁ : ℤ), a n := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Int.ofNat_le.mpr hN)) ?_
      intro n _ hn
      simp only [Finset.mem_Icc] at hn
      exact ha n hn
    rw [hsum, norm_mul, norm_mul]
    have h1 : ‖((1 : ℂ) / (N₁ : ℂ))‖ = (1 : ℝ) / (N₁ : ℝ) := by simp
    have h2 : ‖((1 : ℂ) / (N₂ : ℂ))‖ = (1 : ℝ) / (N₂ : ℝ) := by simp
    rw [h1, h2]
    gcongr
  · have hq2 : 2 ≤ q := by omega
    have hpow_le : (gowersNorm q N₂ a) ^ (2 ^ q) ≤ (gowersNorm q N₁ a) ^ (2 ^ q) := by
      rw [gowersNorm_pow_eq_norm_inner hN₂ hq2 (ha.mono hN),
        gowersNorm_pow_eq_norm_inner hN₁ hq2 ha]
      simp only [gowersInner, hN₂0, hN₁0, ↓reduceIte]
      -- Show the raw sums are equal because all terms outside `Icc 1 N₁` or `Ioo (-N₁) N₁` vanish
      have hsum_eq :
          (∑ n ∈ Finset.Icc (1 : ℤ) (N₂ : ℤ),
            ∑ h : Fin q → Finset.Ioo (-(N₂ : ℤ)) (N₂ : ℤ),
              ∏ ε : Fin q → Bool,
                parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))) =
          (∑ n ∈ Finset.Icc (1 : ℤ) (N₁ : ℤ),
            ∑ h : Fin q → Finset.Ioo (-(N₁ : ℤ)) (N₁ : ℤ),
              ∏ ε : Fin q → Bool,
                parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))) := by
        symm
        -- First restrict `n` from `Icc 1 N₂` to `Icc 1 N₁`
        have hstep1 :
            (∑ n ∈ Finset.Icc (1 : ℤ) (N₁ : ℤ),
              ∑ h : Fin q → Finset.Ioo (-(N₂ : ℤ)) (N₂ : ℤ),
                ∏ ε : Fin q → Bool,
                  parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))) =
            (∑ n ∈ Finset.Icc (1 : ℤ) (N₂ : ℤ),
              ∑ h : Fin q → Finset.Ioo (-(N₂ : ℤ)) (N₂ : ℤ),
                ∏ ε : Fin q → Bool,
                  parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))) := by
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Int.ofNat_le.mpr hN)) ?_
          intro n _ hn
          simp only [Finset.mem_Icc] at hn
          refine Finset.sum_eq_zero fun h _ => ?_
          refine Finset.prod_eq_zero (Finset.mem_univ (fun _ : Fin q => false)) ?_
          rw [cubeDot_false, add_zero, ha n hn, parityConj_zero]
        rw [← hstep1]
        refine Finset.sum_congr rfl fun n hn => ?_
        -- Now restrict `h` from `Fin q → Ioo (-N₂) N₂` to `Fin q → Ioo (-N₁) N₁`
        have hsub : Finset.Ioo (-(N₁ : ℤ)) (N₁ : ℤ) ⊆ Finset.Ioo (-(N₂ : ℤ)) (N₂ : ℤ) :=
          Finset.Ioo_subset_Ioo (by omega) (by omega)
        let emb : (Fin q → Finset.Ioo (-(N₁ : ℤ)) (N₁ : ℤ)) →
            (Fin q → Finset.Ioo (-(N₂ : ℤ)) (N₂ : ℤ)) :=
          fun h j => ⟨(h j).1, hsub (h j).2⟩
        have hemb_inj : Function.Injective emb := by
          intro h₁ h₂ heq
          funext j
          apply Subtype.ext
          exact congrArg (fun (x : Finset.Ioo (-(N₂ : ℤ)) (N₂ : ℤ)) => x.1) (congrFun heq j)
        have h1 :
            (∑ h : Fin q → Finset.Ioo (-(N₁ : ℤ)) (N₁ : ℤ),
              ∏ ε : Fin q → Bool,
                parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1)))) =
            ∑ h ∈ Finset.univ.image emb,
              ∏ ε : Fin q → Bool,
                parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j).1))) := by
          rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
        rw [h1]
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro h _ hnot
        have hex : ∃ j : Fin q, (h j).1 ∉ Finset.Ioo (-(N₁ : ℤ)) (N₁ : ℤ) := by
          by_contra hall
          push Not at hall
          apply hnot
          refine Finset.mem_image.mpr ⟨fun j => ⟨(h j).1, hall j⟩, Finset.mem_univ _, ?_⟩
          ext j; rfl
        obtain ⟨j, hj⟩ := hex
        let ej : Fin q → Bool := fun i => decide (i = j)
        refine Finset.prod_eq_zero (Finset.mem_univ ej) ?_
        have hdot : cubeDot ej (fun i => (h i).1) = (h j).1 := by
          unfold cubeDot
          rw [Finset.sum_eq_single j]
          · simp [ej]
          · intro i _ hij; simp [ej, hij]
          · intro hj_abs; exact (hj_abs (Finset.mem_univ j)).elim
        rw [hdot]
        have hout : ¬(1 ≤ n + (h j).1 ∧ n + (h j).1 ≤ (N₁ : ℤ)) := by
          simp only [Finset.mem_Icc] at hn
          simp only [Finset.mem_Ioo] at hj
          omega
        rw [ha _ hout, parityConj_zero]
      rw [hsum_eq, norm_mul, norm_mul]
      have h1 : ‖((1 : ℂ) / (N₁ : ℂ) ^ (q + 1))‖ = (1 : ℝ) / (N₁ : ℝ) ^ (q + 1) := by
        simp [norm_pow]
      have h2 : ‖((1 : ℂ) / (N₂ : ℂ) ^ (q + 1))‖ = (1 : ℝ) / (N₂ : ℝ) ^ (q + 1) := by
        simp [norm_pow]
      rw [h1, h2]
      gcongr
    exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ q ≠ 0) (gowersNorm_nonneg ha) hpow_le

/-! ### Part (c): Van der Corput `r = 1` criterion and Host–Kra `(r-1)`-step nilsequence criterion -/

/-- The finite-interval `r`-fold correlation average appearing in display (15) (`eq:hkcond`). -/
noncomputable def hkCorrAvg (r H N : ℕ) (a : ℤ → ℂ) : ℝ :=
  ((1 : ℝ) / (H : ℝ) ^ r) *
    ∑ h : Fin r → Fin H,
      ‖((1 : ℂ) / (N : ℂ)) *
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          iterSeqMulDiff (fun j => (h j : ℤ)) a n‖

lemma hkCorrAvg_nonneg (r H N : ℕ) (a : ℤ → ℂ) : 0 ≤ hkCorrAvg r H N a := by
  unfold hkCorrAvg
  positivity

lemma hkCorrAvg_le_one {r H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N)
    {a : ℤ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) : hkCorrAvg r H N a ≤ 1 := by
  unfold hkCorrAvg
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hterm : ∀ h : Fin r → Fin H,
      ‖((1 : ℂ) / (N : ℂ)) *
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          iterSeqMulDiff (fun j => (h j : ℤ)) a n‖ ≤ 1 := by
    intro h
    rw [norm_mul]
    have h1 : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
    rw [h1]
    calc
      ((1 : ℝ) / (N : ℝ)) * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          iterSeqMulDiff (fun j => (h j : ℤ)) a n‖
        ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖iterSeqMulDiff (fun j => (h j : ℤ)) a n‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
          gcongr with n _
          unfold iterSeqMulDiff
          rw [norm_prod]
          calc
            ∏ ε : Fin r → Bool, ‖parityConj (cubeWeight ε) (a (n + cubeDot ε (fun j => (h j : ℤ))))‖
              ≤ ∏ _ε : Fin r → Bool, (1 : ℝ) := by
                gcongr with ε _
                rw [parityConj_norm]; exact ha _
            _ = 1 := by simp
      _ = 1 := by simp [hNpos.ne']
  calc
    ((1 : ℝ) / (H : ℝ) ^ r) *
      ∑ h : Fin r → Fin H,
        ‖((1 : ℂ) / (N : ℂ)) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iterSeqMulDiff (fun j => (h j : ℤ)) a n‖
      ≤ ((1 : ℝ) / (H : ℝ) ^ r) * ∑ _h : Fin r → Fin H, (1 : ℝ) := by
        gcongr with h _; exact hterm h
    _ = 1 := by
        simp [Fintype.card_fin]
        field_simp

/-- Shifting a `1`-bounded sum over `[1, N]` by `s ∈ [0, H]` changes the sum by at most `2 * H`. -/
private lemma norm_sum_shift_sub_le {N : ℕ} (s : ℕ) {b : ℤ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + (s : ℤ))) -
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b n)‖ ≤ 2 * (s : ℝ) := by
  have hshift :
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), b (n + (s : ℤ)) =
        ∑ m ∈ Finset.Icc (1 + (s : ℤ)) ((N : ℤ) + (s : ℤ)), b m := by
    refine Finset.sum_bij (fun n _ => n + (s : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n₁ _ n₂ _ h; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact ⟨m - (s : ℤ), by simp only [Finset.mem_Icc]; omega, by omega⟩
  rw [hshift]
  let S₁ := Finset.Icc (1 + (s : ℤ)) ((N : ℤ) + (s : ℤ))
  let S₂ := Finset.Icc (1 : ℤ) (N : ℤ)
  have hdiff :
      (∑ m ∈ S₁, b m) - (∑ m ∈ S₂, b m) =
        (∑ m ∈ S₁ \ S₂, b m) - (∑ m ∈ S₂ \ S₁, b m) := by
    have h1 := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S₁) (s₂ := S₂)) (f := b)
    have h2 := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S₂) (s₂ := S₁)) (f := b)
    rw [Finset.sdiff_inter_self_left] at h1 h2
    rw [Finset.inter_comm] at h2
    linear_combination h1.symm - h2.symm
  rw [hdiff]
  have hcard1 : (S₁ \ S₂).card ≤ s := by
    have hsub : S₁ \ S₂ ⊆ Finset.Icc ((N : ℤ) + 1) ((N : ℤ) + (s : ℤ)) := by
      intro m hm
      simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_Icc] at hm ⊢
      omega
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  have hcard2 : (S₂ \ S₁).card ≤ s := by
    have hsub : S₂ \ S₁ ⊆ Finset.Icc (1 : ℤ) (s : ℤ) := by
      intro m hm
      simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_Icc] at hm ⊢
      omega
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  calc
    ‖(∑ m ∈ S₁ \ S₂, b m) - (∑ m ∈ S₂ \ S₁, b m)‖
      ≤ ‖∑ m ∈ S₁ \ S₂, b m‖ + ‖∑ m ∈ S₂ \ S₁, b m‖ := norm_sub_le _ _
    _ ≤ (∑ m ∈ S₁ \ S₂, ‖b m‖) + (∑ m ∈ S₂ \ S₁, ‖b m‖) :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ _m ∈ S₁ \ S₂, (1 : ℝ)) + (∑ _m ∈ S₂ \ S₁, (1 : ℝ)) :=
        add_le_add (Finset.sum_le_sum fun m _ => hb m) (Finset.sum_le_sum fun m _ => hb m)
    _ = ((S₁ \ S₂).card : ℝ) + ((S₂ \ S₁).card : ℝ) := by simp
    _ ≤ (s : ℝ) + (s : ℝ) := add_le_add (by exact_mod_cast hcard1) (by exact_mod_cast hcard2)
    _ = 2 * (s : ℝ) := by ring

/-- **Lemma 7(c) for `r = 1`** (proved directly via van der Corput's inequality, no external inputs). -/
theorem lemma7c_r1 {a : ℤ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    (hcond : Tendsto (fun H : ℕ => limsup (fun N : ℕ => hkCorrAvg 1 H N a) atTop) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n)
      atTop (nhds 0) := by
  -- Helper: `iterSeqMulDiff (fun _ : Fin 1 => d) a n = seqMulDiff d a n`
  have hiter1 : ∀ (d : ℤ) (n : ℤ),
      iterSeqMulDiff (fun _ : Fin 1 => d) a n = seqMulDiff d a n := by
    intro d n
    unfold iterSeqMulDiff seqMulDiff cubeWeight cubeDot parityConj
    have h1 : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : f 0
      · left; ext i; fin_cases i; exact h0
      · right; ext i; fin_cases i; exact h0
    rw [h1, Finset.prod_pair (by decide)]
    simp
  -- Van der Corput bound for fixed `H ≥ 1` and `N ≥ 1`
  have hvdc : ∀ (H N : ℕ), 1 ≤ H → 1 ≤ N →
      ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖ ≤
        Real.sqrt (2 * (H : ℝ) / (N : ℝ) + 2 * hkCorrAvg 1 H N a) + 2 * (H : ℝ) / (N : ℝ) := by
    intro H N hH hN
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let S : ℤ → ℂ := fun n => ((1 : ℂ) / (H : ℂ)) * ∑ h : Fin H, a (n + (h : ℤ))
    -- Step 1: compare average of `a` with average of `S`
    have hstep1 :
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖ ≤
          ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n‖ +
            2 * (H : ℝ) / (N : ℝ) := by
      have hdiff :
          ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n -
          ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n =
          ((1 : ℂ) / (H : ℂ)) * ∑ h : Fin H,
            (((1 : ℂ) / (N : ℂ)) *
              ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) -
                (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a (n + (h : ℤ))))) := by
        simp only [S]
        rw [← Finset.mul_sum, Finset.sum_comm]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        have hHne : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos.ne'
        have hconst : ∑ _h : Fin H, ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n =
            (H : ℂ) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n := by
          simp
        rw [hconst]
        field_simp
      have hdiff_le :
          ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n -
            ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n‖ ≤
          2 * (H : ℝ) / (N : ℝ) := by
        rw [hdiff, norm_mul]
        have hHc : ‖((1 : ℂ) / (H : ℂ))‖ = (1 : ℝ) / (H : ℝ) := by simp
        rw [hHc]
        calc
          ((1 : ℝ) / (H : ℝ)) *
            ‖∑ h : Fin H,
              ((1 : ℂ) / (N : ℂ)) *
                ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) -
                  (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a (n + (h : ℤ))))‖
            ≤ ((1 : ℝ) / (H : ℝ)) *
                ∑ h : Fin H,
                  ‖((1 : ℂ) / (N : ℂ)) *
                    ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) -
                      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a (n + (h : ℤ))))‖ := by
              gcongr; exact norm_sum_le _ _
          _ ≤ ((1 : ℝ) / (H : ℝ)) * ∑ _h : Fin H, (2 * (H : ℝ) / (N : ℝ)) := by
              gcongr with h _
              rw [norm_mul, norm_sub_rev]
              have hNc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
              rw [hNc]
              calc
                ((1 : ℝ) / (N : ℝ)) *
                  ‖(∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a (n + (h : ℤ))) -
                    (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n)‖
                  ≤ ((1 : ℝ) / (N : ℝ)) * (2 * (h.1 : ℝ)) := by
                    gcongr; exact norm_sum_shift_sub_le h.1 ha
                _ ≤ ((1 : ℝ) / (N : ℝ)) * (2 * (H : ℝ)) := by
                    gcongr; exact_mod_cast h.2.le
                _ = 2 * (H : ℝ) / (N : ℝ) := by ring
          _ = 2 * (H : ℝ) / (N : ℝ) := by
              simp [Fintype.card_fin]
              field_simp
      calc
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖
          = ‖(((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n) +
              (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n -
                ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n)‖ := by ring_nf
        _ ≤ ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n‖ +
              ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n -
                ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n‖ :=
            norm_add_le _ _
        _ ≤ _ := add_le_add le_rfl hdiff_le
    -- Step 2: Cauchy–Schwarz on `S n`
    have hstep2 :
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n‖ ^ 2 ≤
          2 * (H : ℝ) / (N : ℝ) + 2 * hkCorrAvg 1 H N a := by
      have hcs1 :
          ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n‖ ^ 2 ≤
            ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖S n‖ ^ 2 := by
        rw [norm_mul]
        have hNc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
        rw [hNc, mul_pow]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (1 : ℤ) (N : ℤ))
          (fun _ => (1 : ℝ)) (fun n => ‖S n‖)
        simp only [one_mul, one_pow, Finset.sum_const, card_Icc_int_nat, nsmul_eq_mul,
          mul_one] at hcs
        calc
          ((1 : ℝ) / (N : ℝ)) ^ 2 * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n‖ ^ 2
            ≤ ((1 : ℝ) / (N : ℝ)) ^ 2 * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖S n‖) ^ 2 := by
              gcongr; exact norm_sum_le _ _
          _ ≤ ((1 : ℝ) / (N : ℝ)) ^ 2 *
                ((N : ℝ) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖S n‖ ^ 2) := by gcongr
          _ = ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖S n‖ ^ 2 := by
              field_simp
      -- Expand `‖S n‖^2` and swap sums
      have hexp :
          ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖S n‖ ^ 2 =
            (((1 : ℂ) / (H : ℂ) ^ 2) *
              ∑ h : Fin H, ∑ h' : Fin H,
                ((1 : ℂ) / (N : ℂ)) *
                  ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                    a (n + (h : ℤ)) * starRingEnd ℂ (a (n + (h' : ℤ)))).re := by
        have hSn : ∀ n : ℤ,
            ((‖S n‖ ^ 2 : ℝ) : ℂ) =
              ((1 : ℂ) / (H : ℂ) ^ 2) *
                ∑ h : Fin H, ∑ h' : Fin H,
                  a (n + (h : ℤ)) * starRingEnd ℂ (a (n + (h' : ℤ))) := by
          intro n
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          simp only [S, map_mul, map_sum, map_div₀, map_one, Complex.conj_natCast]
          rw [mul_mul_mul_comm, Finset.sum_mul_sum]
          ring
        have htot :
            ((((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖S n‖ ^ 2 : ℝ) : ℂ) =
              ((1 : ℂ) / (H : ℂ) ^ 2) *
                ∑ h : Fin H, ∑ h' : Fin H,
                  ((1 : ℂ) / (N : ℂ)) *
                    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                      a (n + (h : ℤ)) * starRingEnd ℂ (a (n + (h' : ℤ))) := by
          rw [Complex.ofReal_mul, Complex.ofReal_sum]
          simp_rw [hSn]
          have hNcast : ((((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) = (1 : ℂ) / (N : ℂ) := by push_cast; rfl
          rw [hNcast, ← Finset.mul_sum, Finset.sum_comm]
          trans ((1 : ℂ) / (H : ℂ) ^ 2) *
            ∑ h : Fin H,
              ((1 : ℂ) / (N : ℂ)) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  ∑ h' : Fin H, a (n + (h : ℤ)) * starRingEnd ℂ (a (n + (h' : ℤ)))
          · rw [← Finset.mul_sum]; ring
          · congr 1
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
        rw [← Complex.ofReal_re (((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖S n‖ ^ 2),
          htot]
      -- Bound each `(h, h')` pair by shifting to `d = |h - h'|`
      let corr : Fin H → ℝ := fun d =>
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a n‖
      have hpair : ∀ h h' : Fin H,
          ‖((1 : ℂ) / (N : ℂ)) *
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              a (n + (h : ℤ)) * starRingEnd ℂ (a (n + (h' : ℤ)))‖ ≤
            2 * (H : ℝ) / (N : ℝ) +
              (if h.1 ≤ h'.1 then corr ⟨h'.1 - h.1, by omega⟩ else corr ⟨h.1 - h'.1, by omega⟩) := by
        intro h h'
        by_cases hle : h.1 ≤ h'.1
        · simp only [hle, ↓reduceIte]
          let d : Fin H := ⟨h'.1 - h.1, by omega⟩
          have hb : ∀ n, ‖seqMulDiff (d : ℤ) a n‖ ≤ 1 := fun n => by
            unfold seqMulDiff
            rw [norm_mul, Complex.norm_conj]
            calc ‖a n‖ * ‖a (n + (d : ℤ))‖ ≤ 1 * 1 := mul_le_mul (ha _) (ha _) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have harg : ∀ n : ℤ,
              a (n + (h : ℤ)) * starRingEnd ℂ (a (n + (h' : ℤ))) =
                seqMulDiff (d : ℤ) a (n + (h : ℤ)) := by
            intro n
            unfold seqMulDiff
            have hzd : (h' : ℤ) = (h : ℤ) + (d : ℤ) := by
              change (h'.1 : ℤ) = (h.1 : ℤ) + ((h'.1 - h.1 : ℕ) : ℤ)
              omega
            rw [hzd, add_assoc]
          simp_rw [harg]
          have hshift := norm_sum_shift_sub_le (N := N) h.1 hb
          have hNc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
          calc
            ‖((1 : ℂ) / (N : ℂ)) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a (n + (h : ℤ))‖
              = ‖((1 : ℂ) / (N : ℂ)) *
                  ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a (n + (h : ℤ))) -
                    (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a n)) +
                  ((1 : ℂ) / (N : ℂ)) *
                    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a n‖ := by
                congr 1; ring
            _ ≤ ‖((1 : ℂ) / (N : ℂ)) *
                  ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a (n + (h : ℤ))) -
                    (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a n))‖ + corr d :=
                norm_add_le _ _
            _ ≤ 2 * (H : ℝ) / (N : ℝ) + corr d := by
                gcongr
                rw [norm_mul, hNc]
                calc
                  ((1 : ℝ) / (N : ℝ)) *
                    ‖(∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a (n + (h : ℤ))) -
                      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a n)‖
                    ≤ ((1 : ℝ) / (N : ℝ)) * (2 * (h.1 : ℝ)) := by gcongr
                  _ ≤ ((1 : ℝ) / (N : ℝ)) * (2 * (H : ℝ)) := by gcongr; exact_mod_cast h.2.le
                  _ = 2 * (H : ℝ) / (N : ℝ) := by ring
        · simp only [hle, ↓reduceIte]
          let d : Fin H := ⟨h.1 - h'.1, by omega⟩
          -- Use conjugation to swap `h` and `h'`
          have hconj :
              ‖((1 : ℂ) / (N : ℂ)) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  a (n + (h : ℤ)) * starRingEnd ℂ (a (n + (h' : ℤ)))‖ =
              ‖((1 : ℂ) / (N : ℂ)) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  a (n + (h' : ℤ)) * starRingEnd ℂ (a (n + (h : ℤ)))‖ := by
            rw [← Complex.norm_conj]
            congr 1
            simp [map_mul, map_sum, mul_comm]
          rw [hconj]
          have hb : ∀ n, ‖seqMulDiff (d : ℤ) a n‖ ≤ 1 := fun n => by
            unfold seqMulDiff
            rw [norm_mul, Complex.norm_conj]
            calc ‖a n‖ * ‖a (n + (d : ℤ))‖ ≤ 1 * 1 := mul_le_mul (ha _) (ha _) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have harg : ∀ n : ℤ,
              a (n + (h' : ℤ)) * starRingEnd ℂ (a (n + (h : ℤ))) =
                seqMulDiff (d : ℤ) a (n + (h' : ℤ)) := by
            intro n
            unfold seqMulDiff
            have hzd : (h : ℤ) = (h' : ℤ) + (d : ℤ) := by
              change (h.1 : ℤ) = (h'.1 : ℤ) + ((h.1 - h'.1 : ℕ) : ℤ)
              omega
            rw [hzd, add_assoc]
          simp_rw [harg]
          have hshift := norm_sum_shift_sub_le (N := N) h'.1 hb
          have hNc : ‖((1 : ℂ) / (N : ℂ))‖ = (1 : ℝ) / (N : ℝ) := by simp
          calc
            ‖((1 : ℂ) / (N : ℂ)) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a (n + (h' : ℤ))‖
              = ‖((1 : ℂ) / (N : ℂ)) *
                  ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a (n + (h' : ℤ))) -
                    (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a n)) +
                  ((1 : ℂ) / (N : ℂ)) *
                    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a n‖ := by
                congr 1; ring
            _ ≤ ‖((1 : ℂ) / (N : ℂ)) *
                  ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a (n + (h' : ℤ))) -
                    (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a n))‖ + corr d :=
                norm_add_le _ _
            _ ≤ 2 * (H : ℝ) / (N : ℝ) + corr d := by
                gcongr
                rw [norm_mul, hNc]
                calc
                  ((1 : ℝ) / (N : ℝ)) *
                    ‖(∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a (n + (h' : ℤ))) -
                      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), seqMulDiff (d : ℤ) a n)‖
                    ≤ ((1 : ℝ) / (N : ℝ)) * (2 * (h'.1 : ℝ)) := by gcongr
                  _ ≤ ((1 : ℝ) / (N : ℝ)) * (2 * (H : ℝ)) := by gcongr; exact_mod_cast h'.2.le
                  _ = 2 * (H : ℝ) / (N : ℝ) := by ring
      -- Bound sum over `h'` for fixed `h` by `2 * ∑ d : Fin H, corr d`
      have hinner : ∀ h : Fin H,
          (∑ h' : Fin H,
            if h.1 ≤ h'.1 then corr ⟨h'.1 - h.1, by omega⟩ else corr ⟨h.1 - h'.1, by omega⟩) ≤
          2 * ∑ d : Fin H, corr d := by
        intro h
        classical
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h' : Fin H => h.1 ≤ h'.1)]
        have hpart1 :
            (∑ h' ∈ Finset.univ.filter (fun h' : Fin H => h.1 ≤ h'.1),
              if h.1 ≤ h'.1 then corr ⟨h'.1 - h.1, by omega⟩ else corr ⟨h.1 - h'.1, by omega⟩) ≤
            ∑ d : Fin H, corr d := by
          let S₁ := Finset.univ.filter (fun h' : Fin H => h.1 ≤ h'.1)
          let f₁ : Fin H → Fin H := fun h' => ⟨h'.1 - h.1, by omega⟩
          have hrew :
              (∑ h' ∈ S₁,
                if h.1 ≤ h'.1 then corr ⟨h'.1 - h.1, by omega⟩ else corr ⟨h.1 - h'.1, by omega⟩) =
              ∑ h' ∈ S₁, corr (f₁ h') := by
            refine Finset.sum_congr rfl fun h' hh' => ?_
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hh'
            simp [f₁, hh']
          rw [hrew]
          have hinj : Set.InjOn f₁ (S₁ : Set (Fin H)) := by
            intro x hx y hy hxy
            simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            have hval : x.1 - h.1 = y.1 - h.1 := congrArg Fin.val hxy
            ext; omega
          rw [← Finset.sum_image hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun d _ _ => norm_nonneg _)
        have hpart2 :
            (∑ h' ∈ Finset.univ.filter (fun h' : Fin H => ¬ h.1 ≤ h'.1),
              if h.1 ≤ h'.1 then corr ⟨h'.1 - h.1, by omega⟩ else corr ⟨h.1 - h'.1, by omega⟩) ≤
            ∑ d : Fin H, corr d := by
          let S₂ := Finset.univ.filter (fun h' : Fin H => ¬ h.1 ≤ h'.1)
          let f₂ : Fin H → Fin H := fun h' => ⟨h.1 - h'.1, by omega⟩
          have hrew :
              (∑ h' ∈ S₂,
                if h.1 ≤ h'.1 then corr ⟨h'.1 - h.1, by omega⟩ else corr ⟨h.1 - h'.1, by omega⟩) =
              ∑ h' ∈ S₂, corr (f₂ h') := by
            refine Finset.sum_congr rfl fun h' hh' => ?_
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hh'
            simp [f₂, hh']
          rw [hrew]
          have hinj : Set.InjOn f₂ (S₂ : Set (Fin H)) := by
            intro x hx y hy hxy
            simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            have hval : h.1 - x.1 = h.1 - y.1 := congrArg Fin.val hxy
            ext; omega
          rw [← Finset.sum_image hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun d _ _ => norm_nonneg _)
        linarith
      -- Combine everything
      have hcorr_eq : ((1 : ℝ) / (H : ℝ)) * ∑ d : Fin H, corr d = hkCorrAvg 1 H N a := by
        unfold hkCorrAvg
        simp only [pow_one]
        congr 1
        let e1 : Fin H ≃ (Fin 1 → Fin H) :=
          { toFun := fun d _ => d
            invFun := fun f => f 0
            left_inv := fun _ => rfl
            right_inv := fun f => by ext i; fin_cases i; rfl }
        refine Fintype.sum_equiv e1 _ _ (fun d => ?_)
        simp only [corr, e1, Equiv.coe_fn_mk]
        congr 2
        refine Finset.sum_congr rfl fun n _ => ?_
        exact (hiter1 (d : ℤ) n).symm
      calc
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n‖ ^ 2
          ≤ ((1 : ℝ) / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖S n‖ ^ 2 := hcs1
        _ = (((1 : ℂ) / (H : ℂ) ^ 2) *
              ∑ h : Fin H, ∑ h' : Fin H,
                ((1 : ℂ) / (N : ℂ)) *
                  ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                    a (n + (h : ℤ)) * starRingEnd ℂ (a (n + (h' : ℤ)))).re := hexp
        _ ≤ ‖((1 : ℂ) / (H : ℂ) ^ 2) *
              ∑ h : Fin H, ∑ h' : Fin H,
                ((1 : ℂ) / (N : ℂ)) *
                  ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                    a (n + (h : ℤ)) * starRingEnd ℂ (a (n + (h' : ℤ)))‖ :=
            Complex.re_le_norm _
        _ ≤ ((1 : ℝ) / (H : ℝ) ^ 2) *
              ∑ h : Fin H, ∑ h' : Fin H,
                ‖((1 : ℂ) / (N : ℂ)) *
                  ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                    a (n + (h : ℤ)) * starRingEnd ℂ (a (n + (h' : ℤ)))‖ := by
            rw [norm_mul]
            have : ‖((1 : ℂ) / (H : ℂ) ^ 2)‖ = (1 : ℝ) / (H : ℝ) ^ 2 := by
              simp [norm_pow]
            rw [this]
            gcongr
            exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h _ => norm_sum_le _ _)
        _ ≤ ((1 : ℝ) / (H : ℝ) ^ 2) *
              ∑ h : Fin H, ∑ h' : Fin H,
                (2 * (H : ℝ) / (N : ℝ) +
                  (if h.1 ≤ h'.1 then corr ⟨h'.1 - h.1, by omega⟩
                   else corr ⟨h.1 - h'.1, by omega⟩)) := by
            gcongr with h _ h' _
            exact hpair h h'
        _ ≤ ((1 : ℝ) / (H : ℝ) ^ 2) *
              ∑ _h : Fin H, ((H : ℝ) * (2 * (H : ℝ) / (N : ℝ)) + 2 * ∑ d : Fin H, corr d) := by
            gcongr with h _
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact add_le_add le_rfl (hinner h)
        _ = 2 * (H : ℝ) / (N : ℝ) + 2 * (((1 : ℝ) / (H : ℝ)) * ∑ d : Fin H, corr d) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
        _ = 2 * (H : ℝ) / (N : ℝ) + 2 * hkCorrAvg 1 H N a := by rw [hcorr_eq]
    have hsqrt :
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), S n‖ ≤
          Real.sqrt (2 * (H : ℝ) / (N : ℝ) + 2 * hkCorrAvg 1 H N a) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hstep2
    exact le_trans hstep1 (add_le_add hsqrt le_rfl)
  -- Conclude convergence to `0` from `hvdc` and `hcond`
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `H ≥ 1` so that `limsup_N hkCorrAvg 1 H N a < (ε / 2)^2 / 4`
  have hδ : (0 : ℝ) < (ε / 2) ^ 2 / 4 := by positivity
  rw [Metric.tendsto_atTop] at hcond
  obtain ⟨H₀, hH₀⟩ := hcond ((ε / 2) ^ 2 / 4) hδ
  let H := max H₀ 1
  have hH1 : 1 ≤ H := le_max_right _ _
  have hH_limsup : limsup (fun N : ℕ => hkCorrAvg 1 H N a) atTop < (ε / 2) ^ 2 / 4 := by
    have := hH₀ H (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hbd_above : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => hkCorrAvg 1 H N a) :=
    ⟨1, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun N hN => hkCorrAvg_le_one hH1 hN ha⟩)⟩
  have hev_corr : ∀ᶠ N in atTop, hkCorrAvg 1 H N a < (ε / 2) ^ 2 / 4 :=
    Filter.eventually_lt_of_limsup_lt hH_limsup hbd_above
  rw [Filter.eventually_atTop] at hev_corr
  obtain ⟨N₁, hN₁⟩ := hev_corr
  -- Choose `N₂` large enough that `2 * H / N < min (ε / 2) ((ε / 2)^2 / 2)`
  let η := min (ε / 2) ((ε / 2) ^ 2 / 2)
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (H : ℝ) / η)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_geN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_geN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have h2HN : 2 * (H : ℝ) / (N : ℝ) < η := by
    have hgt : 2 * (H : ℝ) / η < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hN_geN2)
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hη).mp hgt
    linarith
  have h2HN_1 : 2 * (H : ℝ) / (N : ℝ) < ε / 2 := lt_of_lt_of_le h2HN (min_le_left _ _)
  have h2HN_2 : 2 * (H : ℝ) / (N : ℝ) < (ε / 2) ^ 2 / 2 := lt_of_lt_of_le h2HN (min_le_right _ _)
  have hcorr : hkCorrAvg 1 H N a < (ε / 2) ^ 2 / 4 := hN₁ N hN_geN1
  rw [dist_zero_right]
  calc
    ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖
      ≤ Real.sqrt (2 * (H : ℝ) / (N : ℝ) + 2 * hkCorrAvg 1 H N a) + 2 * (H : ℝ) / (N : ℝ) :=
        hvdc H N hH1 hN_ge1
    _ < Real.sqrt ((ε / 2) ^ 2) + ε / 2 := by
        apply add_lt_add _ h2HN_1
        apply Real.sqrt_lt_sqrt (by linarith [hkCorrAvg_nonneg 1 H N a, show (0 : ℝ) ≤ 2 * (H : ℝ) / (N : ℝ) by positivity])
        linarith
    _ = ε := by
        rw [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ ε / 2)]
        ring

/-- **Lemma 7(c) for `r ≥ 2`**: Host–Kra local criterion implies orthogonality to every
`(r - 1)`-step nilsequence. -/
theorem lemma7c_nilsequence (hHK : HostKraLocalCriterion) {r : ℕ} (hr : 2 ≤ r)
    {a : ℤ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    (hcond : Tendsto (fun H : ℕ => limsup (fun N : ℕ => hkCorrAvg r H N a) atTop) atTop (nhds 0))
    {w : ℤ → ℂ} (hw : IsStepNilsequence (r - 1) w) :
    Tendsto (fun N : ℕ => ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * a n)
      atTop (nhds 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨η, hη, hbad⟩ := hnot
  -- Build a strictly increasing sequence `N₀ : ℕ → ℕ` with `N₀ j ≥ 1` and average `≥ η`
  have hex : ∀ m : ℕ, ∃ N : ℕ, m < N ∧
      η ≤ ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * a n‖ := by
    intro m
    obtain ⟨N, hNm, hNbad⟩ := hbad (m + 1)
    refine ⟨N, by omega, ?_⟩
    simpa [dist_zero_right] using hNbad
  choose next hnext_gt hnext_bad using hex
  let N₀ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next prev)
  have hN₀_mono : StrictMono N₀ :=
    strictMono_nat_of_lt_succ fun j => hnext_gt (N₀ j)
  have hN₀_ge1 : ∀ j, 1 ≤ N₀ j := fun j => by
    cases j with
    | zero => exact hnext_gt 0
    | succ k => exact Nat.one_le_of_lt (hnext_gt (N₀ k))
  have hN₀_bad : ∀ j,
      η ≤ ‖((1 : ℂ) / (Nat.cast (N₀ j) : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (Nat.cast (N₀ j)), w n * a n‖ := by
    intro j
    cases j with
    | zero => exact hnext_bad 0
    | succ k => exact hnext_bad (N₀ k)
  -- Diagonal extraction via sequential compactness of `(Fin r → ℤ) → closedBall 0 1`
  let F : ℕ → (Fin r → ℤ) → ℂ := fun j h =>
    ((1 : ℂ) / (Nat.cast (N₀ j) : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (Nat.cast (N₀ j)), iterSeqMulDiff h a n
  have hF_mem : ∀ j, F j ∈ Set.pi Set.univ (fun _ : Fin r → ℤ => Metric.closedBall (0 : ℂ) 1) := by
    intro j h _
    simp only [Metric.mem_closedBall, dist_zero_right, F]
    have hNpos : (0 : ℝ) < (Nat.cast (N₀ j) : ℝ) := by exact_mod_cast hN₀_ge1 j
    rw [norm_mul]
    have hc : ‖((1 : ℂ) / (Nat.cast (N₀ j) : ℂ))‖ = (1 : ℝ) / (Nat.cast (N₀ j) : ℝ) := by simp
    rw [hc]
    calc
      ((1 : ℝ) / (Nat.cast (N₀ j) : ℝ)) *
        ‖∑ n ∈ Finset.Icc (1 : ℤ) (Nat.cast (N₀ j)), iterSeqMulDiff h a n‖
        ≤ ((1 : ℝ) / (Nat.cast (N₀ j) : ℝ)) *
            ∑ n ∈ Finset.Icc (1 : ℤ) (Nat.cast (N₀ j)), ‖iterSeqMulDiff h a n‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ((1 : ℝ) / (Nat.cast (N₀ j) : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℤ) (Nat.cast (N₀ j)), (1 : ℝ) := by
          gcongr with n _
          unfold iterSeqMulDiff
          rw [norm_prod]
          calc
            ∏ ε : Fin r → Bool, ‖parityConj (cubeWeight ε) (a (n + cubeDot ε h))‖
              ≤ ∏ _ε : Fin r → Bool, (1 : ℝ) := by
                gcongr with ε _
                rw [parityConj_norm]; exact ha _
            _ = 1 := by simp
      _ = 1 := by simp [hNpos.ne']
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin r → ℤ => Metric.closedBall (0 : ℂ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  obtain ⟨c, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hF_mem
  let Nseq : ℕ → ℕ := N₀ ∘ φ
  have hNseq_mono : StrictMono Nseq := hN₀_mono.comp hφ_mono
  have hNseq_ge1 : ∀ j, 1 ≤ Nseq j := fun j => hN₀_ge1 (φ j)
  have hP : HasPropertyP r Nseq a c := by
    refine ⟨hNseq_mono, hNseq_ge1, fun h => ?_⟩
    exact (tendsto_pi_nhds.mp hφ_lim) h
  -- Apply Host–Kra local criterion
  obtain ⟨L, hL0, hL_lim, hL_nil⟩ := hHK r hr a ha Nseq c hP
  -- Show `L = 0` using `hcond`
  have hL_le : ∀ H : ℕ, 1 ≤ H →
      ‖((1 : ℂ) / (H : ℂ) ^ r) * ∑ h : Fin r → Fin H, c (fun j => (h j : ℤ))‖ ≤
        limsup (fun N : ℕ => hkCorrAvg r H N a) atTop := by
    intro H hH
    have hlim_sub :
        Tendsto (fun j : ℕ => hkCorrAvg r H (Nseq j) a) atTop
          (nhds (((1 : ℝ) / (H : ℝ) ^ r) *
            ∑ h : Fin r → Fin H, ‖c (fun j => (h j : ℤ))‖)) := by
      unfold hkCorrAvg
      apply Tendsto.const_mul
      classical
      have hsum_lim : ∀ (S : Finset (Fin r → Fin H)),
          Tendsto (fun j : ℕ => ∑ h ∈ S,
            ‖((1 : ℂ) / (Nat.cast (Nseq j) : ℂ)) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (Nat.cast (Nseq j)),
                iterSeqMulDiff (fun i => (h i : ℤ)) a n‖)
            atTop (nhds (∑ h ∈ S, ‖c (fun i => (h i : ℤ))‖)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert h₀ S hnot ih =>
          simp_rw [Finset.sum_insert hnot]
          exact ((tendsto_pi_nhds.mp hφ_lim) (fun i => (h₀ i : ℤ))).norm.add ih
      exact hsum_lim Finset.univ
    have hlim_le_limsup :
        ((1 : ℝ) / (H : ℝ) ^ r) * ∑ h : Fin r → Fin H, ‖c (fun j => (h j : ℤ))‖ ≤
          limsup (fun N : ℕ => hkCorrAvg r H N a) atTop := by
      have hbd_above : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => hkCorrAvg r H N a) := by
        refine ⟨1, ?_⟩
        rw [Filter.eventually_map, Filter.eventually_atTop]
        exact ⟨1, fun N hN => hkCorrAvg_le_one hH hN ha⟩
      -- If `y > limsup g atTop`, eventually `g N < y`, contradicting `g (Nseq j) → y`
      by_contra hgt
      push Not at hgt
      let y := ((1 : ℝ) / (H : ℝ) ^ r) * ∑ h : Fin r → Fin H, ‖c (fun j => (h j : ℤ))‖
      let z := (y + limsup (fun N : ℕ => hkCorrAvg r H N a) atTop) / 2
      have hz1 : limsup (fun N : ℕ => hkCorrAvg r H N a) atTop < z := by dsimp [z]; linarith
      have hz2 : z < y := by dsimp [z]; linarith
      have hev1 : ∀ᶠ N in atTop, hkCorrAvg r H N a < z :=
        Filter.eventually_lt_of_limsup_lt hz1 hbd_above
      have hev2 : ∀ᶠ j in atTop, hkCorrAvg r H (Nseq j) a < z :=
        hNseq_mono.tendsto_atTop.eventually hev1
      have hev3 : ∀ᶠ j in atTop, z < hkCorrAvg r H (Nseq j) a :=
        hlim_sub.eventually (Ioi_mem_nhds hz2)
      obtain ⟨j, hj1, hj2⟩ := (hev2.and hev3).exists
      linarith
    calc
      ‖((1 : ℂ) / (H : ℂ) ^ r) * ∑ h : Fin r → Fin H, c (fun j => (h j : ℤ))‖
        ≤ ((1 : ℝ) / (H : ℝ) ^ r) * ∑ h : Fin r → Fin H, ‖c (fun j => (h j : ℤ))‖ := by
          rw [norm_mul]
          have : ‖((1 : ℂ) / (H : ℂ) ^ r)‖ = (1 : ℝ) / (H : ℝ) ^ r := by
            simp [norm_pow]
          rw [this]
          gcongr
          exact norm_sum_le _ _
      _ ≤ limsup (fun N : ℕ => hkCorrAvg r H N a) atTop := hlim_le_limsup
  have hL_eq0 : L = 0 := by
    have hnorm_lim :
        Tendsto (fun H : ℕ =>
          ‖((1 : ℂ) / (H : ℂ) ^ r) * ∑ h : Fin r → Fin H, c (fun j => (h j : ℤ))‖)
          atTop (nhds L) := by
      have := hL_lim.norm
      simpa [Complex.norm_real, Real.norm_of_nonneg hL0] using this
    have hle0 : L ≤ 0 :=
      le_of_tendsto_of_tendsto hnorm_lim hcond
        (Filter.eventually_atTop.mpr ⟨1, fun H hH => hL_le H hH⟩)
    linarith
  -- Apply `hL_nil` with `δ = η / 2` to contradict `hN₀_bad`
  obtain ⟨C, _, hC_ev⟩ := hL_nil w hw (η / 2) (by linarith)
  rw [hL_eq0, Real.zero_rpow (by positivity : ((1 : ℝ) / (2 ^ r : ℝ)) ≠ 0), mul_zero, zero_add] at hC_ev
  obtain ⟨j, hj⟩ := hC_ev.exists
  have hbad_j := hN₀_bad (φ j)
  have hcomm :
      ((1 : ℂ) / (Nat.cast (Nseq j) : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (Nat.cast (Nseq j)), a n * w n =
      ((1 : ℂ) / (Nat.cast (Nseq j) : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (Nat.cast (Nseq j)), w n * a n := by
    congr 1; refine Finset.sum_congr rfl fun n _ => mul_comm _ _
  rw [hcomm] at hj
  change η ≤ ‖((1 : ℂ) / (Nat.cast (Nseq j) : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (Nat.cast (Nseq j)), w n * a n‖ at hbad_j
  linarith

end BoxGowers
