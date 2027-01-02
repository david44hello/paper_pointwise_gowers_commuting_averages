/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# BoxGowers.Proofs.Lemma11_Collision — Cube-vertex separation count

Proves Lemma 11 (`lem:collision`) of the paper:
for `m ≥ 1`, `r ≥ 1`, nonzero vectors `w : Fin m → Fin r → ℤ`, and `N ≥ 2`,
the bad collision set `badCollisionSet w N` has cardinality at most `6^{m+1} N^{m - 1/2}`.
-/

@[expose] public section

open scoped BigOperators

namespace BoxGowers

private def diffSign {m : ℕ} (ε ε' : Fin m → Bool) : Fin m → ℤ :=
  fun j => (if ε j then (1 : ℤ) else 0) - (if ε' j then (1 : ℤ) else 0)

private lemma diffSign_mem_range {m : ℕ} (ε ε' : Fin m → Bool) (j : Fin m) :
    diffSign ε ε' j ∈ ({-1, 0, 1} : Finset ℤ) := by
  dsimp only [diffSign]
  cases ε j <;> cases ε' j <;> decide

private lemma diffSign_ne_zero {m : ℕ} {ε ε' : Fin m → Bool} (hne : ε ≠ ε') :
    diffSign ε ε' ≠ 0 := by
  intro h
  apply hne
  ext j
  have hj := congrFun h j
  dsimp only [diffSign, Pi.zero_apply] at hj
  cases h1 : ε j <;> cases h2 : ε' j <;> simp [h1, h2] at hj ⊢

private lemma cubeVertexVec_sub_eq_diffSign {m r : ℕ}
    (w : Fin m → Fin r → ℤ) (n : Fin m → ℤ) (ε ε' : Fin m → Bool) (c : Fin r) :
    cubeVertexVec w n ε c - cubeVertexVec w n ε' c =
      ∑ j : Fin m, diffSign ε ε' j * n j * w j c := by
  simp only [cubeVertexVec, ← Finset.sum_sub_distrib, diffSign]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases ε j <;> cases ε' j <;> simp

private lemma card_Ioo_neg_self (N : ℕ) :
    (Finset.Ioo (-(N : ℤ)) (N : ℤ)).card ≤ 2 * N := by
  rw [Int.card_Ioo]
  omega

private lemma card_Icc_neg_self (K : ℕ) :
    (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
  rw [Int.card_Icc]
  omega

private lemma card_collision_fiber {m r : ℕ}
    (w : Fin m → Fin r → ℤ) (hw : ∀ j : Fin m, w j ≠ 0)
    (N : ℕ) (hN : 2 ≤ N)
    (η : Fin m → ℤ) (hη0 : η ≠ 0) :
    let box : Finset (Fin m → ℤ) :=
      Fintype.piFinset (fun _ : Fin m => Finset.Ioo (-(N : ℤ)) (N : ℤ))
    let S : Finset (Fin m → ℤ) :=
      box.filter (fun n =>
        ((vecSupNorm (fun c => ∑ j : Fin m, η j * n j * w j c) : ℝ) < Real.sqrt (N : ℝ)))
    (S.card : ℝ) ≤ (2 * (N : ℝ)) ^ (m - 1) * (3 * Real.sqrt (N : ℝ)) := by
  intro box S
  have hex_j : ∃ j₀ : Fin m, η j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hη0 (funext h)
  rcases hex_j with ⟨j₀, hj₀⟩
  have hex_c : ∃ c₀ : Fin r, w j₀ c₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hw j₀ (funext h)
  rcases hex_c with ⟨c₀, hc₀⟩
  let a : ℤ := η j₀ * w j₀ c₀
  have ha : a ≠ 0 := mul_ne_zero hj₀ hc₀
  let proj : (Fin m → ℤ) → ({j : Fin m // j ≠ j₀} → ℤ) := fun n j => n j.1
  let box' : Finset ({j : Fin m // j ≠ j₀} → ℤ) :=
    Fintype.piFinset (fun _ => Finset.Ioo (-(N : ℤ)) (N : ℤ))
  have hproj_maps : ∀ n ∈ S, proj n ∈ box' := by
    intro n hn
    have hn_box : n ∈ box := (Finset.mem_filter.mp hn).1
    simp only [box, box', Fintype.mem_piFinset] at hn_box ⊢
    intro j
    exact hn_box j.1
  let K : ℕ := Nat.floor (Real.sqrt (N : ℝ))
  have hfiber : ∀ y ∈ box', (S.filter (fun n => proj n = y)).card ≤ 2 * K + 1 := by
    intro y _
    let b : ℤ := ∑ j ∈ Finset.univ.erase j₀,
      η j * (if h : j = j₀ then 0 else y ⟨j, h⟩) * w j c₀
    let f : (Fin m → ℤ) → ℤ := fun n => a * n j₀ + b
    have hmaps : Set.MapsTo f (S.filter (fun n => proj n = y) : Set (Fin m → ℤ))
        (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ) := by
      intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hnS, hny⟩
      have hlt : (vecSupNorm (fun c => ∑ j : Fin m, η j * n j * w j c) : ℝ) <
          Real.sqrt (N : ℝ) := (Finset.mem_filter.mp hnS).2
      have hsum_eq : ∑ j : Fin m, η j * n j * w j c₀ = f n := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have h1 : η j₀ * n j₀ * w j₀ c₀ = a * n j₀ := by simp only [a]; ring
        have h2 : ∑ j ∈ Finset.univ.erase j₀, η j * n j * w j c₀ = b := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          have hnj : n j = y ⟨j, hne⟩ := by
            simpa only [proj] using congrFun hny ⟨j, hne⟩
          simp [hne, hnj]
        rw [h1, h2]
      have hle_sup : (f n).natAbs ≤ vecSupNorm (fun c => ∑ j : Fin m, η j * n j * w j c) := by
        rw [← hsum_eq]
        exact Finset.le_sup (f := fun c : Fin r => (∑ j : Fin m, η j * n j * w j c).natAbs)
          (Finset.mem_univ c₀)
      have hle_sqrt : ((f n).natAbs : ℝ) ≤ Real.sqrt (N : ℝ) :=
        le_trans (by exact_mod_cast hle_sup) hlt.le
      have hle_K : (f n).natAbs ≤ K := Nat.le_floor hle_sqrt
      rw [Finset.mem_Icc]
      omega
    have hinj : Set.InjOn f (S.filter (fun n => proj n = y) : Set (Fin m → ℤ)) := by
      intro n₁ hn₁ n₂ hn₂ hfeq
      simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      have hnj₀ : n₁ j₀ = n₂ j₀ := by
        dsimp only [f] at hfeq
        exact mul_left_cancel₀ ha (add_right_cancel hfeq)
      ext j
      by_cases hj : j = j₀
      · subst hj; exact hnj₀
      · have h1 : n₁ j = y ⟨j, hj⟩ := by simpa only [proj] using congrFun hn₁.2 ⟨j, hj⟩
        have h2 : n₂ j = y ⟨j, hj⟩ := by simpa only [proj] using congrFun hn₂.2 ⟨j, hj⟩
        rw [h1, h2]
    calc
      (S.filter (fun n => proj n = y)).card
          ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = 2 * K + 1 := card_Icc_neg_self K
  have hS_nat : S.card ≤ box'.card * (2 * K + 1) := by
    calc
      S.card = ∑ _n ∈ S, 1 := by simp
      _ = ∑ y ∈ box', ∑ _n ∈ S.filter (fun n => proj n = y), 1 :=
            (Finset.sum_fiberwise_of_maps_to hproj_maps _).symm
      _ = ∑ y ∈ box', (S.filter (fun n => proj n = y)).card := by simp
      _ ≤ ∑ _y ∈ box', (2 * K + 1) := Finset.sum_le_sum hfiber
      _ = box'.card * (2 * K + 1) := by simp
  have hcard_sub : Fintype.card {j : Fin m // j ≠ j₀} = m - 1 := by
    simp [Fintype.card_subtype_compl]
  have hbox'_nat : box'.card ≤ (2 * N) ^ (m - 1) := by
    dsimp only [box']
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_sub]
    exact Nat.pow_le_pow_left (card_Ioo_neg_self N) (m - 1)
  have hK_real : (2 * K + 1 : ℝ) ≤ 3 * Real.sqrt (N : ℝ) := by
    have hfl : (K : ℝ) ≤ Real.sqrt (N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
    linarith
  have hS_real : (S.card : ℝ) ≤ (box'.card : ℝ) * (2 * (K : ℝ) + 1) := by
    exact_mod_cast hS_nat
  have hbox'_real : (box'.card : ℝ) ≤ (2 * (N : ℝ)) ^ (m - 1) := by
    exact_mod_cast hbox'_nat
  have hbox'_nn : 0 ≤ (2 * (N : ℝ)) ^ (m - 1) := by positivity
  calc
    (S.card : ℝ) ≤ (box'.card : ℝ) * (2 * (K : ℝ) + 1) := hS_real
    _ ≤ (2 * (N : ℝ)) ^ (m - 1) * (3 * Real.sqrt (N : ℝ)) :=
          mul_le_mul hbox'_real hK_real (by positivity) hbox'_nn

/-- **Lemma 11 (`lem:collision`)**:
for `m ≥ 1`, `r ≥ 1`, nonzero vectors `w : Fin m → Fin r → ℤ`, and `N ≥ 2`,
the bad collision set `badCollisionSet w N` satisfies
`|(badCollisionSet w N)| ≤ 6^{m+1} N^{m - 1/2}`. -/
theorem lemma11_collision_count {m r : ℕ} (hm : 1 ≤ m) (_hr : 1 ≤ r)
    (w : Fin m → Fin r → ℤ) (hw : ∀ j : Fin m, w j ≠ 0)
    (N : ℕ) (hN : 2 ≤ N) :
    ((badCollisionSet w N).card : ℝ) ≤ (6 : ℝ) ^ (m + 1) * (N : ℝ) ^ ((m : ℝ) - 1 / 2) := by
  classical
  let box : Finset (Fin m → ℤ) :=
    Fintype.piFinset (fun _ : Fin m => Finset.Ioo (-(N : ℤ)) (N : ℤ))
  let ηSet : Finset (Fin m → ℤ) :=
    (Fintype.piFinset (fun _ : Fin m => ({-1, 0, 1} : Finset ℤ))).erase 0
  let fiber : (Fin m → ℤ) → Finset (Fin m → ℤ) := fun η =>
    box.filter (fun n =>
      ((vecSupNorm (fun c => ∑ j : Fin m, η j * n j * w j c) : ℝ) < Real.sqrt (N : ℝ)))
  have hsub : badCollisionSet w N ⊆ ηSet.biUnion fiber := by
    intro n hn
    simp only [badCollisionSet, Finset.mem_filter] at hn
    rcases hn with ⟨hn_box, ε, ε', hne, hlt⟩
    refine Finset.mem_biUnion.mpr ⟨diffSign ε ε', ?_, ?_⟩
    · refine Finset.mem_erase.mpr ⟨diffSign_ne_zero hne, ?_⟩
      exact Fintype.mem_piFinset.mpr (diffSign_mem_range ε ε')
    · refine Finset.mem_filter.mpr ⟨hn_box, ?_⟩
      simpa only [cubeVertexVec_sub_eq_diffSign] using hlt
  have hη_card : (ηSet.card : ℝ) ≤ (3 : ℝ) ^ m := by
    have hnat : ηSet.card ≤ 3 ^ m := by
      calc
        ηSet.card ≤ (Fintype.piFinset (fun _ : Fin m => ({-1, 0, 1} : Finset ℤ))).card :=
          Finset.card_le_card (Finset.erase_subset _ _)
        _ = ({-1, 0, 1} : Finset ℤ).card ^ Fintype.card (Fin m) := by
              rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
        _ = 3 ^ m := by simp
    exact_mod_cast hnat
  have hcard_sum : ((badCollisionSet w N).card : ℝ) ≤
      ∑ η ∈ ηSet, ((fiber η).card : ℝ) := by
    have hnat : (badCollisionSet w N).card ≤ ∑ η ∈ ηSet, (fiber η).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hsum_le : ∑ η ∈ ηSet, ((fiber η).card : ℝ) ≤
      (ηSet.card : ℝ) * ((2 * (N : ℝ)) ^ (m - 1) * (3 * Real.sqrt (N : ℝ))) := by
    calc
      ∑ η ∈ ηSet, ((fiber η).card : ℝ)
          ≤ ∑ _η ∈ ηSet, ((2 * (N : ℝ)) ^ (m - 1) * (3 * Real.sqrt (N : ℝ))) := by
            refine Finset.sum_le_sum fun η hη => ?_
            exact card_collision_fiber w hw N hN η (Finset.ne_of_mem_erase hη)
      _ = (ηSet.card : ℝ) * ((2 * (N : ℝ)) ^ (m - 1) * (3 * Real.sqrt (N : ℝ))) := by
            simp
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrpow : (N : ℝ) ^ (m - 1) * Real.sqrt (N : ℝ) = (N : ℝ) ^ ((m : ℝ) - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (N : ℝ) (m - 1),
      ← Real.rpow_add hNpos, Nat.cast_sub hm, Nat.cast_one]
    congr 1
    ring
  have hcoeff : (3 : ℝ) ^ m * (2 : ℝ) ^ (m - 1) * 3 ≤ (6 : ℝ) ^ (m + 1) := by
    have h2 : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (3 : ℝ) ^ m * (2 : ℝ) ^ (m - 1) * 3
          = (3 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m - 1) := by rw [pow_succ]; ring
      _ ≤ (3 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (6 : ℝ) ^ (m + 1) := by rw [← mul_pow]; norm_num
  calc
    ((badCollisionSet w N).card : ℝ)
        ≤ (ηSet.card : ℝ) * ((2 * (N : ℝ)) ^ (m - 1) * (3 * Real.sqrt (N : ℝ))) :=
          hcard_sum.trans hsum_le
    _ ≤ (3 : ℝ) ^ m * ((2 * (N : ℝ)) ^ (m - 1) * (3 * Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hη_card (by positivity)
    _ = ((3 : ℝ) ^ m * (2 : ℝ) ^ (m - 1) * 3) * ((N : ℝ) ^ (m - 1) * Real.sqrt (N : ℝ)) := by
          rw [mul_pow]; ring
    _ = ((3 : ℝ) ^ m * (2 : ℝ) ^ (m - 1) * 3) * (N : ℝ) ^ ((m : ℝ) - 1 / 2) := by
          rw [hrpow]
    _ ≤ (6 : ℝ) ^ (m + 1) * (N : ℝ) ^ ((m : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hNpos.le _)

end BoxGowers
