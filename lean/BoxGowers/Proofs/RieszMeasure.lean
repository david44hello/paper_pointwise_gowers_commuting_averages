/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.MutuallySingular

/-!
# BoxGowers.Proofs.RieszMeasure — Classical Riesz Product Measure for Theorem 5(b)

Constructs for any `0 < α < 1 / 2` and `r ≥ 1`:
1. Unique signed base-3 representation `n = ∑_{j ∈ S} ε_j 3^j` (`S ⊂ ℕ_{≥ 1}`, `ε_j ∈ {-1, 1}`).
2. Weak-* limit probability measure `ν = rieszMeasure α hα` on `AddCircle (1 : ℝ)` with exact
   Fourier coefficients `ν̂(n) = ∏_{j ∈ S} (j^{-α} / 2)` (or `0` if no signed ternary
   representation exists).
3. Symmetry `ν.map (- ·) = ν`, logarithmic Fourier decay `HasLogSpectralDecay`, and
   mutual singularity `ν ⟂ₘ volume` via the `L^2` martingale/second-moment sums `S_M / A_M`.
4. Product spectral measure `σ_dec = Measure.pi (fun _ : Fin r => ν)` on `Torus r` satisfying
   `σ_dec ⟂ₘ volume`, symmetry, and `HasLogSpectralDecay σ_dec C α`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

namespace BoxGowers

/-! ### 1. Unique base-3 balanced representation -/

/-- Value of a finite signed base-3 representation `∑_{j ∈ S} ε_j * 3^j`. -/
def signedTernaryVal (S : Finset ℕ) (ε : ℕ → ℤ) : ℤ :=
  ∑ j ∈ S, ε j * (3 : ℤ) ^ j

/-- A valid signed ternary representation uses indices `j ≥ 1` and signs `ε j ∈ {1, -1}`. -/
def IsValidSignedTernary (S : Finset ℕ) (ε : ℕ → ℤ) : Prop :=
  (∀ j ∈ S, 1 ≤ j) ∧ (∀ j ∈ S, ε j = 1 ∨ ε j = -1)

/-- Elementary geometric-series bound `2 * ∑_{1 ≤ j < J} 3^j < 3^J`. -/
lemma two_mul_sum_three_pow_lt (J : ℕ) :
    2 * ∑ j ∈ Finset.Ico 1 J, (3 : ℤ) ^ j < (3 : ℤ) ^ J := by
  induction J with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hsub : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsub, Finset.sum_insert (by simp)]
      have hpow : (3 : ℤ) ^ (m + 2) = 3 * (3 : ℤ) ^ (m + 1) := by ring
      linarith

/-- Uniqueness of signed base-3 representation `n = ∑_{j ∈ S} ε_j 3^j` with `S ⊂ ℕ_{≥ 1}`
and `ε_j ∈ {-1, 1}`. -/
theorem signedTernary_unique {S₁ S₂ : Finset ℕ} {ε₁ ε₂ : ℕ → ℤ}
    (h₁ : IsValidSignedTernary S₁ ε₁) (h₂ : IsValidSignedTernary S₂ ε₂)
    (heq : signedTernaryVal S₁ ε₁ = signedTernaryVal S₂ ε₂) :
    S₁ = S₂ ∧ ∀ j ∈ S₁, ε₁ j = ε₂ j := by
  classical
  let δ : ℕ → ℤ := fun j => (if j ∈ S₁ then ε₁ j else 0) - (if j ∈ S₂ then ε₂ j else 0)
  have hsum_zero : ∑ j ∈ S₁ ∪ S₂, δ j * (3 : ℤ) ^ j = 0 := by
    have h1 : ∑ j ∈ S₁ ∪ S₂, (if j ∈ S₁ then ε₁ j else 0) * (3 : ℤ) ^ j =
        signedTernaryVal S₁ ε₁ := by
      unfold signedTernaryVal
      rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun j hj => by simp [hj]
      · intro j _ hj; simp [hj]
    have h2 : ∑ j ∈ S₁ ∪ S₂, (if j ∈ S₂ then ε₂ j else 0) * (3 : ℤ) ^ j =
        signedTernaryVal S₂ ε₂ := by
      unfold signedTernaryVal
      rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun j hj => by simp [hj]
      · intro j _ hj; simp [hj]
    have hsub : ∑ j ∈ S₁ ∪ S₂, δ j * (3 : ℤ) ^ j =
        (∑ j ∈ S₁ ∪ S₂, (if j ∈ S₁ then ε₁ j else 0) * (3 : ℤ) ^ j) -
        (∑ j ∈ S₁ ∪ S₂, (if j ∈ S₂ then ε₂ j else 0) * (3 : ℤ) ^ j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp only [δ]; ring
    rw [hsub, h1, h2, heq, sub_self]
  let D : Finset ℕ := (S₁ ∪ S₂).filter (fun j => δ j ≠ 0)
  have hD_empty : D = ∅ := by
    by_contra hne
    have hD_nonempty : D.Nonempty := Finset.ne_empty_iff_nonempty.mp hne
    let J := D.max' hD_nonempty
    have hJD : J ∈ D := Finset.max'_mem D hD_nonempty
    have hJ_mem : J ∈ S₁ ∪ S₂ := (Finset.mem_filter.mp hJD).1
    have hJ_ne : δ J ≠ 0 := (Finset.mem_filter.mp hJD).2
    have hsumD : ∑ j ∈ D, δ j * (3 : ℤ) ^ j = 0 := by
      rw [← hsum_zero]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j hj hjD
      have hδ0 : δ j = 0 := by
        by_contra h
        exact hjD (Finset.mem_filter.mpr ⟨hj, h⟩)
      simp [hδ0]
    have hsplit := Finset.add_sum_erase D (fun j => δ j * (3 : ℤ) ^ j) hJD
    rw [hsumD] at hsplit
    have hJ_eq : δ J * (3 : ℤ) ^ J = -(∑ j ∈ D.erase J, δ j * (3 : ℤ) ^ j) := by
      linarith
    have h3pos : (0 : ℤ) < (3 : ℤ) ^ J := by positivity
    have hlo : (3 : ℤ) ^ J ≤ |δ J * (3 : ℤ) ^ J| := by
      rw [abs_mul, abs_of_pos h3pos]
      have h1 : (1 : ℤ) ≤ |δ J| := Int.one_le_abs hJ_ne
      nlinarith
    have hδ_le2 : ∀ j ∈ D, |δ j| ≤ 2 := by
      intro j hj
      have hjU : j ∈ S₁ ∪ S₂ := (Finset.mem_filter.mp hj).1
      have ha : |if j ∈ S₁ then ε₁ j else 0| ≤ 1 := by
        split_ifs with h
        · rcases h₁.2 j h with h' | h' <;> simp [h']
        · simp
      have hb : |if j ∈ S₂ then ε₂ j else 0| ≤ 1 := by
        split_ifs with h
        · rcases h₂.2 j h with h' | h' <;> simp [h']
        · simp
      have htri := abs_sub (if j ∈ S₁ then ε₁ j else 0) (if j ∈ S₂ then ε₂ j else 0)
      linarith
    have hsub_Ico : D.erase J ⊆ Finset.Ico 1 J := by
      intro j hj
      have hjD : j ∈ D := Finset.mem_of_mem_erase hj
      have hjne : j ≠ J := Finset.ne_of_mem_erase hj
      have hjle : j ≤ J := Finset.le_max' D j hjD
      have hjU : j ∈ S₁ ∪ S₂ := (Finset.mem_filter.mp hjD).1
      have hj1 : 1 ≤ j := by
        rcases Finset.mem_union.mp hjU with h | h
        · exact h₁.1 j h
        · exact h₂.1 j h
      exact Finset.mem_Ico.mpr ⟨hj1, lt_of_le_of_ne hjle hjne⟩
    have hhi : |δ J * (3 : ℤ) ^ J| ≤ 2 * ∑ j ∈ Finset.Ico 1 J, (3 : ℤ) ^ j := by
      rw [hJ_eq, abs_neg]
      calc
        |∑ j ∈ D.erase J, δ j * (3 : ℤ) ^ j|
            ≤ ∑ j ∈ D.erase J, |δ j * (3 : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ D.erase J, 2 * (3 : ℤ) ^ j := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ j)]
            have hle := hδ_le2 j (Finset.mem_of_mem_erase hj)
            nlinarith [show (0 : ℤ) ≤ (3 : ℤ) ^ j by positivity]
        _ ≤ ∑ j ∈ Finset.Ico 1 J, 2 * (3 : ℤ) ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun j _ _ => by positivity
        _ = 2 * ∑ j ∈ Finset.Ico 1 J, (3 : ℤ) ^ j := by rw [← Finset.mul_sum]
    linarith [two_mul_sum_three_pow_lt J]
  have hδ0 : ∀ j ∈ S₁ ∪ S₂, δ j = 0 := by
    intro j hj
    by_contra hne
    have : j ∈ D := Finset.mem_filter.mpr ⟨hj, hne⟩
    rw [hD_empty] at this
    exact Finset.notMem_empty j this
  have hS : S₁ = S₂ := by
    ext j
    constructor
    · intro hj1
      have h0 := hδ0 j (Finset.mem_union_left S₂ hj1)
      simp only [δ, hj1, ↓reduceIte] at h0
      by_contra hj2
      simp only [hj2, ↓reduceIte, sub_zero] at h0
      rcases h₁.2 j hj1 with h' | h' <;> omega
    · intro hj2
      have h0 := hδ0 j (Finset.mem_union_right S₁ hj2)
      simp only [δ, hj2, ↓reduceIte] at h0
      by_contra hj1
      simp only [hj1, ↓reduceIte, zero_sub, neg_eq_zero] at h0
      rcases h₂.2 j hj2 with h' | h' <;> omega
  refine ⟨hS, fun j hj1 => ?_⟩
  have h0 := hδ0 j (Finset.mem_union_left S₂ hj1)
  have hj2 : j ∈ S₂ := hS ▸ hj1
  simp only [δ, hj1, hj2, ↓reduceIte] at h0
  omega

/-- Size bounds on a nonempty valid signed ternary representation with maximum index `J`:
`3^J < 2 * |n|` and `2 * |n| < 3^(J + 1)`. -/
lemma signedTernary_bounds {S : Finset ℕ} {ε : ℕ → ℤ}
    (h : IsValidSignedTernary S ε) (hS : S.Nonempty) :
    let J := S.max' hS
    (3 : ℤ) ^ J < 2 * |signedTernaryVal S ε| ∧
      2 * |signedTernaryVal S ε| < (3 : ℤ) ^ (J + 1) := by
  intro J
  have hJ : J ∈ S := Finset.max'_mem S hS
  have hsub_Ico : S.erase J ⊆ Finset.Ico 1 J := by
    intro j hj
    exact Finset.mem_Ico.mpr ⟨h.1 j (Finset.mem_of_mem_erase hj),
      lt_of_le_of_ne (Finset.le_max' S j (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj)⟩
  have hrest : |∑ j ∈ S.erase J, ε j * (3 : ℤ) ^ j| ≤ ∑ j ∈ Finset.Ico 1 J, (3 : ℤ) ^ j := by
    calc
      |∑ j ∈ S.erase J, ε j * (3 : ℤ) ^ j|
          ≤ ∑ j ∈ S.erase J, |ε j * (3 : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ S.erase J, (3 : ℤ) ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ j)]
          rcases h.2 j (Finset.mem_of_mem_erase hj) with h' | h' <;> simp [h']
      _ ≤ ∑ j ∈ Finset.Ico 1 J, (3 : ℤ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun j _ _ => by positivity
  have hsplit : signedTernaryVal S ε = ε J * (3 : ℤ) ^ J + ∑ j ∈ S.erase J, ε j * (3 : ℤ) ^ j := by
    unfold signedTernaryVal
    exact (Finset.add_sum_erase S (fun j => ε j * (3 : ℤ) ^ j) hJ).symm
  have hJabs : |ε J * (3 : ℤ) ^ J| = (3 : ℤ) ^ J := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ J)]
    rcases h.2 J hJ with h' | h' <;> simp [h']
  have hlt := two_mul_sum_three_pow_lt J
  constructor
  · have htri : |ε J * (3 : ℤ) ^ J| - |∑ j ∈ S.erase J, ε j * (3 : ℤ) ^ j| ≤
        |signedTernaryVal S ε| := by
      rw [hsplit]
      have := abs_add_le (ε J * (3 : ℤ) ^ J + ∑ j ∈ S.erase J, ε j * (3 : ℤ) ^ j)
        (-(∑ j ∈ S.erase J, ε j * (3 : ℤ) ^ j))
      simp only [add_neg_cancel_right, abs_neg] at this
      linarith
    rw [hJabs] at htri
    linarith
  · have htri : |signedTernaryVal S ε| ≤
        |ε J * (3 : ℤ) ^ J| + |∑ j ∈ S.erase J, ε j * (3 : ℤ) ^ j| := by
      rw [hsplit]
      exact abs_add_le _ _
    rw [hJabs] at htri
    have hpow : (3 : ℤ) ^ (J + 1) = 3 * (3 : ℤ) ^ J := by ring
    linarith

/-- Every index `j ∈ S` in a valid signed ternary representation of `n` satisfies `j ≤ 2 * |n|`. -/
lemma signedTernary_mem_le {S : Finset ℕ} {ε : ℕ → ℤ}
    (h : IsValidSignedTernary S ε) {j : ℕ} (hj : j ∈ S) :
    j ≤ 2 * (signedTernaryVal S ε).natAbs := by
  have hS : S.Nonempty := ⟨j, hj⟩
  let J := S.max' hS
  have hjJ : j ≤ J := Finset.le_max' S j hj
  have hlo : (3 : ℤ) ^ J < 2 * |signedTernaryVal S ε| := (signedTernary_bounds h hS).1
  have hJ3 : (J : ℤ) ≤ (3 : ℤ) ^ J := by
    have : ∀ m : ℕ, (m : ℤ) ≤ (3 : ℤ) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ k ih =>
        have hpos : (1 : ℤ) ≤ (3 : ℤ) ^ k := one_le_pow₀ (by norm_num)
        push_cast
        have : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by ring
        linarith
    exact this J
  have habs : |signedTernaryVal S ε| = ((signedTernaryVal S ε).natAbs : ℤ) :=
    Int.abs_eq_natAbs _
  rw [habs] at hlo
  omega

/-! ### 2. Target Riesz Fourier coefficients and logarithmic decay -/

/-- Riesz product coefficient `a_j = j^(-α)`. -/
noncomputable def rieszCoeff (α : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ (-α)

lemma rieszCoeff_pos {α : ℝ} {j : ℕ} (hj : 1 ≤ j) : 0 < rieszCoeff α j := by
  unfold rieszCoeff
  exact Real.rpow_pos_of_pos (by positivity) _

lemma rieszCoeff_le_one {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) :
    rieszCoeff α j ≤ 1 := by
  unfold rieszCoeff
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  exact Real.rpow_le_one_of_one_le_of_nonpos hj1 (by linarith)

/-- Target Fourier coefficient of the Riesz product measure `ν` at frequency `n : ℤ`. -/
noncomputable def rieszTargetCoeff (α : ℝ) (n : ℤ) : ℝ := by
  classical
  exact if h : ∃ S ε, IsValidSignedTernary S ε ∧ signedTernaryVal S ε = n then
    ∏ j ∈ h.choose, (rieszCoeff α j / 2)
  else 0

lemma rieszTargetCoeff_of_rep (α : ℝ) {S : Finset ℕ} {ε : ℕ → ℤ}
    (h : IsValidSignedTernary S ε) :
    rieszTargetCoeff α (signedTernaryVal S ε) = ∏ j ∈ S, (rieszCoeff α j / 2) := by
  classical
  have hex : ∃ S' ε', IsValidSignedTernary S' ε' ∧ signedTernaryVal S' ε' = signedTernaryVal S ε :=
    ⟨S, ε, h, rfl⟩
  unfold rieszTargetCoeff
  simp only [hex, ↓reduceDIte]
  obtain ⟨hvalid', heq'⟩ := hex.choose_spec.choose_spec
  have hS := (signedTernary_unique hvalid' h heq').1
  rw [hS]

lemma rieszTargetCoeff_of_not_rep (α : ℝ) {n : ℤ}
    (hn : ¬ ∃ S ε, IsValidSignedTernary S ε ∧ signedTernaryVal S ε = n) :
    rieszTargetCoeff α n = 0 := by
  classical
  unfold rieszTargetCoeff
  simp only [hn, ↓reduceDIte]

lemma rieszTargetCoeff_zero (α : ℝ) : rieszTargetCoeff α 0 = 1 := by
  have h0 : IsValidSignedTernary ∅ (fun _ => 1) := by
    constructor <;> simp
  have hv : signedTernaryVal ∅ (fun _ => 1) = 0 := by simp [signedTernaryVal]
  rw [← hv, rieszTargetCoeff_of_rep α h0]
  simp

lemma rieszTargetCoeff_neg (α : ℝ) (n : ℤ) :
    rieszTargetCoeff α (-n) = rieszTargetCoeff α n := by
  classical
  by_cases h : ∃ S ε, IsValidSignedTernary S ε ∧ signedTernaryVal S ε = n
  · rcases h with ⟨S, ε, hvalid, rfl⟩
    have hneg : IsValidSignedTernary S (fun j => -ε j) := by
      refine ⟨hvalid.1, fun j hj => ?_⟩
      rcases hvalid.2 j hj with h' | h'
      · right; simp [h']
      · left; simp [h']
    have hv : signedTernaryVal S (fun j => -ε j) = -signedTernaryVal S ε := by
      unfold signedTernaryVal
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [← hv, rieszTargetCoeff_of_rep α hneg, rieszTargetCoeff_of_rep α hvalid]
  · have hneg : ¬ ∃ S ε, IsValidSignedTernary S ε ∧ signedTernaryVal S ε = -n := by
      rintro ⟨S, ε, hvalid, hval⟩
      apply h
      refine ⟨S, fun j => -ε j, ⟨hvalid.1, fun j hj => ?_⟩, ?_⟩
      · rcases hvalid.2 j hj with h' | h'
        · right; simp [h']
        · left; simp [h']
      · unfold signedTernaryVal at hval ⊢
        calc
          ∑ j ∈ S, -ε j * (3 : ℤ) ^ j = -(∑ j ∈ S, ε j * (3 : ℤ) ^ j) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          _ = -(-n) := by rw [hval]
          _ = n := neg_neg n
    rw [rieszTargetCoeff_of_not_rep α hneg, rieszTargetCoeff_of_not_rep α h]

lemma rieszTargetCoeff_nonneg {α : ℝ} (n : ℤ) : 0 ≤ rieszTargetCoeff α n := by
  classical
  unfold rieszTargetCoeff
  split_ifs with h
  · refine Finset.prod_nonneg fun j hj => ?_
    have hj1 : 1 ≤ j := h.choose_spec.choose_spec.1.1 j hj
    exact div_nonneg (rieszCoeff_pos hj1).le (by norm_num)
  · exact le_rfl

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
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
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma rieszTargetCoeff_le_one {α : ℝ} (hα : 0 < α) (n : ℤ) :
    rieszTargetCoeff α n ≤ 1 := by
  classical
  unfold rieszTargetCoeff
  split_ifs with h
  · refine prod_le_one_of_nonneg _ _ (fun j hj => ?_) (fun j hj => ?_)
    · exact div_nonneg (rieszCoeff_pos (h.choose_spec.choose_spec.1.1 j hj)).le (by norm_num)
    · have := rieszCoeff_le_one hα (h.choose_spec.choose_spec.1.1 j hj)
      linarith
  · exact zero_le_one

lemma rieszTargetCoeff_three_pow {α : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    rieszTargetCoeff α ((3 : ℤ) ^ j) = rieszCoeff α j / 2 := by
  have hvalid : IsValidSignedTernary {j} (fun _ => 1) := by
    refine ⟨fun i hi => by simp only [Finset.mem_singleton] at hi; omega, fun i _ => Or.inl rfl⟩
  have hv : signedTernaryVal {j} (fun _ => 1) = (3 : ℤ) ^ j := by
    simp [signedTernaryVal]
  rw [← hv, rieszTargetCoeff_of_rep α hvalid, Finset.prod_singleton]

lemma rieszTargetCoeff_three_pow_add_sub {α : ℝ} {j j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hne : j ≠ j') (s : ℤ) (hs : s = 1 ∨ s = -1) :
    rieszTargetCoeff α ((3 : ℤ) ^ j + s * (3 : ℤ) ^ j') =
      (rieszCoeff α j / 2) * (rieszCoeff α j' / 2) := by
  let ε : ℕ → ℤ := fun i => if i = j then 1 else s
  have hvalid : IsValidSignedTernary {j, j'} ε := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    · simp only [ε]
      split_ifs
      · exact Or.inl rfl
      · exact hs
  have hv : signedTernaryVal {j, j'} ε = (3 : ℤ) ^ j + s * (3 : ℤ) ^ j' := by
    unfold signedTernaryVal
    rw [Finset.sum_pair hne]
    simp [ε, hne.symm]
  rw [← hv, rieszTargetCoeff_of_rep α hvalid, Finset.prod_pair hne]

/-- Logarithmic decay bound for `rieszTargetCoeff α n`. -/
theorem rieszTargetCoeff_log_decay {α : ℝ} (hα : 0 < α) (n : ℤ) :
    |rieszTargetCoeff α n| ≤
      max 1 ((2 * Real.log 3) ^ α) * (Real.log (2 + (n.natAbs : ℝ))) ^ (-α) := by
  rw [abs_of_nonneg (rieszTargetCoeff_nonneg n)]
  by_cases hn0 : n = 0
  · subst hn0
    rw [rieszTargetCoeff_zero]
    simp only [Int.natAbs_zero, Nat.cast_zero, add_zero]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h1 : 1 ≤ (Real.log 2) ^ (-α) := by
      calc
        (1 : ℝ) = (1 : ℝ) ^ (-α) := (Real.one_rpow _).symm
        _ ≤ (Real.log 2) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hlog2_pos hlog2_lt1 (by linarith)
    calc
      (1 : ℝ) ≤ 1 * (Real.log 2) ^ (-α) := by linarith
      _ ≤ max 1 ((2 * Real.log 3) ^ α) * (Real.log 2) ^ (-α) := by
        gcongr
        exact le_max_left _ _
  · by_cases hrep : ∃ S ε, IsValidSignedTernary S ε ∧ signedTernaryVal S ε = n
    · rcases hrep with ⟨S, ε, hvalid, rfl⟩
      have hS : S.Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty] at hE
        subst hE
        exact hn0 (by simp [signedTernaryVal])
      let J := S.max' hS
      have hJ_mem : J ∈ S := Finset.max'_mem S hS
      have hJ1 : 1 ≤ J := hvalid.1 J hJ_mem
      have hprod_le : rieszTargetCoeff α (signedTernaryVal S ε) ≤ (J : ℝ) ^ (-α) := by
        rw [rieszTargetCoeff_of_rep α hvalid]
        have hsplit := Finset.mul_prod_erase S (fun j => rieszCoeff α j / 2) hJ_mem
        rw [← hsplit]
        have hrest : ∏ j ∈ S.erase J, (rieszCoeff α j / 2) ≤ 1 :=
          prod_le_one_of_nonneg _ _
            (fun j hj => div_nonneg (rieszCoeff_pos (hvalid.1 j (Finset.mem_of_mem_erase hj))).le
              (by norm_num))
            (fun j hj => by
              have := rieszCoeff_le_one hα (hvalid.1 j (Finset.mem_of_mem_erase hj))
              linarith)
        have haJ : rieszCoeff α J / 2 ≤ (J : ℝ) ^ (-α) := by
          unfold rieszCoeff
          have hpos := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (J : ℝ)) (-α)
          linarith
        have hnonneg : 0 ≤ rieszCoeff α J / 2 :=
          div_nonneg (rieszCoeff_pos hJ1).le (by norm_num)
        calc
          rieszCoeff α J / 2 * ∏ j ∈ S.erase J, (rieszCoeff α j / 2)
              ≤ rieszCoeff α J / 2 * 1 := by gcongr
          _ = rieszCoeff α J / 2 := mul_one _
          _ ≤ (J : ℝ) ^ (-α) := haJ
      have hhi : 2 * |signedTernaryVal S ε| < (3 : ℤ) ^ (J + 1) := (signedTernary_bounds hvalid hS).2
      have habs : |signedTernaryVal S ε| = ((signedTernaryVal S ε).natAbs : ℤ) :=
        Int.abs_eq_natAbs _
      rw [habs] at hhi
      have h2n : (2 : ℝ) + ((signedTernaryVal S ε).natAbs : ℝ) ≤ (3 : ℝ) ^ (2 * J) := by
        have hpow_le : (3 : ℤ) ^ (J + 1) ≤ (3 : ℤ) ^ (2 * J) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h1 : (2 : ℤ) + ((signedTernaryVal S ε).natAbs : ℤ) ≤ (3 : ℤ) ^ (J + 1) := by
          have : (3 : ℤ) ≤ (3 : ℤ) ^ (J + 1) := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (by omega : 1 ≤ J + 1)
            simpa using this
          omega
        have h2 : (2 : ℤ) + ((signedTernaryVal S ε).natAbs : ℤ) ≤ (3 : ℤ) ^ (2 * J) :=
          le_trans h1 hpow_le
        exact_mod_cast h2
      have hlog_le : Real.log (2 + ((signedTernaryVal S ε).natAbs : ℝ)) ≤
          (2 * Real.log 3) * (J : ℝ) := by
        have hpos : (0 : ℝ) < 2 + ((signedTernaryVal S ε).natAbs : ℝ) := by positivity
        calc
          Real.log (2 + ((signedTernaryVal S ε).natAbs : ℝ))
              ≤ Real.log ((3 : ℝ) ^ (2 * J)) := Real.log_le_log hpos h2n
          _ = ((2 * J : ℕ) : ℝ) * Real.log 3 := Real.log_pow 3 (2 * J)
          _ = (2 * Real.log 3) * (J : ℝ) := by push_cast; ring
      have h2log3_pos : 0 < 2 * Real.log 3 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
        positivity
      have hlog_pos : 0 < Real.log (2 + ((signedTernaryVal S ε).natAbs : ℝ)) :=
        Real.log_pos (by linarith [show (0 : ℝ) ≤ ((signedTernaryVal S ε).natAbs : ℝ) by positivity])
      have hJ_ge : Real.log (2 + ((signedTernaryVal S ε).natAbs : ℝ)) / (2 * Real.log 3) ≤
          (J : ℝ) := (div_le_iff₀ h2log3_pos).mpr (by linarith)
      have hrpow_le : (J : ℝ) ^ (-α) ≤
          (2 * Real.log 3) ^ α * (Real.log (2 + ((signedTernaryVal S ε).natAbs : ℝ))) ^ (-α) := by
        have h1 : (J : ℝ) ^ (-α) ≤
            (Real.log (2 + ((signedTernaryVal S ε).natAbs : ℝ)) / (2 * Real.log 3)) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hlog_pos h2log3_pos) hJ_ge (by linarith)
        rw [Real.div_rpow hlog_pos.le h2log3_pos.le] at h1
        rw [div_eq_mul_inv, ← Real.rpow_neg h2log3_pos.le, neg_neg, mul_comm] at h1
        exact h1
      calc
        rieszTargetCoeff α (signedTernaryVal S ε)
            ≤ (J : ℝ) ^ (-α) := hprod_le
        _ ≤ (2 * Real.log 3) ^ α * (Real.log (2 + ((signedTernaryVal S ε).natAbs : ℝ))) ^ (-α) :=
            hrpow_le
        _ ≤ max 1 ((2 * Real.log 3) ^ α) *
              (Real.log (2 + ((signedTernaryVal S ε).natAbs : ℝ))) ^ (-α) := by
            gcongr
            exact le_max_right _ _
    · rw [rieszTargetCoeff_of_not_rep α hrep]
      have hlog_pos : 0 ≤ Real.log (2 + (n.natAbs : ℝ)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n.natAbs])
      have hC_pos : 0 ≤ max 1 ((2 * Real.log 3) ^ α) := le_trans zero_le_one (le_max_left _ _)
      exact mul_nonneg hC_pos (Real.rpow_nonneg hlog_pos _)

/-! ### 3. Finite Riesz products on `AddCircle (1 : ℝ)` and their Fourier coefficients -/

private lemma addCircle_volume_eq_haar :
    (volume : Measure (AddCircle (1 : ℝ))) = @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

private instance addCircle_one_isProb :
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [addCircle_volume_eq_haar]
  infer_instance

private lemma integrable_finset_sum_aux {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd : Integrable (fun x => f a x + ∑ i ∈ s, f i x) μ := hfa.add hfs
    simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_aux {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_aux s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Orthogonality integral `∫ θ, fourier n θ ∂volume = if n = 0 then 1 else 0` on `AddCircle 1`. -/
lemma integral_fourier_volume (n : ℤ) :
    ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂volume = if n = 0 then 1 else 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [addCircle_volume_eq_haar]
  split_ifs with hn
  · subst hn
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (AddCircle.fourier_add_half_inv_index hn zero_lt_one)

/-- Finite Riesz product density `∏_{j=1}^M (1 + j^{-α} cos(2π 3^j θ))` on `AddCircle 1`. -/
noncomputable def rieszDensity (α : ℝ) (M : ℕ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  ∏ k : Fin M, (1 + rieszCoeff α (k.1 + 1) * (AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ).re)

lemma rieszDensity_nonneg {α : ℝ} (hα : 0 < α) (M : ℕ) (θ : AddCircle (1 : ℝ)) :
    0 ≤ rieszDensity α M θ := by
  refine Finset.prod_nonneg fun k _ => ?_
  have ha0 : 0 ≤ rieszCoeff α (k.1 + 1) := (rieszCoeff_pos (Nat.succ_pos _)).le
  have ha1 : rieszCoeff α (k.1 + 1) ≤ 1 := rieszCoeff_le_one hα (Nat.succ_pos _)
  have hnorm : ‖AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ‖ = 1 := by
    rw [AddCircle.fourier_apply]
    exact Circle.norm_coe _
  have hre : -1 ≤ (AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ).re := by
    have := Complex.abs_re_le_norm (AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ)
    rw [hnorm] at this
    exact (abs_le.mp this).1
  nlinarith

lemma rieszDensity_continuous (α : ℝ) (M : ℕ) : Continuous (rieszDensity α M) := by
  unfold rieszDensity
  fun_prop

private def sgn3 : Fin 3 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1

private noncomputable def coeff3 (α : ℝ) (j : ℕ) : Fin 3 → ℂ
  | 0 => 1
  | 1 => ((rieszCoeff α j / 2 : ℝ) : ℂ)
  | 2 => ((rieszCoeff α j / 2 : ℝ) : ℂ)

private lemma factor_eq_sum_fin3 (α : ℝ) (j : ℕ) (θ : AddCircle (1 : ℝ)) :
    ((1 + rieszCoeff α j * (AddCircle.fourier ((3 : ℤ) ^ j) θ).re : ℝ) : ℂ) =
      ∑ c : Fin 3, coeff3 α j c * AddCircle.fourier (sgn3 c * (3 : ℤ) ^ j) θ := by
  rw [Fin.sum_univ_three]
  simp only [coeff3, sgn3, zero_mul, one_mul, neg_mul, AddCircle.fourier_zero, AddCircle.fourier_neg]
  have hre : AddCircle.fourier ((3 : ℤ) ^ j) θ +
      starRingEnd ℂ (AddCircle.fourier ((3 : ℤ) ^ j) θ) =
      ((2 * (AddCircle.fourier ((3 : ℤ) ^ j) θ).re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  push_cast
  have h1 : ((rieszCoeff α j : ℂ) / 2) *
      ((2 * (AddCircle.fourier ((3 : ℤ) ^ j) θ).re : ℝ) : ℂ) =
      (rieszCoeff α j : ℂ) * ((AddCircle.fourier ((3 : ℤ) ^ j) θ).re : ℂ) := by
    push_cast; ring
  rw [← h1, ← hre]
  ring

private lemma rieszDensity_expansion (α : ℝ) (M : ℕ) (θ : AddCircle (1 : ℝ)) :
    ((rieszDensity α M θ : ℝ) : ℂ) =
      ∑ f : Fin M → Fin 3,
        (∏ k : Fin M, coeff3 α (k.1 + 1) (f k)) *
          AddCircle.fourier (∑ k : Fin M, sgn3 (f k) * (3 : ℤ) ^ (k.1 + 1)) θ := by
  unfold rieszDensity
  rw [Complex.ofReal_prod]
  simp_rw [factor_eq_sum_fin3]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  have hprod : ∀ (s : Finset (Fin M)) (g : Fin M → ℤ),
      ∏ k ∈ s, AddCircle.fourier (g k) θ = AddCircle.fourier (∑ k ∈ s, g k) θ := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      exact (AddCircle.fourier_zero).symm
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddCircle.fourier_add]
  exact hprod Finset.univ _

/-- Exact Fourier coefficients of the finite Riesz product `rieszDensity α M` once `M ≥ 2 * |n|`. -/
theorem integral_fourier_mul_rieszDensity (α : ℝ) (M : ℕ) (n : ℤ)
    (hM : 2 * n.natAbs ≤ M) :
    ∫ θ : AddCircle (1 : ℝ),
        AddCircle.fourier n θ * ((rieszDensity α M θ : ℝ) : ℂ) ∂volume =
      (rieszTargetCoeff α n : ℂ) := by
  classical
  have hexp : ∀ θ : AddCircle (1 : ℝ),
      AddCircle.fourier n θ * ((rieszDensity α M θ : ℝ) : ℂ) =
        ∑ f : Fin M → Fin 3,
          (∏ k : Fin M, coeff3 α (k.1 + 1) (f k)) *
            AddCircle.fourier (n + ∑ k : Fin M, sgn3 (f k) * (3 : ℤ) ^ (k.1 + 1)) θ := by
    intro θ
    rw [rieszDensity_expansion, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← mul_assoc, mul_comm (AddCircle.fourier n θ), mul_assoc, ← AddCircle.fourier_add]
  simp_rw [hexp]
  rw [integral_finset_sum_aux]
  · simp_rw [integral_const_mul, integral_fourier_volume]
    -- Associate to each `f : Fin M → Fin 3` its valid signed ternary representation `(S_f, ε_f)`.
    let Sf : (Fin M → Fin 3) → Finset ℕ := fun f =>
      (Finset.univ.filter fun k : Fin M => f k ≠ 0).image (fun k => k.1 + 1)
    let εf : (Fin M → Fin 3) → ℕ → ℤ := fun f j =>
      if h : j - 1 < M then sgn3 (f ⟨j - 1, h⟩) else 1
    have hvalid_f : ∀ f, IsValidSignedTernary (Sf f) (εf f) := by
      intro f
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
        exact Nat.succ_pos _
      · rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        have hkne : f k ≠ 0 := (Finset.mem_filter.mp hk).2
        simp only [εf, Nat.add_sub_cancel, k.2, ↓reduceDIte]
        match hfk : f k with
        | 0 => exact (hkne hfk).elim
        | 1 => exact Or.inl rfl
        | 2 => exact Or.inr rfl
    have hval_f : ∀ f, signedTernaryVal (Sf f) (εf f) =
        ∑ k : Fin M, sgn3 (f k) * (3 : ℤ) ^ (k.1 + 1) := by
      intro f
      unfold signedTernaryVal
      rw [Finset.sum_image]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hkne
        · simp only [εf, Nat.add_sub_cancel, k.2, ↓reduceDIte]
        · push Not at hkne
          simp [hkne, sgn3]
      · intro a _ b _ hab
        exact Fin.ext (Nat.succ.inj hab)
    have hcoeff_f : ∀ f, ∏ k : Fin M, coeff3 α (k.1 + 1) (f k) =
        ((∏ j ∈ Sf f, (rieszCoeff α j / 2) : ℝ) : ℂ) := by
      intro f
      push_cast
      rw [Finset.prod_image]
      · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin M => f k ≠ 0)]
        have hzero : ∏ k ∈ Finset.univ.filter (fun k : Fin M => ¬ f k ≠ 0),
            coeff3 α (k.1 + 1) (f k) = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hfk : f k = 0 := not_not.mp (Finset.mem_filter.mp hk).2
          simp [hfk, coeff3]
        rw [hzero, mul_one]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkne : f k ≠ 0 := (Finset.mem_filter.mp hk).2
        match hfk : f k with
        | 0 => exact (hkne hfk).elim
        | 1 => simp [coeff3]
        | 2 => simp [coeff3]
      · intro a _ b _ hab
        exact Fin.ext (Nat.succ.inj hab)
    -- Now case-split on whether `-n` (equivalently `n`) has a valid signed ternary representation.
    by_cases hrep : ∃ S ε, IsValidSignedTernary S ε ∧ signedTernaryVal S ε = -n
    · rcases hrep with ⟨S, ε, hvalid, hval⟩
      -- Every `j ∈ S` satisfies `j ≤ 2 * |n| ≤ M`.
      have hjM : ∀ j ∈ S, j ≤ M := by
        intro j hj
        have h1 := signedTernary_mem_le hvalid hj
        rw [hval, Int.natAbs_neg] at h1
        omega
      let f0 : Fin M → Fin 3 := fun k =>
        if k.1 + 1 ∈ S then (if ε (k.1 + 1) = 1 then 1 else 2) else 0
      have hSf0 : Sf f0 = S := by
        ext j
        simp only [Sf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩
          by_contra hnot
          simp [f0, hnot] at hk
        · intro hj
          have hj1 : 1 ≤ j := hvalid.1 j hj
          have hjlt : j - 1 < M := by have := hjM j hj; omega
          refine ⟨⟨j - 1, hjlt⟩, ?_, by dsimp; omega⟩
          have heq : j - 1 + 1 = j := by omega
          simp only [f0, heq, hj, ↓reduceIte]
          split_ifs <;> decide
      have hεf0 : ∀ j ∈ S, εf f0 j = ε j := by
        intro j hj
        have hj1 : 1 ≤ j := hvalid.1 j hj
        have hjlt : j - 1 < M := by have := hjM j hj; omega
        have heq : j - 1 + 1 = j := by omega
        simp only [εf, hjlt, ↓reduceDIte, f0, heq, hj, ↓reduceIte]
        rcases hvalid.2 j hj with h' | h'
        · simp [h', sgn3]
        · simp [h', sgn3]
      have hval_f0 : n + ∑ k : Fin M, sgn3 (f0 k) * (3 : ℤ) ^ (k.1 + 1) = 0 := by
        rw [← hval_f f0, hSf0]
        have hsum : signedTernaryVal S (εf f0) = signedTernaryVal S ε :=
          Finset.sum_congr rfl fun j hj => by rw [hεf0 j hj]
        rw [hsum, hval]
        omega
      have huniq : ∀ f : Fin M → Fin 3,
          n + ∑ k : Fin M, sgn3 (f k) * (3 : ℤ) ^ (k.1 + 1) = 0 → f = f0 := by
        intro f hf
        have heq_val : signedTernaryVal (Sf f) (εf f) = signedTernaryVal S ε := by
          rw [hval_f f, hval]
          omega
        obtain ⟨hSf_eq, hεf_eq⟩ := signedTernary_unique (hvalid_f f) hvalid heq_val
        ext k
        by_cases hkS : k.1 + 1 ∈ S
        · have hkSf : k.1 + 1 ∈ Sf f := hSf_eq.symm ▸ hkS
          have hfk_ne : f k ≠ 0 := by
            rcases Finset.mem_image.mp hkSf with ⟨k', hk', heq'⟩
            have : k' = k := Fin.ext (Nat.succ.inj heq')
            subst this
            exact (Finset.mem_filter.mp hk').2
          have hε_eq : εf f (k.1 + 1) = ε (k.1 + 1) := hεf_eq (k.1 + 1) hkSf
          simp only [εf, Nat.add_sub_cancel, k.2, ↓reduceDIte] at hε_eq
          simp only [f0, hkS, ↓reduceIte]
          match hfk : f k with
          | 0 => exact (hfk_ne hfk).elim
          | 1 => rw [hfk] at hε_eq; simp [sgn3] at hε_eq; simp [← hε_eq]
          | 2 => rw [hfk] at hε_eq; simp [sgn3] at hε_eq; simp [← hε_eq]
        · have hfk0 : f k = 0 := by
            by_contra hne
            have : k.1 + 1 ∈ Sf f :=
              Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
            rw [hSf_eq] at this
            exact hkS this
          simp [f0, hkS, hfk0]
      rw [Finset.sum_eq_single f0]
      · simp only [hval_f0, ↓reduceIte, mul_one, hcoeff_f f0, hSf0]
        rw [← rieszTargetCoeff_neg α n, ← hval, rieszTargetCoeff_of_rep α hvalid]
      · intro f _ hfne
        have hne0 : n + ∑ k : Fin M, sgn3 (f k) * (3 : ℤ) ^ (k.1 + 1) ≠ 0 := fun h0 =>
          hfne (huniq f h0)
        simp only [hne0, ↓reduceIte, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ f0)).elim
    · have hsum0 : ∑ f : Fin M → Fin 3,
          (∏ k : Fin M, coeff3 α (k.1 + 1) (f k)) *
            (if n + ∑ k : Fin M, sgn3 (f k) * (3 : ℤ) ^ (k.1 + 1) = 0 then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun f _ => ?_
        have hne0 : n + ∑ k : Fin M, sgn3 (f k) * (3 : ℤ) ^ (k.1 + 1) ≠ 0 := by
          intro h0
          apply hrep
          refine ⟨Sf f, εf f, hvalid_f f, ?_⟩
          rw [hval_f f]
          omega
        simp only [hne0, ↓reduceIte, mul_zero]
      rw [hsum0, ← rieszTargetCoeff_neg α n, rieszTargetCoeff_of_not_rep α hrep]
      simp
  · intro f _
    exact (Continuous.mul continuous_const (AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Total integral of `rieszDensity α M` on `AddCircle 1` is `1`. -/
theorem integral_rieszDensity (α : ℝ) (M : ℕ) :
    ∫ θ : AddCircle (1 : ℝ), rieszDensity α M θ ∂volume = 1 := by
  have h := integral_fourier_mul_rieszDensity α M 0 (by simp)
  simp only [AddCircle.fourier_zero, one_mul, rieszTargetCoeff_zero, Complex.ofReal_one] at h
  have hint : Integrable (fun θ => ((rieszDensity α M θ : ℝ) : ℂ))
      (volume : Measure (AddCircle (1 : ℝ))) :=
    (Complex.continuous_ofReal.comp (rieszDensity_continuous α M)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre := Complex.reCLM.integral_comp_comm hint
  rw [h] at hre
  simpa using hre

/-- Finite Riesz product probability measure `ν_M = rieszDensity α M · volume` on `AddCircle 1`. -/
noncomputable def rieszApproxMeasure (α : ℝ) (hα : 0 < α) (M : ℕ) :
    ProbabilityMeasure (AddCircle (1 : ℝ)) := by
  refine ⟨volume.withDensity (fun θ => ENNReal.ofReal (rieszDensity α M θ)), ?_⟩
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (rieszDensity α M) (volume : Measure (AddCircle (1 : ℝ))) :=
    (rieszDensity_continuous α M).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (rieszDensity_nonneg hα M))]
  rw [integral_rieszDensity α M, ENNReal.ofReal_one]

lemma integral_fourier_rieszApproxMeasure (α : ℝ) (hα : 0 < α) (M : ℕ) (n : ℤ)
    (hM : 2 * n.natAbs ≤ M) :
    ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂(rieszApproxMeasure α hα M : Measure _) =
      (rieszTargetCoeff α n : ℂ) := by
  change ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂
    (volume.withDensity (fun θ => ENNReal.ofReal (rieszDensity α M θ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul]
  · simp_rw [ENNReal.toReal_ofReal (rieszDensity_nonneg hα M _)]
    have hcomm : (fun θ : AddCircle (1 : ℝ) =>
        rieszDensity α M θ • AddCircle.fourier n θ) =
        (fun θ => AddCircle.fourier n θ * ((rieszDensity α M θ : ℝ) : ℂ)) := by
      ext θ
      rw [Complex.real_smul, mul_comm]
    rw [hcomm]
    exact integral_fourier_mul_rieszDensity α M n hM
  · exact ENNReal.measurable_ofReal.comp (rieszDensity_continuous α M).measurable
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-! ### 4. Weak-* limit Riesz product probability measure `ν` on `AddCircle (1 : ℝ)` -/

theorem exists_rieszMeasure (α : ℝ) (hα : 0 < α) :
    ∃ ν : ProbabilityMeasure (AddCircle (1 : ℝ)),
      ∀ n : ℤ, ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂(ν : Measure _) =
        (rieszTargetCoeff α n : ℂ) := by
  have hcomp : IsCompact (Set.univ : Set (ProbabilityMeasure (AddCircle (1 : ℝ)))) :=
    isCompact_univ
  obtain ⟨ν, _, hcl⟩ := hcomp.exists_clusterPt (f := Filter.map (rieszApproxMeasure α hα) atTop)
    (Filter.le_principal_iff.mpr (by simp))
  refine ⟨ν, fun n => ?_⟩
  let Φ : ProbabilityMeasure (AddCircle (1 : ℝ)) → ℂ :=
    fun μ => ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂(μ : Measure _)
  have hΦ_cont : Continuous Φ :=
    ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace
      (AddCircle.fourier n).continuous
  have hclΦ : ClusterPt (Φ ν) (Filter.map (Φ ∘ rieszApproxMeasure α hα) atTop) := by
    have h1 := hcl.map hΦ_cont.continuousAt (tendsto_map' le_rfl)
    simpa [Filter.map_map] using h1
  have htend : Tendsto (Φ ∘ rieszApproxMeasure α hα) atTop
      (nhds (rieszTargetCoeff α n : ℂ)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2 * n.natAbs) fun M hM => ?_
    exact integral_fourier_rieszApproxMeasure α hα M n hM
  have hle : Filter.map (Φ ∘ rieszApproxMeasure α hα) atTop ≤
      nhds (rieszTargetCoeff α n : ℂ) := htend
  have hcl' : ClusterPt (Φ ν) (nhds (rieszTargetCoeff α n : ℂ)) := hclΦ.mono hle
  exact eq_of_nhds_neBot hcl'

/-- The classical Riesz product probability measure `ν` on `AddCircle (1 : ℝ)` with parameters
`a_j = j^{-α}` (`0 < α`). -/
noncomputable def rieszProbMeasure (α : ℝ) (hα : 0 < α) :
    ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  (exists_rieszMeasure α hα).choose

/-- Underlying Borel measure of the Riesz product `ν` on `AddCircle (1 : ℝ)`. -/
noncomputable def rieszMeasure (α : ℝ) (hα : 0 < α) : Measure (AddCircle (1 : ℝ)) :=
  (rieszProbMeasure α hα : Measure (AddCircle (1 : ℝ)))

instance rieszMeasure_isProbabilityMeasure (α : ℝ) (hα : 0 < α) :
    IsProbabilityMeasure (rieszMeasure α hα) :=
  (rieszProbMeasure α hα).prop

/-- Exact Fourier coefficients of `rieszMeasure α hα`. -/
theorem integral_fourier_rieszMeasure (α : ℝ) (hα : 0 < α) (n : ℤ) :
    ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂(rieszMeasure α hα) =
      (rieszTargetCoeff α n : ℂ) := by
  unfold rieszMeasure rieszProbMeasure
  exact (exists_rieszMeasure α hα).choose_spec n

/-- Two finite Borel measures on `AddCircle 1` with identical Fourier coefficients are equal. -/
theorem measure_eq_of_integral_fourier_eq {μ₁ μ₂ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ n : ℤ, ∫ θ, AddCircle.fourier n θ ∂μ₁ = ∫ θ, AddCircle.fourier n θ ∂μ₂) :
    μ₁ = μ₂ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  -- Lift real bounded continuous `g` to `C(AddCircle 1, ℂ)`.
  let gC : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun θ => (g θ : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hdense := AddCircle.span_fourier_closure_eq_top (T := (1 : ℝ))
  have hmem : gC ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier 1))).topologicalClosure := by
    rw [hdense]; trivial
  have hspan_eq : ∀ p ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier 1)),
      ∫ θ, p θ ∂μ₁ = ∫ θ, p θ ∂μ₂ := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨n, rfl⟩
      exact h n
    | zero => simp
    | add x y _ _ ihx ihy =>
      have hx1 : Integrable (fun θ => x θ) μ₁ :=
        x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hy1 : Integrable (fun θ => y θ) μ₁ :=
        y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hx2 : Integrable (fun θ => x θ) μ₂ :=
        x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hy2 : Integrable (fun θ => y θ) μ₂ :=
        y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ θ, (x θ + y θ) ∂μ₁ = ∫ θ, (x θ + y θ) ∂μ₂
      rw [integral_add hx1 hy1, integral_add hx2 hy2, ihx, ihy]
    | smul c x _ ihx =>
      change ∫ θ, (c * x θ) ∂μ₁ = ∫ θ, (c * x θ) ∂μ₂
      rw [integral_const_mul, integral_const_mul, ihx]
  have hC_eq : ∫ θ, gC θ ∂μ₁ = ∫ θ, gC θ ∂μ₂ := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    let M : ℝ := μ₁.real Set.univ + μ₂.real Set.univ + 1
    have hMpos : 0 < M := by
      have h1 : 0 ≤ μ₁.real Set.univ := ENNReal.toReal_nonneg
      have h2 : 0 ≤ μ₂.real Set.univ := ENNReal.toReal_nonneg
      linarith
    have hε' : 0 < ε / M := div_pos hε hMpos
    obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / M) hε'
    have hdiff : ∀ (μ : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure μ],
        ‖∫ θ, gC θ ∂μ - ∫ θ, p θ ∂μ‖ ≤ (ε / M) * μ.real Set.univ := by
      intro μ _
      have hgI : Integrable (fun θ => gC θ) μ :=
        gC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpI : Integrable (fun θ => p θ) μ :=
        p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hgI hpI]
      refine (norm_integral_le_of_norm_le_const (C := ε / M) ?_).trans ?_
      · exact Filter.Eventually.of_forall fun θ => by
          have h1 : ‖gC θ - p θ‖ ≤ ‖gC - p‖ := ContinuousMap.norm_coe_le_norm (gC - p) θ
          have h2 : ‖gC - p‖ < ε / M := by rwa [dist_eq_norm] at hdist
          exact le_of_lt (lt_of_le_of_lt h1 h2)
      · rw [Measure.real]
    have h1 := hdiff μ₁
    have h2 := hdiff μ₂
    have hpeq := hspan_eq p hp
    rw [dist_eq_norm]
    calc
      ‖∫ θ, gC θ ∂μ₁ - ∫ θ, gC θ ∂μ₂‖
          = ‖(∫ θ, gC θ ∂μ₁ - ∫ θ, p θ ∂μ₁) - (∫ θ, gC θ ∂μ₂ - ∫ θ, p θ ∂μ₂)‖ := by
            rw [hpeq]; ring_nf
      _ ≤ ‖∫ θ, gC θ ∂μ₁ - ∫ θ, p θ ∂μ₁‖ + ‖∫ θ, gC θ ∂μ₂ - ∫ θ, p θ ∂μ₂‖ :=
            norm_sub_le _ _
      _ ≤ (ε / M) * μ₁.real Set.univ + (ε / M) * μ₂.real Set.univ := add_le_add h1 h2
      _ = (ε / M) * (μ₁.real Set.univ + μ₂.real Set.univ) := by ring
      _ ≤ (ε / M) * M := by
            gcongr
            linarith
      _ = ε := div_mul_cancel₀ ε hMpos.ne'
  have h1 : ∫ θ, gC θ ∂μ₁ = ((∫ θ, g θ ∂μ₁ : ℝ) : ℂ) := integral_ofReal
  have h2 : ∫ θ, gC θ ∂μ₂ = ((∫ θ, g θ ∂μ₂ : ℝ) : ℂ) := integral_ofReal
  rw [h1, h2] at hC_eq
  exact Complex.ofReal_injective hC_eq

/-- The Riesz product measure `ν` is symmetric under `θ ↦ -θ`. -/
theorem rieszMeasure_map_neg (α : ℝ) (hα : 0 < α) :
    (rieszMeasure α hα).map Neg.neg = rieszMeasure α hα := by
  have : IsProbabilityMeasure ((rieszMeasure α hα).map Neg.neg) :=
    ⟨by rw [Measure.map_apply continuous_neg.measurable MeasurableSet.univ]; simp⟩
  refine measure_eq_of_integral_fourier_eq fun n => ?_
  rw [integral_map continuous_neg.aemeasurable (AddCircle.fourier n).continuous.aestronglyMeasurable]
  have hneg : (fun θ : AddCircle (1 : ℝ) => AddCircle.fourier n (-θ)) =
      fun θ => AddCircle.fourier (-n) θ := by
    ext θ
    simp [AddCircle.fourier_apply]
  rw [hneg, integral_fourier_rieszMeasure, integral_fourier_rieszMeasure, rieszTargetCoeff_neg]

/-! ### 5. Mutual singularity `ν ⟂ₘ volume` for `0 < α < 1 / 2` -/

private noncomputable def rieszSum (α : ℝ) (M : ℕ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  ∑ k : Fin M, rieszCoeff α (k.1 + 1) * (AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ).re

private noncomputable def rieszEnergy (α : ℝ) (M : ℕ) : ℝ :=
  ∑ k : Fin M, (rieszCoeff α (k.1 + 1)) ^ 2

private lemma rieszSum_continuous (α : ℝ) (M : ℕ) : Continuous (rieszSum α M) := by
  unfold rieszSum
  fun_prop

private lemma rieszEnergy_pos {α : ℝ} {M : ℕ} (hM : 1 ≤ M) : 0 < rieszEnergy α M := by
  unfold rieszEnergy
  refine Finset.sum_pos (fun k _ => sq_pos_of_pos (rieszCoeff_pos (Nat.succ_pos _))) ?_
  exact ⟨⟨0, hM⟩, Finset.mem_univ _⟩

private lemma rieszEnergy_tendsto_atTop {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto (rieszEnergy α) atTop atTop := by
  -- Compare `rieszEnergy α M = ∑_{j=1}^M j^(-2α) ≥ ∑_{j=1}^M j^(-1)`.
  have hge : ∀ M : ℕ, ∑ k ∈ Finset.range M, ((k + 1 : ℝ)⁻¹) ≤ rieszEnergy α M := by
    intro M
    unfold rieszEnergy
    rw [Fin.sum_univ_eq_sum_range (fun k => (rieszCoeff α (k + 1)) ^ 2) M]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold rieszCoeff
    have hpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have hsq : ((k + 1 : ℝ) ^ (-α)) ^ 2 = (k + 1 : ℝ) ^ (-(2 * α)) := by
      rw [← Real.rpow_natCast ((k + 1 : ℝ) ^ (-α)) 2, ← Real.rpow_mul hpos.le]
      congr 1; push_cast; ring
    rw [Nat.cast_add, Nat.cast_one, hsq, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hharm : Tendsto (fun M => ∑ k ∈ Finset.range M, ((k + 1 : ℝ)⁻¹)) atTop atTop := by
    have hnot : ¬ Summable (fun k : ℕ => ((k + 1 : ℝ)⁻¹)) := by
      have h1 : ¬ Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) := by
        have := Real.not_summable_natCast_inv
        rwa [← summable_nat_add_iff 1] at this
      simpa [Nat.cast_add, Nat.cast_one] using h1
    exact not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => by positivity) |>.mp hnot
  exact tendsto_atTop_mono hge hharm

private lemma fourier_re_mul_re (m n : ℤ) (θ : AddCircle (1 : ℝ)) :
    (AddCircle.fourier m θ).re * (AddCircle.fourier n θ).re =
      (1 / 2 : ℝ) * ((AddCircle.fourier (m + n) θ).re + (AddCircle.fourier (m - n) θ).re) := by
  have hre : ∀ k : ℤ, ((AddCircle.fourier k θ).re : ℂ) =
      (AddCircle.fourier k θ + AddCircle.fourier (-k) θ) / 2 := by
    intro k
    rw [AddCircle.fourier_neg, Complex.add_conj]
    push_cast
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [hre m, hre n, hre (m + n), hre (m - n)]
  have h1 : AddCircle.fourier m θ * AddCircle.fourier n θ = AddCircle.fourier (m + n) θ :=
    (AddCircle.fourier_add).symm
  have h2 : AddCircle.fourier m θ * AddCircle.fourier (-n) θ = AddCircle.fourier (m - n) θ := by
    rw [← AddCircle.fourier_add, ← sub_eq_add_neg]
  have h3 : AddCircle.fourier (-m) θ * AddCircle.fourier n θ = AddCircle.fourier (-(m - n)) θ := by
    rw [← AddCircle.fourier_add, show (-m) + n = -(m - n) by ring]
  have h4 : AddCircle.fourier (-m) θ * AddCircle.fourier (-n) θ =
      AddCircle.fourier (-(m + n)) θ := by
    rw [← AddCircle.fourier_add, show (-m) + (-n) = -(m + n) by ring]
  calc
    (AddCircle.fourier m θ + AddCircle.fourier (-m) θ) / 2 *
        ((AddCircle.fourier n θ + AddCircle.fourier (-n) θ) / 2)
        = (AddCircle.fourier m θ * AddCircle.fourier n θ +
            AddCircle.fourier m θ * AddCircle.fourier (-n) θ +
            AddCircle.fourier (-m) θ * AddCircle.fourier n θ +
            AddCircle.fourier (-m) θ * AddCircle.fourier (-n) θ) / 4 := by ring
    _ = (AddCircle.fourier (m + n) θ + AddCircle.fourier (m - n) θ +
          AddCircle.fourier (-(m - n)) θ + AddCircle.fourier (-(m + n)) θ) / 4 := by
          rw [h1, h2, h3, h4]
    _ = 1 / 2 * ((AddCircle.fourier (m + n) θ + AddCircle.fourier (-(m + n)) θ) / 2 +
          (AddCircle.fourier (m - n) θ + AddCircle.fourier (-(m - n)) θ) / 2) := by ring

private lemma integral_fourier_re_eq (μ : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure μ]
    (n : ℤ) :
    ∫ θ, (AddCircle.fourier n θ).re ∂μ = (∫ θ, AddCircle.fourier n θ ∂μ).re := by
  have hint : Integrable (fun θ => AddCircle.fourier n θ) μ :=
    (AddCircle.fourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simpa using Complex.reCLM.integral_comp_comm hint

private lemma integral_rieszSum_sq_volume (α : ℝ) (M : ℕ) :
    ∫ θ : AddCircle (1 : ℝ), (rieszSum α M θ) ^ 2 ∂volume = (1 / 2 : ℝ) * rieszEnergy α M := by
  have hexp : ∀ θ : AddCircle (1 : ℝ), (rieszSum α M θ) ^ 2 =
      ∑ k : Fin M, ∑ l : Fin M,
        (rieszCoeff α (k.1 + 1) * rieszCoeff α (l.1 + 1)) *
          ((AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ).re *
            (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re) := by
    intro θ
    unfold rieszSum
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexp]
  rw [integral_finset_sum_aux]
  · calc
      ∑ k : Fin M, ∫ θ : AddCircle (1 : ℝ),
          ∑ l : Fin M, (rieszCoeff α (k.1 + 1) * rieszCoeff α (l.1 + 1)) *
            ((AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ).re *
              (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re) ∂volume
          = ∑ k : Fin M, (1 / 2 : ℝ) * (rieszCoeff α (k.1 + 1)) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [integral_finset_sum_aux]
            · rw [Finset.sum_eq_single k]
              · rw [integral_const_mul]
                simp_rw [fourier_re_mul_re]
                rw [integral_const_mul, integral_add]
                · rw [integral_fourier_re_eq, integral_fourier_re_eq,
                      integral_fourier_volume, integral_fourier_volume]
                  have hadd_ne : (3 : ℤ) ^ (k.1 + 1) + (3 : ℤ) ^ (k.1 + 1) ≠ 0 := by positivity
                  simp only [hadd_ne, sub_self, ↓reduceIte]
                  simp [sq]; ring
                · exact (Complex.continuous_re.comp (AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
                · exact (Complex.continuous_re.comp (AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
              · intro l _ hlk
                rw [integral_const_mul]
                simp_rw [fourier_re_mul_re]
                rw [integral_const_mul, integral_add]
                · rw [integral_fourier_re_eq, integral_fourier_re_eq,
                      integral_fourier_volume, integral_fourier_volume]
                  have hadd_ne : (3 : ℤ) ^ (k.1 + 1) + (3 : ℤ) ^ (l.1 + 1) ≠ 0 := by positivity
                  have hsub_ne : (3 : ℤ) ^ (k.1 + 1) - (3 : ℤ) ^ (l.1 + 1) ≠ 0 := by
                    intro h0
                    have heq : (3 : ℤ) ^ (k.1 + 1) = (3 : ℤ) ^ (l.1 + 1) := sub_eq_zero.mp h0
                    have hnat : (3 : ℕ) ^ (k.1 + 1) = (3 : ℕ) ^ (l.1 + 1) := by exact_mod_cast heq
                    exact hlk (Fin.ext (Nat.succ.inj (Nat.pow_right_injective (by norm_num) hnat))).symm
                  simp only [hadd_ne, hsub_ne, ↓reduceIte]
                  simp
                · exact (Complex.continuous_re.comp (AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
                · exact (Complex.continuous_re.comp (AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
              · intro h; exact (h (Finset.mem_univ k)).elim
            · intro l _
              exact (Continuous.mul continuous_const
                ((Complex.continuous_re.comp (AddCircle.fourier _).continuous).mul
                  (Complex.continuous_re.comp (AddCircle.fourier _).continuous))).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
      _ = (1 / 2 : ℝ) * rieszEnergy α M := by
            unfold rieszEnergy
            rw [Finset.mul_sum]
  · intro k _
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _))

private lemma integral_rieszSum_rieszMeasure (α : ℝ) (hα : 0 < α) (M : ℕ) :
    ∫ θ : AddCircle (1 : ℝ), rieszSum α M θ ∂(rieszMeasure α hα) =
      (1 / 2 : ℝ) * rieszEnergy α M := by
  unfold rieszSum rieszEnergy
  rw [integral_finset_sum_aux, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_fourier_re_eq, integral_fourier_rieszMeasure,
        Complex.ofReal_re, rieszTargetCoeff_three_pow (Nat.succ_pos _)]
    ring
  · intro k _
    exact (Continuous.mul continuous_const
      (Complex.continuous_re.comp (AddCircle.fourier _).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma integral_rieszSum_var_rieszMeasure (α : ℝ) (hα : 0 < α) (M : ℕ) :
    ∫ θ : AddCircle (1 : ℝ), (rieszSum α M θ - (1 / 2 : ℝ) * rieszEnergy α M) ^ 2
        ∂(rieszMeasure α hα) ≤ rieszEnergy α M := by
  let ν := rieszMeasure α hα
  have hint_sq : Integrable (fun θ => (rieszSum α M θ) ^ 2) ν :=
    ((rieszSum_continuous α M).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_lin : Integrable (fun θ => rieszSum α M θ) ν :=
    (rieszSum_continuous α M).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvar_expand : ∫ θ, (rieszSum α M θ - (1 / 2 : ℝ) * rieszEnergy α M) ^ 2 ∂ν =
      (∫ θ, (rieszSum α M θ) ^ 2 ∂ν) - ((1 / 2 : ℝ) * rieszEnergy α M) ^ 2 := by
    have h1 : ∀ θ, (rieszSum α M θ - (1 / 2 : ℝ) * rieszEnergy α M) ^ 2 =
        (rieszSum α M θ) ^ 2 - rieszEnergy α M * rieszSum α M θ +
          ((1 / 2 : ℝ) * rieszEnergy α M) ^ 2 := fun θ => by ring
    simp_rw [h1]
    have hsub_int : Integrable (fun θ => (rieszSum α M θ) ^ 2 - rieszEnergy α M * rieszSum α M θ) ν :=
      hint_sq.sub (hint_lin.const_mul _)
    rw [integral_add hsub_int (integrable_const _),
        integral_sub hint_sq (hint_lin.const_mul _),
        integral_const_mul, integral_rieszSum_rieszMeasure α hα M, integral_const]
    simp only [ν, probReal_univ, one_smul]
    ring
  rw [hvar_expand]
  -- Expand `∫ (rieszSum α M)^2 ∂ν` into diagonal + off-diagonal terms.
  have hsq_le : ∫ θ, (rieszSum α M θ) ^ 2 ∂ν ≤
      rieszEnergy α M + ((1 / 2 : ℝ) * rieszEnergy α M) ^ 2 := by
    have hexp : ∀ θ : AddCircle (1 : ℝ), (rieszSum α M θ) ^ 2 =
        ∑ k : Fin M, ∑ l : Fin M,
          (rieszCoeff α (k.1 + 1) * rieszCoeff α (l.1 + 1)) *
            ((AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ).re *
              (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re) := by
      intro θ
      unfold rieszSum
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hexp]
    rw [integral_finset_sum_aux]
    · have hterm_le : ∀ k : Fin M,
          ∫ θ, ∑ l : Fin M, (rieszCoeff α (k.1 + 1) * rieszCoeff α (l.1 + 1)) *
            ((AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ).re *
              (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re) ∂ν ≤
          (rieszCoeff α (k.1 + 1)) ^ 2 +
            ∑ l : Fin M, (1 / 4 : ℝ) * (rieszCoeff α (k.1 + 1)) ^ 2 * (rieszCoeff α (l.1 + 1)) ^ 2 := by
        intro k
        rw [integral_finset_sum_aux]
        · have hdiag : ∀ l : Fin M,
              ∫ θ, (rieszCoeff α (k.1 + 1) * rieszCoeff α (l.1 + 1)) *
                ((AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ).re *
                  (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re) ∂ν ≤
              (if l = k then (rieszCoeff α (k.1 + 1)) ^ 2 else 0) +
                (1 / 4 : ℝ) * (rieszCoeff α (k.1 + 1)) ^ 2 * (rieszCoeff α (l.1 + 1)) ^ 2 := by
            intro l
            rw [integral_const_mul]
            by_cases hlk : l = k
            · subst hlk
              simp only [↓reduceIte]
              have hre_le : ∀ θ : AddCircle (1 : ℝ),
                  (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re *
                    (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re ≤ 1 := by
                intro θ
                have hnorm : ‖AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ‖ = 1 := by
                  rw [AddCircle.fourier_apply]; exact Circle.norm_coe _
                have habs : |(AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re| ≤ 1 := by
                  simpa [hnorm] using Complex.abs_re_le_norm (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ)
                rw [← sq, ← sq_abs]
                nlinarith [abs_nonneg (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re]
              have hint_le : ∫ θ, (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re *
                  (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re ∂ν ≤ 1 := by
                calc
                  ∫ θ, (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re *
                      (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re ∂ν
                      ≤ ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) ∂ν := by
                        refine integral_mono ?_ (integrable_const 1) hre_le
                        exact ((Complex.continuous_re.comp (AddCircle.fourier _).continuous).mul
                          (Complex.continuous_re.comp (AddCircle.fourier _).continuous)).integrable_of_hasCompactSupport
                          (HasCompactSupport.of_compactSpace _)
                  _ = 1 := by simp [ν]
              have ha0 : 0 ≤ rieszCoeff α (l.1 + 1) * rieszCoeff α (l.1 + 1) := mul_self_nonneg _
              have h4 : 0 ≤ (1 / 4 : ℝ) * (rieszCoeff α (l.1 + 1)) ^ 2 * (rieszCoeff α (l.1 + 1)) ^ 2 :=
                by positivity
              nlinarith [sq (rieszCoeff α (l.1 + 1))]
            · simp only [hlk, ↓reduceIte, zero_add]
              simp_rw [fourier_re_mul_re]
              rw [integral_const_mul, integral_add]
              · rw [integral_fourier_re_eq, integral_fourier_re_eq,
                    integral_fourier_rieszMeasure, integral_fourier_rieszMeasure,
                    Complex.ofReal_re, Complex.ofReal_re]
                have hne : k.1 + 1 ≠ l.1 + 1 := fun h => hlk (Fin.ext (Nat.succ.inj h)).symm
                have hadd := rieszTargetCoeff_three_pow_add_sub (α := α) (Nat.succ_pos k.1)
                  (Nat.succ_pos l.1) hne 1 (Or.inl rfl)
                have hsub := rieszTargetCoeff_three_pow_add_sub (α := α) (Nat.succ_pos k.1)
                  (Nat.succ_pos l.1) hne (-1) (Or.inr rfl)
                simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hadd hsub
                rw [hadd, hsub]
                exact le_of_eq (by ring)
              · exact (Complex.continuous_re.comp (AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
              · exact (Complex.continuous_re.comp (AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
          calc
            ∑ l : Fin M, ∫ θ, (rieszCoeff α (k.1 + 1) * rieszCoeff α (l.1 + 1)) *
                ((AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ).re *
                  (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re) ∂ν
                ≤ ∑ l : Fin M, ((if l = k then (rieszCoeff α (k.1 + 1)) ^ 2 else 0) +
                    (1 / 4 : ℝ) * (rieszCoeff α (k.1 + 1)) ^ 2 * (rieszCoeff α (l.1 + 1)) ^ 2) :=
                  Finset.sum_le_sum fun l _ => hdiag l
            _ = (rieszCoeff α (k.1 + 1)) ^ 2 +
                  ∑ l : Fin M, (1 / 4 : ℝ) * (rieszCoeff α (k.1 + 1)) ^ 2 *
                    (rieszCoeff α (l.1 + 1)) ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]
                  simp
        · intro l _
          exact (Continuous.mul continuous_const
            ((Complex.continuous_re.comp (AddCircle.fourier _).continuous).mul
              (Complex.continuous_re.comp (AddCircle.fourier _).continuous))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      calc
        ∑ k : Fin M, ∫ θ, ∑ l : Fin M, (rieszCoeff α (k.1 + 1) * rieszCoeff α (l.1 + 1)) *
            ((AddCircle.fourier ((3 : ℤ) ^ (k.1 + 1)) θ).re *
              (AddCircle.fourier ((3 : ℤ) ^ (l.1 + 1)) θ).re) ∂ν
            ≤ ∑ k : Fin M, ((rieszCoeff α (k.1 + 1)) ^ 2 +
                ∑ l : Fin M, (1 / 4 : ℝ) * (rieszCoeff α (k.1 + 1)) ^ 2 *
                  (rieszCoeff α (l.1 + 1)) ^ 2) := Finset.sum_le_sum fun k _ => hterm_le k
        _ = rieszEnergy α M + ((1 / 2 : ℝ) * rieszEnergy α M) ^ 2 := by
              rw [Finset.sum_add_distrib]
              congr 1
              unfold rieszEnergy
              have hfactor : ∀ k : Fin M,
                  ∑ l : Fin M, (1 / 4 : ℝ) * (rieszCoeff α (k.1 + 1)) ^ 2 *
                    (rieszCoeff α (l.1 + 1)) ^ 2 =
                  ((1 / 4 : ℝ) * (rieszCoeff α (k.1 + 1)) ^ 2) *
                    ∑ l : Fin M, (rieszCoeff α (l.1 + 1)) ^ 2 := fun k => by
                rw [Finset.mul_sum]
              simp_rw [hfactor]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              ring
    · intro k _
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
  linarith

/-- For `0 < α < 1 / 2`, the Riesz product measure `ν` is mutually singular with respect to
normalized Haar/volume measure on `AddCircle (1 : ℝ)`. -/
theorem rieszMeasure_mutuallySingular_volume {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    (rieszMeasure α hα0) ⟂ₘ volume := by
  let ν := rieszMeasure α hα0
  have hAtTop := rieszEnergy_tendsto_atTop hα0 hα1
  -- Choose a subsequence `M_k` with `rieszEnergy α (M_k) ≥ 2 ^ k` and `M_k ≥ 1`.
  have hexM : ∀ k : ℕ, ∃ M : ℕ, 1 ≤ M ∧ (2 : ℝ) ^ k ≤ rieszEnergy α M := by
    intro k
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hAtTop.eventually_ge_atTop ((2 : ℝ) ^ k))
    exact ⟨max M₀ 1, le_max_right _ _, hM₀ _ (le_max_left _ _)⟩
  choose M hM1 hME using hexM
  let f : ℕ → AddCircle (1 : ℝ) → ℝ := fun k θ => rieszSum α (M k) θ / rieszEnergy α (M k)
  have hf_meas : ∀ k, Measurable (f k) := fun k =>
    (rieszSum_continuous α (M k)).measurable.div_const _
  -- Show `∑_k ∫ (f k θ)^2 ∂volume < ∞` and `∑_k ∫ (f k θ - 1/2)^2 ∂ν < ∞`.
  have hsum_vol : ∑' k : ℕ, ∫⁻ θ, ENNReal.ofReal ((f k θ) ^ 2) ∂volume < ⊤ := by
    have hterm : ∀ k : ℕ, ∫⁻ θ, ENNReal.ofReal ((f k θ) ^ 2) ∂volume ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      intro k
      have hEpos : 0 < rieszEnergy α (M k) := rieszEnergy_pos (hM1 k)
      have hint : Integrable (fun θ => (f k θ) ^ 2) (volume : Measure (AddCircle (1 : ℝ))) :=
        (((rieszSum_continuous α (M k)).div_const _).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcalc : ∫ θ, (f k θ) ^ 2 ∂volume =
          (1 / (rieszEnergy α (M k)) ^ 2) * ∫ θ, (rieszSum α (M k) θ) ^ 2 ∂volume := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
        simp only [f, div_pow]
        ring
      rw [hcalc, integral_rieszSum_sq_volume]
      have h1 : (1 / (rieszEnergy α (M k)) ^ 2) * ((1 / 2 : ℝ) * rieszEnergy α (M k)) =
          1 / (2 * rieszEnergy α (M k)) := by
        field_simp [hEpos.ne']
      rw [h1]
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc
        1 / (2 * rieszEnergy α (M k)) ≤ 1 / (rieszEnergy α (M k)) := by
          gcongr; linarith
        _ ≤ 1 / (2 : ℝ) ^ k := by gcongr; exact hME k
        _ = (1 / 2 : ℝ) ^ k := by rw [one_div, one_div, inv_pow]
    calc
      ∑' k : ℕ, ∫⁻ θ, ENNReal.ofReal ((f k θ) ^ 2) ∂volume
          ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hsum_nu : ∑' k : ℕ, ∫⁻ θ, ENNReal.ofReal ((f k θ - 1 / 2) ^ 2) ∂ν < ⊤ := by
    have hterm : ∀ k : ℕ, ∫⁻ θ, ENNReal.ofReal ((f k θ - 1 / 2) ^ 2) ∂ν ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      intro k
      have hEpos : 0 < rieszEnergy α (M k) := rieszEnergy_pos (hM1 k)
      have hint : Integrable (fun θ => (f k θ - 1 / 2) ^ 2) ν :=
        ((((rieszSum_continuous α (M k)).div_const _).sub continuous_const).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcalc : ∫ θ, (f k θ - 1 / 2) ^ 2 ∂ν =
          (1 / (rieszEnergy α (M k)) ^ 2) *
            ∫ θ, (rieszSum α (M k) θ - (1 / 2 : ℝ) * rieszEnergy α (M k)) ^ 2 ∂ν := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
        simp only [f]
        field_simp [hEpos.ne']
      rw [hcalc]
      have hle := integral_rieszSum_var_rieszMeasure α hα0 (M k)
      calc
        (1 / (rieszEnergy α (M k)) ^ 2) *
            ∫ θ, (rieszSum α (M k) θ - (1 / 2 : ℝ) * rieszEnergy α (M k)) ^ 2 ∂ν
            ≤ (1 / (rieszEnergy α (M k)) ^ 2) * rieszEnergy α (M k) := by gcongr
        _ = 1 / rieszEnergy α (M k) := by field_simp [hEpos.ne']
        _ ≤ 1 / (2 : ℝ) ^ k := by gcongr; exact hME k
        _ = (1 / 2 : ℝ) ^ k := by rw [one_div, one_div, inv_pow]
    calc
      ∑' k : ℕ, ∫⁻ θ, ENNReal.ofReal ((f k θ - 1 / 2) ^ 2) ∂ν
          ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- By Tonelli, the nonnegative series converge a.e., so the terms tend to `0` a.e.
  have hlt_vol : ∫⁻ θ, ∑' k : ℕ, ENNReal.ofReal ((f k θ) ^ 2) ∂volume < ⊤ := by
    have hts := lintegral_tsum (μ := (volume : Measure (AddCircle (1 : ℝ))))
      (f := fun k θ => ENNReal.ofReal ((f k θ) ^ 2))
      (fun k => (ENNReal.measurable_ofReal.comp ((hf_meas k).pow_const 2)).aemeasurable)
    rw [hts]
    exact hsum_vol
  have hlt_nu : ∫⁻ θ, ∑' k : ℕ, ENNReal.ofReal ((f k θ - 1 / 2) ^ 2) ∂ν < ⊤ := by
    have hts := lintegral_tsum (μ := ν)
      (f := fun k θ => ENNReal.ofReal ((f k θ - 1 / 2) ^ 2))
      (fun k => (ENNReal.measurable_ofReal.comp (((hf_meas k).sub measurable_const).pow_const 2)).aemeasurable)
    rw [hts]
    exact hsum_nu
  have hae_vol : ∀ᵐ θ ∂(volume : Measure (AddCircle (1 : ℝ))),
      Tendsto (fun k => f k θ) atTop (nhds 0) := by
    filter_upwards [ae_lt_top (Measurable.tsum fun k =>
      ENNReal.measurable_ofReal.comp ((hf_meas k).pow_const 2)) hlt_vol.ne] with θ hθ
    have htsum_ne : (∑' k : ℕ, ENNReal.ofReal ((f k θ) ^ 2)) ≠ ⊤ := hθ.ne
    have ht0 : Tendsto (fun k => ENNReal.ofReal ((f k θ) ^ 2)) atTop (nhds 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top htsum_ne
    have hsq0 : Tendsto (fun k => (f k θ) ^ 2) atTop (nhds 0) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
      simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using h1
    rw [Metric.tendsto_atTop] at hsq0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq0 (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero]
    nlinarith [sq_abs (f k θ), abs_nonneg (f k θ)]
  have hae_nu : ∀ᵐ θ ∂ν, Tendsto (fun k => f k θ) atTop (nhds (1 / 2)) := by
    filter_upwards [ae_lt_top (Measurable.tsum fun k =>
      ENNReal.measurable_ofReal.comp (((hf_meas k).sub measurable_const).pow_const 2)) hlt_nu.ne]
      with θ hθ
    have htsum_ne : (∑' k : ℕ, ENNReal.ofReal ((f k θ - 1 / 2) ^ 2)) ≠ ⊤ := hθ.ne
    have ht0 : Tendsto (fun k => ENNReal.ofReal ((f k θ - 1 / 2) ^ 2)) atTop (nhds 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top htsum_ne
    have hsq0 : Tendsto (fun k => (f k θ - 1 / 2) ^ 2) atTop (nhds 0) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
      simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using h1
    rw [Metric.tendsto_atTop] at hsq0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq0 (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq]
    nlinarith [sq_abs (f k θ - 1 / 2), abs_nonneg (f k θ - 1 / 2)]
  -- Build an explicit measurable separating set `S = {θ | ∀ m, ∃ N, ∀ k ≥ N, |f k θ| < 1 / (m + 1)}`.
  let S : Set (AddCircle (1 : ℝ)) :=
    ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k ≥ N, {θ | |f k θ| < (1 : ℝ) / (m + 1)}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (continuous_abs.measurable.comp (hf_meas k)) measurable_const
  have hS_iff : ∀ θ, θ ∈ S ↔ Tendsto (fun k => f k θ) atTop (nhds 0) := by
    intro θ
    simp only [S, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [Metric.tendsto_atTop]
    constructor
    · intro h ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero]
      exact lt_trans (hN k hk) hm
    · intro h m
      obtain ⟨N, hN⟩ := h ((1 : ℝ) / (m + 1)) (by positivity)
      refine ⟨N, fun k hk => ?_⟩
      simpa [Real.dist_eq] using hN k hk
  refine ⟨S, hS_meas, ?_, ?_⟩
  · -- `ν S = 0` because `ν`-a.e. `f k θ → 1/2 ≠ 0`.
    have hdisj : S ⊆ {θ | ¬ Tendsto (fun k => f k θ) atTop (nhds (1 / 2))} := by
      intro θ hθ hhalf
      have hzero := (hS_iff θ).mp hθ
      have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hzero hhalf
      norm_num at heq
    exact measure_mono_null hdisj hae_nu
  · -- `volume Sᶜ = 0` because `volume`-a.e. `f k θ → 0`.
    have hsub : Sᶜ ⊆ {θ | ¬ Tendsto (fun k => f k θ) atTop (nhds 0)} := by
      intro θ hθ hzero
      exact hθ ((hS_iff θ).mpr hzero)
    exact measure_mono_null hsub hae_vol

/-! ### 6. Product Riesz spectral measure `σ_dec = ν^{⊗ r}` on `Torus r` -/

/-- The `r`-fold product Riesz spectral measure `σ_dec = ν^{⊗ r}` on `Torus r`. -/
noncomputable def rieszProductMeasure (α : ℝ) (hα : 0 < α) (r : ℕ) : Measure (Torus r) :=
  Measure.pi (fun _ : Fin r => rieszMeasure α hα)

instance rieszProductMeasure_isProbabilityMeasure (α : ℝ) (hα : 0 < α) (r : ℕ) :
    IsProbabilityMeasure (rieszProductMeasure α hα r) := by
  unfold rieszProductMeasure
  infer_instance

/-- Exact Fourier coefficients of `σ_dec = ν^{⊗ r}` on `Torus r`. -/
theorem fourierCoeffTorus_rieszProductMeasure (α : ℝ) (hα : 0 < α) {r : ℕ} (w : Fin r → ℤ) :
    fourierCoeffTorus (rieszProductMeasure α hα r) w =
      ∏ c : Fin r, (rieszTargetCoeff α (w c) : ℂ) := by
  unfold fourierCoeffTorus torusChar rieszProductMeasure
  have hchar : (fun θ : Torus r => ∏ c : Fin r, (AddCircle.toCircle (w c • θ c) : ℂ)) =
      fun θ : Torus r => ∏ c : Fin r, AddCircle.fourier (w c) (θ c) := by
    ext θ; rfl
  rw [hchar, integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  exact integral_fourier_rieszMeasure α hα (w c)

/-- `σ_dec` is symmetric under `θ ↦ -θ`. -/
theorem rieszProductMeasure_map_neg (α : ℝ) (hα : 0 < α) (r : ℕ) :
    (rieszProductMeasure α hα r).map Neg.neg = rieszProductMeasure α hα r := by
  unfold rieszProductMeasure
  have hneg : (Neg.neg : Torus r → Torus r) = fun θ c => -θ c := rfl
  rw [hneg]
  have hmap := (Measure.pi_map_pi (μ := fun _ : Fin r => rieszMeasure α hα)
    (f := fun _ : Fin r => (Neg.neg : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)))
    (fun _ => continuous_neg.aemeasurable)).symm
  rw [← hmap]
  simp_rw [rieszMeasure_map_neg α hα]

/-- `σ_dec` has real, even Fourier coefficients. -/
lemma fourierCoeffTorus_rieszProductMeasure_neg (α : ℝ) (hα : 0 < α) {r : ℕ} (w : Fin r → ℤ) :
    fourierCoeffTorus (rieszProductMeasure α hα r) (-w) =
      fourierCoeffTorus (rieszProductMeasure α hα r) w := by
  rw [fourierCoeffTorus_rieszProductMeasure, fourierCoeffTorus_rieszProductMeasure]
  refine Finset.prod_congr rfl fun c _ => ?_
  simp [rieszTargetCoeff_neg]

/-- `σ_dec` satisfies `HasLogSpectralDecay` with exponent `α`. -/
theorem rieszProductMeasure_hasLogSpectralDecay {α : ℝ} (hα : 0 < α) (r : ℕ) :
    HasLogSpectralDecay (rieszProductMeasure α hα r) (max 1 ((2 * Real.log 3) ^ α)) α := by
  refine ⟨hα, le_trans zero_le_one (le_max_left _ _), fun w => ?_⟩
  rw [fourierCoeffTorus_rieszProductMeasure, norm_prod]
  by_cases hr : r = 0
  · subst hr
    simp only [Finset.univ_eq_empty, Finset.prod_empty, vecSupNorm, Finset.sup_empty,
      bot_eq_zero, Nat.cast_zero, add_zero]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h1 : 1 ≤ (Real.log 2) ^ (-α) := by
      calc
        (1 : ℝ) = (1 : ℝ) ^ (-α) := (Real.one_rpow _).symm
        _ ≤ (Real.log 2) ^ (-α) := Real.rpow_le_rpow_of_nonpos hlog2_pos hlog2_le1 (by linarith)
    calc
      (1 : ℝ) ≤ 1 * (Real.log 2) ^ (-α) := by linarith
      _ ≤ max 1 ((2 * Real.log 3) ^ α) * (Real.log 2) ^ (-α) := by
        gcongr; exact le_max_left _ _
  · have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hr⟩, Finset.mem_univ _⟩
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun c : Fin r => (w c).natAbs)
    have hsup : vecSupNorm w = (w c₀).natAbs := hc₀
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun c : Fin r => ‖(rieszTargetCoeff α (w c) : ℂ)‖) (Finset.mem_univ c₀)
    rw [← hsplit]
    have hrest : ∏ c ∈ Finset.univ.erase c₀, ‖(rieszTargetCoeff α (w c) : ℂ)‖ ≤ 1 :=
      prod_le_one_of_nonneg _ _ (fun c _ => norm_nonneg _) (fun c _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rieszTargetCoeff_nonneg _)]
        exact rieszTargetCoeff_le_one hα _)
    calc
      ‖(rieszTargetCoeff α (w c₀) : ℂ)‖ *
          ∏ c ∈ Finset.univ.erase c₀, ‖(rieszTargetCoeff α (w c) : ℂ)‖
          ≤ ‖(rieszTargetCoeff α (w c₀) : ℂ)‖ * 1 := by gcongr
      _ = |rieszTargetCoeff α (w c₀)| := by
          rw [mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ max 1 ((2 * Real.log 3) ^ α) * (Real.log (2 + ((w c₀).natAbs : ℝ))) ^ (-α) :=
          rieszTargetCoeff_log_decay hα (w c₀)
      _ = max 1 ((2 * Real.log 3) ^ α) * (Real.log (2 + (vecSupNorm w : ℝ))) ^ (-α) := by
          rw [hsup]

/-- For `0 < α < 1 / 2` and `r ≥ 1`, `σ_dec = ν^{⊗ r}` is mutually singular with respect to
normalized Haar/volume measure on `Torus r`. -/
theorem rieszProductMeasure_mutuallySingular_volume {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {r : ℕ} (hr : 1 ≤ r) :
    (rieszProductMeasure α hα0 r) ⟂ₘ volume := by
  obtain ⟨S, hS_meas, hS_nu, hS_vol⟩ := rieszMeasure_mutuallySingular_volume hα0 hα1
  let c₀ : Fin r := ⟨0, hr⟩
  let E : Set (Torus r) := (fun θ : Torus r => θ c₀) ⁻¹' S
  have hE_meas : MeasurableSet E := hS_meas.preimage (measurable_pi_apply c₀)
  refine ⟨E, hE_meas, ?_, ?_⟩
  · -- `σ_dec E = ν S = 0`.
    have hE_eq : E = Set.univ.pi (fun c : Fin r => if c = c₀ then S else Set.univ) := by
      ext θ
      simp only [E, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h c
        split_ifs with hc
        · subst hc; exact h
        · trivial
      · intro h
        simpa using h c₀
    rw [hE_eq, rieszProductMeasure, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
    simp [hS_nu]
  · -- `volume Eᶜ = volume Sᶜ = 0`.
    have hEc_eq : Eᶜ = Set.univ.pi (fun c : Fin r => if c = c₀ then Sᶜ else Set.univ) := by
      ext θ
      simp only [E, Set.mem_compl_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h c
        split_ifs with hc
        · subst hc; exact h
        · trivial
      · intro h
        simpa using h c₀
    rw [hEc_eq]
    have hvol_pi : (volume : Measure (Torus r)) = Measure.pi (fun _ : Fin r => volume) := rfl
    rw [hvol_pi, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
    simp [hS_vol]

end BoxGowers
