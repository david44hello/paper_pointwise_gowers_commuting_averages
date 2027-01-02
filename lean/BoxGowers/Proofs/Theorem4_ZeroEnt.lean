/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Proofs.Theorem2_Halfspace
public import BoxGowers.Proofs.Theorem4a_QuasigroupCA
public import BoxGowers.Proofs.Theorem4b_AlgebraicCore

/-!
# BoxGowers.Proofs.Theorem4_ZeroEnt — Complete Formalization of Theorem 4 (`thm:zeroent`)

Assembles the full statements of Theorem 4 of the paper:
1. Uniform-limit extension of `[Leibman]` from basic nilsequences to all nilsequences
   (`leibman_nilsequence_converges`).
2. **Theorem 4(a)** — Natural extensions of commuting endomorphisms and nonlinear cellular
   automata:
   - `theorem4a_natural_extension_untwisted` and `theorem4a_natural_extension_twisted`
   - `theorem4a_exact_convergence`
   - `theorem4a_quasigroup_ca_summary`
3. **Theorem 4(b)** — Principal algebraic `ℤ^d`-actions and Ledrappier's three-dot system:
   - `theorem4b_principal_algebraic_untwisted` and `theorem4b_principal_algebraic_twisted`
   - `theorem4b_ledrappier_extension_reduction_untwisted`,
     `theorem4b_ledrappier_extension_reduction_twisted`,
     and `theorem4b_ledrappier_extension_reduction`
   - `theorem4b_ledrappier_square_convergence`
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

set_option warn.classDefReducibility false

namespace BoxGowers

/-! ### 1. Uniform-limit extension of `[Leibman]` and elementary average helpers -/

private lemma sum_Icc_nat_eq_int (w : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, w (n : ℤ) = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n := by
  refine Finset.sum_nbij (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro a _ b _ h
    exact Nat.cast_injective h
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨k.toNat, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · dsimp only
      omega
  · intro _ _; rfl

/-- **Uniform-limit extension of `[Leibman]`**:
if every basic `s`-step nilsequence has a convergent Cesàro average, then every nilsequence
(uniform limit of basic nilsequences) has a convergent Cesàro average. -/
theorem leibman_nilsequence_converges
    (hLeib : LeibmanNilsequenceConvergence)
    {w : ℤ → ℂ} (hw : IsNilsequence w) :
    ∃ L : ℂ, Tendsto (fun N : ℕ =>
      ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n) atTop (nhds L) := by
  rcases hw with ⟨s, _, hw_approx⟩
  let avg : (ℤ → ℂ) → ℕ → ℂ := fun u N =>
    ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), u n
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨v, hv_basic, hv_dist⟩ := hw_approx (ε / 3) (by linarith)
  obtain ⟨Lv, hLv⟩ := hLeib s v hv_basic
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hLv.cauchySeq (ε / 3) (by linarith)
  have hdiff : ∀ N : ℕ, 1 ≤ N → dist (avg w N) (avg v N) ≤ ε / 3 := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [dist_eq_norm]
    have hsub : avg w N - avg v N =
        ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (w n - v n) := by
      simp only [avg, ← mul_sub, Finset.sum_sub_distrib]
    rw [hsub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (w n - v n)‖
        ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖w n - v n‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (ε / 3) := by
          gcongr with n _
          exact (hv_dist n).le
      _ = (1 / (N : ℝ)) * ((N : ℝ) * (ε / 3)) := by
          simp
      _ = ε / 3 := by
          field_simp [hNpos.ne']
  refine ⟨max N₀ 1, fun m hm n hn => ?_⟩
  have hm0 : N₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have h1 := hdiff m hm1
  have h2 := hN₀ m hm0 n hn0
  have h3 := hdiff n hn1
  have htri1 := dist_triangle (avg w m) (avg v m) (avg w n)
  have htri2 := dist_triangle (avg v m) (avg v n) (avg w n)
  rw [dist_comm (avg v n) (avg w n)] at htri2
  linarith

private lemma multAvg_add_seq (w : ℕ → ℂ) (g₁ g₂ : ℤ → ℂ) (N : ℕ) :
    multAvg w (fun n => g₁ n + g₂ n) N = multAvg w g₁ N + multAvg w g₂ N := by
  unfold multAvg
  split_ifs
  · simp
  · simp_rw [mul_add, Finset.sum_add_distrib, mul_add]

private lemma multAvg_const_mul_seq (w : ℕ → ℂ) (c : ℂ) (g : ℤ → ℂ) (N : ℕ) :
    multAvg w (fun n => c * g n) N = c * multAvg w g N := by
  unfold multAvg
  split_ifs
  · simp
  · have hsum : ∑ n ∈ Finset.Icc 1 N, w n * (c * g (n : ℤ)) =
        c * ∑ n ∈ Finset.Icc 1 N, w n * g (n : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsum]; ring

private lemma multAvg_finset_sum_seq {ι : Type*} (s : Finset ι) (w : ℕ → ℂ)
    (g : ι → ℤ → ℂ) (N : ℕ) :
    multAvg w (fun n => ∑ i ∈ s, g i n) N = ∑ i ∈ s, multAvg w (g i) N := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold multAvg
    split_ifs <;> simp
  | @insert a s ha ih =>
    have hfn : (fun n => ∑ i ∈ insert a s, g i n) =
        fun n => g a n + ∑ i ∈ s, g i n := funext fun n => Finset.sum_insert ha
    rw [hfn, multAvg_add_seq, ih, Finset.sum_insert ha]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℂ)
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ∑ i ∈ s, u i N) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfn : (fun N : ℕ => ∑ i ∈ insert a s, u i N) =
        fun N : ℕ => u a N + ∑ i ∈ s, u i N := funext fun N => Finset.sum_insert ha
    rw [hfn]
    have ha' := hu a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi => hu i (Finset.mem_insert_of_mem hi)
    simpa using ha'.add hs'

private lemma multAvg_const_indicator (w : ℤ → ℂ) (c : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    multAvg (fun n => w (n : ℤ)) (fun n => if 1 ≤ n then c else 0) N =
      (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n) * c := by
  have hN0 : N ≠ 0 := by omega
  unfold multAvg
  simp only [hN0, ↓reduceIte]
  have hsum : ∑ n ∈ Finset.Icc 1 N, w (n : ℤ) * (if 1 ≤ (n : ℤ) then c else 0) =
      (∑ n ∈ Finset.Icc 1 N, w (n : ℤ)) * c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : (1 : ℤ) ≤ (n : ℤ) := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    simp [hn1]
  rw [hsum, sum_Icc_nat_eq_int, mul_assoc]

private lemma fin_prod_sub_prod_eq_sum {n : ℕ} (a b : Fin n → ℂ) :
    (∏ m : Fin n, a m) - (∏ m : Fin n, b m) =
      ∑ l : Fin n, ∏ m : Fin n,
        (if m.1 < l.1 then b m else if m = l then a l - b l else a m) := by
  let P : ℕ → ℂ := fun r => ∏ m : Fin n, if m.1 < r then b m else a m
  have hP0 : P 0 = ∏ m : Fin n, a m := by simp [P]
  have hPn : P n = ∏ m : Fin n, b m :=
    Finset.prod_congr rfl fun m _ => by simp [m.isLt]
  rw [← hP0, ← hPn, ← Finset.sum_range_sub' P n, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : P l.1 = a l * ∏ m ∈ Finset.univ.erase l, (if m.1 < l.1 then b m else a m) := by
    have h := (Finset.mul_prod_erase Finset.univ
      (fun m : Fin n => if m.1 < l.1 then b m else a m) (Finset.mem_univ l)).symm
    simpa [P] using h
  have h2 : P (l.1 + 1) = b l * ∏ m ∈ Finset.univ.erase l, (if m.1 < l.1 then b m else a m) := by
    have h := (Finset.mul_prod_erase Finset.univ
      (fun m : Fin n => if m.1 < l.1 + 1 then b m else a m) (Finset.mem_univ l)).symm
    rw [show P (l.1 + 1) = _ from h]
    simp only [Nat.lt_succ_self, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m.1 ≠ l.1 := fun heq => Finset.ne_of_mem_erase hm (Fin.ext heq)
    have hiff : m.1 < l.1 + 1 ↔ m.1 < l.1 := by omega
    simp [hiff]
  have h3 : (∏ m : Fin n, if m.1 < l.1 then b m else if m = l then a l - b l else a m) =
      (a l - b l) * ∏ m ∈ Finset.univ.erase l, (if m.1 < l.1 then b m else a m) := by
    have h := (Finset.mul_prod_erase Finset.univ
      (fun m : Fin n => if m.1 < l.1 then b m else if m = l then a l - b l else a m)
      (Finset.mem_univ l)).symm
    rw [h]
    simp only [lt_irrefl, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m ≠ l := Finset.ne_of_mem_erase hm
    simp [hne]
  rw [h1, h2, h3, sub_mul]

private lemma condExp_eq_zero_of_trivial_sigma {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {m : MeasurableSpace X}
    (hm : m ≤ mX) (htriv : ∀ E : Set X, MeasurableSet[m] E → μ E = 0 ∨ μ E = 1)
    {g : X → ℂ} (hg_int : Integrable g μ) (hg_zero : ∫ x, g x ∂μ = 0) :
    μ[g | m] =ᵐ[μ] 0 := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hg_int
    (fun _ _ _ => integrableOn_zero) ?_ stronglyMeasurable_const.aestronglyMeasurable
  intro E hE _
  simp only [Pi.zero_apply, integral_zero]
  rcases htriv E hE with h0 | h1
  · rw [setIntegral_measure_zero _ h0]
  · have hEc : μ Eᶜ = 0 := by
      rw [measure_compl (hm E hE) (measure_ne_top μ E), measure_univ, h1, tsub_self]
    have hE_univ : E =ᵐ[μ] Set.univ := by
      rw [ae_eq_set]
      exact ⟨by simp, by simpa [Set.sdiff_eq] using hEc⟩
    rw [setIntegral_congr_set hE_univ, setIntegral_univ, hg_zero]

/-! ### 2. Theorem 4(a) — Natural extensions, exact convergence, and quasigroup CA summary -/

/-- **Theorem 4(a) — Untwisted tail reduction on commuting extensions of a natural extension.** -/
theorem theorem4a_natural_extension_untwisted
    {X₀ : Type*} [mX₀ : MeasurableSpace X₀] {μ₀ : Measure X₀}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    {μt : Measure (NaturalExtSpace Φ)}
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    {k : ℕ} (sys : CommutingMPS Y μY (k + 1))
    (π : Y → NaturalExtSpace Φ) (hπ : Measurable π)
    (hπ_mp : MeasurePreserving π μY μt)
    (hπ0_mp : MeasurePreserving (natExtProj (Φ := Φ) 0) μt μ₀)
    (a : Fin (k + 1) → ℤ) (l : Fin (k + 1))
    (hl0 : a l ≠ 0) (hldist : ∀ m : Fin (k + 1), m ≠ l → a l ≠ a m)
    (h : Fin (k + 1) → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hlift : ∀ (m : Fin (k + 1)) (y : Y),
      π (sys.T m y) = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) (π y)))
    (fl : NaturalExtSpace Φ → ℂ) (hfl_meas : Measurable fl)
    (hfl_bdd : ∃ C : ℝ, ∀ x, ‖fl x‖ ≤ C)
    (hfl_tail : μt[fl | MeasurableSpace.comap (natExtProj 0) (endoTailSigma Φ)] =ᵐ[μt] 0)
    (f : Fin (k + 1) → Y → ℂ) (hf_slot : f l = fl ∘ π)
    (hf_meas : ∀ m, m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m, m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hHK : HostKraLocalCriterion) :
    (∀ᵐ y ∂μY,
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
        atTop (nhds 0)) := by
  have : IsProbabilityMeasure μt := by rw [← hπ_mp.map_eq]; infer_instance
  let ℱ := natExtFiltration Φ hΦ sys π hπ a h hcomm hlift
  have hfl_int : Integrable fl μt := by
    obtain ⟨C, hC⟩ := hfl_bdd
    exact Integrable.of_bound hfl_meas.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun x => le_trans (hC x) (le_max_left _ _))
  have hact : (fun m : Fin (k + 1) => (commutingMPSAction sys).act (stdGen (k + 1) m)) = sys.T :=
    funext (commutingMPSAction_stdGen sys)
  have hres := theorem2b_tail_reduction_untwisted
    (commutingMPSAction sys) (stdGen (k + 1)) l (negWeightedHom a)
    (negWeightedHom_isLTransverse a l hl0 hldist) ℱ f
    (fun m => by
      by_cases hm : m = l
      · subst hm; rw [hf_slot]; exact hfl_meas.comp hπ
      · exact hf_meas m hm)
    (fun m => by
      by_cases hm : m = l
      · subst hm; rw [hf_slot]
        obtain ⟨C, hC⟩ := hfl_bdd
        exact ⟨C, fun y => hC (π y)⟩
      · exact hf_bdd m hm)
    (by
      rw [hf_slot, natExtFiltration_join]
      exact hfl_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl))
    (by
      rw [hf_slot]
      exact natExtFiltration_condExp_tail_eq_zero Φ hΦ sys π hπ hπ_mp hπ0_mp a h hcomm hlift
        fl hfl_int hfl_tail)
    hHK
  simpa [hact] using hres

/-- **Theorem 4(a) — One-ratio unitary-cocycle twisted tail reduction on commuting extensions
of a natural extension.** -/
theorem theorem4a_natural_extension_twisted
    {X₀ : Type*} [mX₀ : MeasurableSpace X₀] {μ₀ : Measure X₀}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    {μt : Measure (NaturalExtSpace Φ)}
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    {k d₀ : ℕ} (sys : CommutingMPS Y μY (k + 1))
    (π : Y → NaturalExtSpace Φ) (hπ : Measurable π)
    (hπ_mp : MeasurePreserving π μY μt)
    (hπ0_mp : MeasurePreserving (natExtProj (Φ := Φ) 0) μt μ₀)
    (a : Fin (k + 1) → ℤ) (l i j : Fin (k + 1))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hl0 : a l ≠ 0) (hldist : ∀ m : Fin (k + 1), m ≠ l → a l ≠ a m)
    (h : Fin (k + 1) → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hlift : ∀ (m : Fin (k + 1)) (y : Y),
      π (sys.T m y) = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) (π y)))
    (A : Y → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A)
    (a₀ b₀ : Fin d₀)
    (fl : NaturalExtSpace Φ → ℂ) (hfl_meas : Measurable fl)
    (hfl_bdd : ∃ C : ℝ, ∀ x, ‖fl x‖ ≤ C)
    (hfl_tail : μt[fl | MeasurableSpace.comap (natExtProj 0) (endoTailSigma Φ)] =ᵐ[μt] 0)
    (f : Fin (k + 1) → Y → ℂ) (hf_slot : f l = fl ∘ π)
    (hf_meas : ∀ m, m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m, m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hHK : HostKraLocalCriterion) :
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
        atTop (nhds 0)) := by
  have : IsProbabilityMeasure μt := by rw [← hπ_mp.map_eq]; infer_instance
  let ℱ := natExtFiltration Φ hΦ sys π hπ a h hcomm hlift
  have hfl_int : Integrable fl μt := by
    obtain ⟨C, hC⟩ := hfl_bdd
    exact Integrable.of_bound hfl_meas.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun x => le_trans (hC x) (le_max_left _ _))
  have hact : (fun m : Fin (k + 1) => (commutingMPSAction sys).act (stdGen (k + 1) m)) = sys.T :=
    funext (commutingMPSAction_stdGen sys)
  have hres := theorem2b_tail_reduction_twisted
    (commutingMPSAction sys) (stdGen (k + 1)) l i j hij hil hjl (negWeightedHom a)
    (negWeightedHom_isLTransverse a l hl0 hldist) ℱ A hA a₀ b₀ f
    (fun m => by
      by_cases hm : m = l
      · subst hm; rw [hf_slot]; exact hfl_meas.comp hπ
      · exact hf_meas m hm)
    (fun m => by
      by_cases hm : m = l
      · subst hm; rw [hf_slot]
        obtain ⟨C, hC⟩ := hfl_bdd
        exact ⟨C, fun y => hC (π y)⟩
      · exact hf_bdd m hm)
    (by
      rw [hf_slot, natExtFiltration_join]
      exact hfl_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl))
    (by
      rw [hf_slot]
      exact natExtFiltration_condExp_tail_eq_zero Φ hΦ sys π hπ hπ_mp hπ0_mp a h hcomm hlift
        fl hfl_int hfl_tail)
    hHK
  simpa [hact] using hres

/-- **Theorem 4(a) — Simultaneous nilsequence convergence on exact natural extensions.**
When `Φ` is exact and `a_0, ..., a_k ∈ ℤ \ {0}` are pairwise distinct, on a single conull set
every nilsequence `w` has convergent Cesàro average `Lw` and the weighted multiple average
converges to `Lw * ∏ m, ∫ f_m dμt`. -/
theorem theorem4a_exact_convergence
    {X₀ : Type*} [mX₀ : MeasurableSpace X₀] {μ₀ : Measure X₀}
    (Φ : X₀ → X₀) (hΦ : Measurable Φ)
    {μt : Measure (NaturalExtSpace Φ)} [IsProbabilityMeasure μt]
    (hπ0_mp : MeasurePreserving (natExtProj (Φ := Φ) 0) μt μ₀)
    (hexact : ∀ E : Set X₀, MeasurableSet[endoTailSigma Φ] E → μ₀ E = 0 ∨ μ₀ E = 1)
    {k : ℕ} (sys : CommutingMPS (NaturalExtSpace Φ) μt (k + 1))
    (a : Fin (k + 1) → ℤ) (ha_ne : ∀ m, a m ≠ 0) (ha_inj : Function.Injective a)
    (h : Fin (k + 1) → (X₀ ≃ᵐ X₀)) (hcomm : ∀ m x, Φ (h m x) = h m (Φ x))
    (hsys : ∀ (m : Fin (k + 1)) (x : NaturalExtSpace Φ),
      sys.T m x = natExtLiftAut (h m) (hcomm m) (((natExtPhi Φ).toEquiv ^ a m) x))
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
  let c : Fin (k + 1) → ℂ := fun m => ∫ y, f m y ∂μt
  let F : Fin (k + 1) → Fin (k + 1) → NaturalExtSpace Φ → ℂ := fun l m =>
    if m.1 < l.1 then fun _ => c m
    else if m = l then fun y => f l y - c l
    else f m
  have htail_le : MeasurableSpace.comap (natExtProj (Φ := Φ) 0) (endoTailSigma Φ) ≤
      (inferInstance : MeasurableSpace (NaturalExtSpace Φ)) :=
    (MeasurableSpace.comap_mono (endoTailSigma_le Φ)).trans (measurable_natExtProj 0).comap_le
  have htail_triv : ∀ E : Set (NaturalExtSpace Φ),
      MeasurableSet[MeasurableSpace.comap (natExtProj (Φ := Φ) 0) (endoTailSigma Φ)] E →
      μt E = 0 ∨ μt E = 1 := by
    rintro _ ⟨A, hA, rfl⟩
    rw [hπ0_mp.measure_preimage (endoTailSigma_le Φ A hA).nullMeasurableSet]
    exact hexact A hA
  have hvanish : ∀ l : Fin (k + 1), ∀ᵐ x ∂μt, ∀ w : ℤ → ℂ, IsNilsequence w →
      Tendsto (fun N : ℕ => multAvg (fun n => w (n : ℤ)) (prodSeq sys.T (F l) x) N)
        atTop (nhds 0) := by
    intro l
    have hfl_int : Integrable (f l) μt := by
      obtain ⟨C, hC⟩ := hf_bdd l
      exact Integrable.of_bound (hf_meas l).aestronglyMeasurable (max C 0)
        (ae_of_all _ fun x => le_trans (hC x) (le_max_left _ _))
    have hg_meas : Measurable (fun y : NaturalExtSpace Φ => f l y - c l) :=
      (hf_meas l).sub measurable_const
    have hg_bdd : ∃ C : ℝ, ∀ x, ‖f l x - c l‖ ≤ C := by
      obtain ⟨C, hC⟩ := hf_bdd l
      exact ⟨C + ‖c l‖, fun x => le_trans (norm_sub_le _ _) (add_le_add (hC x) le_rfl)⟩
    have hg_int : Integrable (fun y : NaturalExtSpace Φ => f l y - c l) μt :=
      hfl_int.sub (integrable_const (c l))
    have hg_zero : ∫ y, (f l y - c l) ∂μt = 0 := by
      rw [integral_sub hfl_int (integrable_const (c l))]
      simp [c]
    have hg_tail : μt[fun y => f l y - c l |
        MeasurableSpace.comap (natExtProj 0) (endoTailSigma Φ)] =ᵐ[μt] 0 :=
      condExp_eq_zero_of_trivial_sigma htail_le htail_triv hg_int hg_zero
    have hslot : F l l = (fun y => f l y - c l) ∘ id := by
      funext y; simp [F]
    have hres := theorem4a_natural_extension_untwisted Φ hΦ sys id measurable_id
      (MeasurePreserving.id μt) hπ0_mp a l (ha_ne l)
      (fun m hm heq => hm (ha_inj heq.symm)) h hcomm hsys
      (fun y => f l y - c l) hg_meas hg_bdd hg_tail (F l) hslot
      (fun m hm => by
        dsimp only [F]
        split_ifs
        · exact measurable_const
        · exact hf_meas m)
      (fun m hm => by
        dsimp only [F]
        split_ifs
        · exact ⟨‖c m‖, fun _ => le_rfl⟩
        · exact hf_bdd m)
      hHK
    filter_upwards [hres.1] with x hx
    exact hx.2
  filter_upwards [ae_all_iff.mpr hvanish] with x hx w hw
  obtain ⟨Lw, hLw⟩ := leibman_nilsequence_converges hLeib hw
  refine ⟨Lw, hLw, ?_⟩
  have hdecomp : ∀ n : ℤ,
      prodSeq sys.T f x n =
        (if 1 ≤ n then ∏ m : Fin (k + 1), c m else 0) +
          ∑ l : Fin (k + 1), prodSeq sys.T (F l) x n := by
    intro n
    unfold prodSeq
    split_ifs with hn
    · have htel := fin_prod_sub_prod_eq_sum
        (fun m : Fin (k + 1) => f m (zpowMap (sys.T m) n x)) c
      have hrhs : ∑ l : Fin (k + 1), ∏ m : Fin (k + 1), F l m (zpowMap (sys.T m) n x) =
          ∑ l : Fin (k + 1), ∏ m : Fin (k + 1),
            (if m.1 < l.1 then c m
              else if m = l then f l (zpowMap (sys.T l) n x) - c l
              else f m (zpowMap (sys.T m) n x)) := by
        refine Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun m _ => ?_
        dsimp only [F]
        split_ifs with h1 h2
        · rfl
        · subst h2; rfl
        · rfl
      rw [hrhs, ← htel]
      ring
    · simp
  have havg_eq : ∀ᶠ N : ℕ in atTop,
      multAvg (fun n => w (n : ℤ)) (prodSeq sys.T f x) N =
        (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n) *
          (∏ m : Fin (k + 1), c m) +
        ∑ l : Fin (k + 1), multAvg (fun n => w (n : ℤ)) (prodSeq sys.T (F l) x) N := by
    refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    rw [show prodSeq sys.T f x = fun n =>
        (if 1 ≤ n then ∏ m : Fin (k + 1), c m else 0) +
          ∑ l : Fin (k + 1), prodSeq sys.T (F l) x n from funext hdecomp]
    rw [multAvg_add_seq, multAvg_const_indicator w _ hN, multAvg_finset_sum_seq]
  have hsum_zero : Tendsto (fun N : ℕ =>
      ∑ l : Fin (k + 1), multAvg (fun n => w (n : ℤ)) (prodSeq sys.T (F l) x) N)
      atTop (nhds 0) :=
    tendsto_finset_sum_zero (Finset.univ : Finset (Fin (k + 1))) _ fun l _ => hx l w hw
  have hmain : Tendsto (fun N : ℕ =>
      (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n) *
        (∏ m : Fin (k + 1), c m) +
      ∑ l : Fin (k + 1), multAvg (fun n => w (n : ℤ)) (prodSeq sys.T (F l) x) N)
      atTop (nhds (Lw * ∏ m : Fin (k + 1), c m)) := by
    simpa using (hLw.mul_const (∏ m : Fin (k + 1), c m)).add hsum_zero
  exact hmain.congr' (havg_eq.mono fun _ h => h.symm)

/-- **Theorem 4(a) — Summary of bipermutive quasigroup CA properties and non-associative
order-5 loop.** -/
theorem theorem4a_quasigroup_ca_summary
    {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (op : A → A → A) (hop : IsQuasigroup op) (hcard : 2 ≤ Fintype.card A) :
    MeasurePreserving (bipermutiveCA op) (bernoulliMeasure A) (bernoulliMeasure A) ∧
    (bipermutiveCA op ∘ leftShift = leftShift ∘ bipermutiveCA op) ∧
    (∀ E : Set (ℤ → A), MeasurableSet[endoTailSigma (bipermutiveCA op)] E →
      bernoulliMeasure A E = 0 ∨ bernoulliMeasure A E = 1) ∧
    dynEntropyZr (natExtAction op hop (Fintype.card_pos_iff.mp (by omega)))
      (natExtPartition0 op) = 0 ∧
    IsQuasigroup order5LoopOp ∧
    ((∀ x : Fin 5, order5LoopOp 0 x = x) ∧ (∀ x : Fin 5, order5LoopOp x 0 = x)) ∧
    (order5LoopOp (order5LoopOp 1 2) 3 ≠ order5LoopOp 1 (order5LoopOp 2 3)) ∧
    (∀ (G : Type) [Group G], ¬ IsIsotopic order5LoopOp (fun x y : G => x * y)) :=
  ⟨bipermutiveCA_measurePreserving op hop (Fintype.card_pos_iff.mp (by omega)),
   bipermutiveCA_comm_shift op,
   fun E hE => bipermutiveCA_exact op hop hcard E hE,
   bipermutiveCA_zero_Z2_entropy op hop hcard,
   order5Loop_isQuasigroup,
   order5Loop_twoSidedIdentity,
   order5Loop_nonassoc,
   fun _ _ => order5Loop_not_isotopic_any_group⟩

/-! ### 3. Theorem 4(b) — Principal algebraic `ℤ^d`-actions and Ledrappier's three-dot system -/

section PrincipalAlgebraic

private noncomputable def algPullbackFiltration
    {K : Type*} [CommRing K] [IsDomain K] [IsNoetherianRing K]
    [UniqueFactorizationMonoid K] [Countable K] {d : ℕ}
    (D : AdaptedLaurentPoly K d)
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} {k : ℕ}
    (sys : CommutingMPS Y μY k)
    (π : Y → D.Xf) (hπ : @Measurable Y D.Xf mY D.measXf π)
    (v : Fin k → Fin (d + 1) → ℤ)
    (hlift : ∀ (m : Fin k) (y : Y),
      π (sys.T m y) = D.dualShiftHom (v m) (π y)) :
    CovariantFiltration (commutingMPSAction sys)
      (negWeightedHom (fun m => v m (Fin.last d))) where
  F m := MeasurableSpace.comap π (D.algF m)
  F_le m := by
    let : MeasurableSpace D.Xf := D.measXf
    exact (MeasurableSpace.comap_mono (D.algFiltration.F_le m)).trans hπ.comap_le
  mono m₁ m₂ hm := by
    let : MeasurableSpace D.Xf := D.measXf
    exact MeasurableSpace.comap_mono (D.algFiltration.mono hm)
  covariant g m := by
    let : MeasurableSpace D.Xf := D.measXf
    have hgen : ∀ (r : Fin k) (n : ℤ),
        MeasurableSpace.comap (sys.T r) (MeasurableSpace.comap π (D.algF n)) =
        MeasurableSpace.comap π (D.algF (n - v r (Fin.last d))) := by
      intro r n
      rw [MeasurableSpace.comap_comp]
      have hfn : π ∘ ⇑(sys.T r) = (D.algAction.act (Multiplicative.ofAdd (v r))) ∘ π := by
        funext y; exact hlift r y
      rw [hfn, ← MeasurableSpace.comap_comp]
      congr 1
      rw [sub_eq_add_neg]
      exact D.algFiltration.covariant (Multiplicative.ofAdd (v r)) n
    have hgen_inv : ∀ (r : Fin k) (n : ℤ),
        MeasurableSpace.comap (sys.T r).symm (MeasurableSpace.comap π (D.algF n)) =
        MeasurableSpace.comap π (D.algF (n + v r (Fin.last d))) := by
      intro r n
      have h1 := hgen r (n + v r (Fin.last d))
      have hsub : n + v r (Fin.last d) - v r (Fin.last d) = n := by omega
      rw [hsub] at h1
      rw [← h1, MeasurableSpace.comap_comp]
      have hcomp : ⇑(sys.T r) ∘ ⇑(sys.T r).symm = id := funext (sys.T r).apply_symm_apply
      rw [hcomp, MeasurableSpace.comap_id]
    have hpos : ∀ (r : Fin k) (e : ℕ) (n : ℤ),
        MeasurableSpace.comap (iterateMeasEquiv (sys.T r) e)
          (MeasurableSpace.comap π (D.algF n)) =
        MeasurableSpace.comap π (D.algF (n - (e : ℤ) * v r (Fin.last d))) := by
      intro r e
      induction e with
      | zero =>
        intro n
        have hrefl : ⇑(iterateMeasEquiv (sys.T r) 0) = id := rfl
        rw [hrefl, MeasurableSpace.comap_id]
        simp
      | succ e ih =>
        intro n
        change MeasurableSpace.comap (⇑(sys.T r) ∘ ⇑(iterateMeasEquiv (sys.T r) e)) _ = _
        rw [← MeasurableSpace.comap_comp, hgen r n, ih (n - v r (Fin.last d))]
        congr 2; push_cast; ring
    have hneg : ∀ (r : Fin k) (e : ℕ) (n : ℤ),
        MeasurableSpace.comap (iterateMeasEquiv (sys.T r).symm e)
          (MeasurableSpace.comap π (D.algF n)) =
        MeasurableSpace.comap π (D.algF (n + (e : ℤ) * v r (Fin.last d))) := by
      intro r e
      induction e with
      | zero =>
        intro n
        have hrefl : ⇑(iterateMeasEquiv (sys.T r).symm 0) = id := rfl
        rw [hrefl, MeasurableSpace.comap_id]
        simp
      | succ e ih =>
        intro n
        change MeasurableSpace.comap (⇑(sys.T r).symm ∘ ⇑(iterateMeasEquiv (sys.T r).symm e)) _ = _
        rw [← MeasurableSpace.comap_comp, hgen_inv r n, ih (n + v r (Fin.last d))]
        congr 2; push_cast; ring
    have hzpow : ∀ (r : Fin k) (c n : ℤ),
        MeasurableSpace.comap (zpowMeasEquiv (sys.T r) c)
          (MeasurableSpace.comap π (D.algF n)) =
        MeasurableSpace.comap π (D.algF (n - c * v r (Fin.last d))) := by
      intro r c n
      cases c with
      | ofNat e => exact hpos r e n
      | negSucc e =>
        change MeasurableSpace.comap (iterateMeasEquiv (sys.T r).symm (e + 1)) _ = _
        rw [hneg r (e + 1) n]
        congr 2
        have hns : Int.negSucc e = -((e + 1 : ℕ) : ℤ) := by omega
        rw [hns]; ring
    set w := Multiplicative.toAdd g
    have hlist : ∀ (l : List (Fin k)) (n : ℤ),
        MeasurableSpace.comap
          ⇑(l.foldr (fun j (acc : Y ≃ᵐ Y) => acc.trans (zpowMeasEquiv (sys.T j) (w j)))
            (MeasurableEquiv.refl Y))
          (MeasurableSpace.comap π (D.algF n)) =
        MeasurableSpace.comap π
          (D.algF (n - (l.map (fun j => w j * v j (Fin.last d))).sum)) := by
      intro l
      induction l with
      | nil =>
        intro n
        have hrefl : ⇑(([] : List (Fin k)).foldr
          (fun j (acc : Y ≃ᵐ Y) => acc.trans (zpowMeasEquiv (sys.T j) (w j)))
          (MeasurableEquiv.refl Y)) = id := rfl
        rw [hrefl, MeasurableSpace.comap_id]
        simp
      | cons r t ih =>
        intro n
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        change MeasurableSpace.comap
          (⇑(zpowMeasEquiv (sys.T r) (w r)) ∘
            ⇑(t.foldr (fun j (acc : Y ≃ᵐ Y) => acc.trans (zpowMeasEquiv (sys.T j) (w j)))
              (MeasurableEquiv.refl Y))) _ = _
        rw [← MeasurableSpace.comap_comp, hzpow r (w r) n, ih (n - w r * v r (Fin.last d))]
        congr 2; ring
    have hsum : ((List.finRange k).map (fun j => w j * v j (Fin.last d))).sum =
        ∑ j : Fin k, w j * v j (Fin.last d) := by
      rw [← Fin.sum_univ_def]
    have hres := hlist (List.finRange k) m
    rw [hsum] at hres
    simpa [commutingMPSAction, composeShiftsMeasEquiv, negWeightedHom, sub_eq_add_neg] using hres

private lemma algPullbackFiltration_join
    {K : Type*} [CommRing K] [IsDomain K] [IsNoetherianRing K]
    [UniqueFactorizationMonoid K] [Countable K] {d : ℕ}
    (D : AdaptedLaurentPoly K d)
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} {k : ℕ}
    (sys : CommutingMPS Y μY k)
    (π : Y → D.Xf) (hπ : @Measurable Y D.Xf mY D.measXf π)
    (v : Fin k → Fin (d + 1) → ℤ)
    (hlift : ∀ (m : Fin k) (y : Y),
      π (sys.T m y) = D.dualShiftHom (v m) (π y)) :
    (algPullbackFiltration D sys π hπ v hlift).join =
      MeasurableSpace.comap π D.measXf := by
  unfold CovariantFiltration.join algPullbackFiltration
  rw [← MeasurableSpace.comap_iSup]
  congr 1
  exact D.algFiltration_join_eq_borel

private lemma algPullbackFiltration_tail_trivial
    {K : Type*} [CommRing K] [IsDomain K] [IsNoetherianRing K]
    [UniqueFactorizationMonoid K] [Countable K] {d : ℕ}
    (D : AdaptedLaurentPoly K d)
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} {k : ℕ}
    (sys : CommutingMPS Y μY k)
    (π : Y → D.Xf)
    (hπ : @Measurable Y D.Xf mY D.measXf π)
    (hπ_mp : @MeasurePreserving Y D.Xf mY D.measXf π μY D.haarXf)
    (v : Fin k → Fin (d + 1) → ℤ)
    (hlift : ∀ (m : Fin k) (y : Y),
      π (sys.T m y) = D.dualShiftHom (v m) (π y))
    (E : Set Y)
    (hE : MeasurableSet[(algPullbackFiltration D sys π hπ v hlift).tail] E) :
    μY E = 0 ∨ μY E = 1 := by
  let : MeasurableSpace D.Xf := D.measXf
  have : IsProbabilityMeasure D.haarXf := ⟨dualHaarMeasure_univ D.Mring⟩
  have hex : ∀ m : ℕ, ∃ A : Set D.Xf, MeasurableSet[D.algF (-(m : ℤ))] A ∧ π ⁻¹' A = E := by
    intro m
    exact iInf_le (algPullbackFiltration D sys π hπ v hlift).F (-(m : ℤ)) E hE
  choose A hAm hAeq using hex
  let Ainf : Set D.Xf := ⋂ N : ℕ, ⋃ m ≥ N, A m
  have hAinf_tail : MeasurableSet[D.algFiltration.tail] Ainf := by
    rw [CovariantFiltration.tail, MeasurableSpace.measurableSet_iInf]
    intro r
    let r₀ : ℕ := (-r).toNat
    have hr₀ : -(r₀ : ℤ) ≤ r := by
      dsimp only [r₀]; omega
    have hAinf_eq : Ainf = ⋂ N : ℕ, ⋃ m ≥ N + r₀, A m := by
      ext x
      simp only [Ainf, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro hx N; exact hx (N + r₀)
      · intro hx N
        obtain ⟨m, hm, hxm⟩ := hx N
        exact ⟨m, by omega, hxm⟩
    rw [hAinf_eq]
    refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun hm => ?_
    have hle : D.algF (-(m : ℤ)) ≤ D.algF r :=
      D.algFiltration.mono (by omega : -(m : ℤ) ≤ r)
    exact hle _ (hAm m)
  have htail_le : D.algFiltration.tail ≤ D.measXf :=
    (iInf_le D.algFiltration.F 0).trans (D.algFiltration.F_le 0)
  have hAinf_meas : MeasurableSet[D.measXf] Ainf := htail_le _ hAinf_tail
  have hA_meas : ∀ m : ℕ, MeasurableSet[D.measXf] (A m) :=
    fun m => D.algFiltration.F_le (-(m : ℤ)) _ (hAm m)
  have hA_ae : ∀ m : ℕ, A m =ᵐ[D.haarXf] A 0 := by
    intro m
    rw [ae_eq_set]
    have hsd_meas : MeasurableSet[D.measXf] (symmDiff (A m) (A 0)) :=
      (hA_meas m).symmDiff (hA_meas 0)
    have hsd_pre : π ⁻¹' (symmDiff (A m) (A 0)) = ∅ := by
      rw [Set.preimage_symmDiff, hAeq m, hAeq 0, symmDiff_self]; rfl
    have hsd_zero : D.haarXf (symmDiff (A m) (A 0)) = 0 := by
      rw [← hπ_mp.measure_preimage hsd_meas.nullMeasurableSet, hsd_pre, measure_empty]
    exact ⟨measure_mono_null Set.subset_union_left hsd_zero,
      measure_mono_null Set.subset_union_right hsd_zero⟩
  have hAinf_ae : Ainf =ᵐ[D.haarXf] A 0 := by
    have hall : ∀ᵐ x ∂D.haarXf, ∀ m : ℕ, (x ∈ A m) = (x ∈ A 0) :=
      ae_all_iff.mpr fun m => by
        filter_upwards [hA_ae m] with x hx
        exact propext hx
    filter_upwards [hall] with x hx
    simp only [Ainf, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨m, _, hxm⟩ := h 0
      rwa [hx m] at hxm
    · intro h0 N
      exact ⟨N, le_rfl, (hx N).mpr h0⟩
  -- Use `algFiltration_tail_trivial` on `g = 1_{Ainf}` to prove `haarXf Ainf ∈ {0, 1}`.
  let g : D.Xf → ℂ := Ainf.indicator (fun _ => (1 : ℂ))
  have hg_tail : StronglyMeasurable[D.algFiltration.tail] g :=
    stronglyMeasurable_const.indicator hAinf_tail
  have hg_L2 : MemLp g 2 D.haarXf :=
    MemLp.of_bound (hg_tail.mono htail_le).aestronglyMeasurable 1
      (ae_of_all _ fun x => by by_cases hx : x ∈ Ainf <;> simp [g, hx])
  have hg_const : g =ᵐ[D.haarXf] fun _ => ∫ x, g x ∂D.haarXf :=
    D.algFiltration_tail_trivial hg_L2 hg_tail
  set c : ℂ := ∫ x, g x ∂D.haarXf
  have hc_eq : c = ((D.haarXf.real Ainf : ℝ) : ℂ) := by
    change ∫ x, Ainf.indicator (fun _ => (1 : ℂ)) x ∂D.haarXf = _
    rw [integral_indicator hAinf_meas, setIntegral_const, Complex.real_smul, mul_one]
  have hmul_eq : c * c = c := by
    have h1 : ∫ x, g x * g x ∂D.haarXf = ∫ x, g x ∂D.haarXf := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Ainf <;> simp [g, hx]
    have h2 : ∫ x, g x * g x ∂D.haarXf = c * c := by
      have hae : (fun x => g x * g x) =ᵐ[D.haarXf] fun _ => c * c := by
        filter_upwards [hg_const] with x hx
        rw [hx]
      rw [integral_congr_ae hae]
      simp
    exact h2.symm.trans h1
  have hc_01 : c = 0 ∨ c = 1 := by
    have hfac : c * (c - 1) = 0 := by linear_combination hmul_eq
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hAinf_01 : D.haarXf Ainf = 0 ∨ D.haarXf Ainf = 1 := by
    rw [hc_eq] at hc_01
    rcases hc_01 with h0 | h1
    · left
      have hr0 : D.haarXf.real Ainf = 0 := by exact_mod_cast h0
      exact (ENNReal.toReal_eq_zero_iff (D.haarXf Ainf)).mp hr0 |>.resolve_right
        (measure_ne_top D.haarXf Ainf)
    · right
      have hr1 : D.haarXf.real Ainf = 1 := by exact_mod_cast h1
      exact (ENNReal.toReal_eq_one_iff (D.haarXf Ainf)).mp hr1
  have hpull : π ⁻¹' Ainf =ᵐ[μY] E := by
    have h := hπ_mp.quasiMeasurePreserving.preimage_ae_eq hAinf_ae
    rwa [hAeq 0] at h
  rw [← measure_congr hpull, hπ_mp.measure_preimage hAinf_meas.nullMeasurableSet]
  exact hAinf_01

/-- **Theorem 4(b) — Untwisted tail reduction on commuting extensions of a principal algebraic
`ℤ^{d+1}`-action.** -/
theorem theorem4b_principal_algebraic_untwisted
    {K : Type*} [CommRing K] [IsDomain K] [IsNoetherianRing K]
    [UniqueFactorizationMonoid K] [Countable K] {d : ℕ}
    (D : AdaptedLaurentPoly K d)
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    {k : ℕ} (sys : CommutingMPS Y μY (k + 1))
    (π : Y → D.Xf)
    (hπ_mp : @MeasurePreserving Y D.Xf mY D.measXf π μY D.haarXf)
    (v : Fin (k + 1) → Fin (d + 1) → ℤ)
    (hlift : ∀ (m : Fin (k + 1)) (y : Y),
      π (sys.T m y) = D.dualShiftHom (v m) (π y))
    (l : Fin (k + 1))
    (hl0 : v l (Fin.last d) ≠ 0)
    (hldist : ∀ m : Fin (k + 1), m ≠ l → v l (Fin.last d) ≠ v m (Fin.last d))
    (fl : D.Xf → ℂ) (hfl_meas : @Measurable D.Xf ℂ D.measXf _ fl)
    (hfl_bdd : ∃ C : ℝ, ∀ x, ‖fl x‖ ≤ C)
    (hfl_zero : ∫ x, fl x ∂D.haarXf = 0)
    (f : Fin (k + 1) → Y → ℂ) (hf_slot : f l = fl ∘ π)
    (hf_meas : ∀ m, m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m, m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hHK : HostKraLocalCriterion) :
    (∀ᵐ y ∂μY,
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
        atTop (nhds 0)) := by
  let : MeasurableSpace D.Xf := D.measXf
  have : IsProbabilityMeasure D.haarXf := ⟨dualHaarMeasure_univ D.Mring⟩
  let ℱ := algPullbackFiltration D sys π hπ_mp.measurable v hlift
  have hfl_int : Integrable fl D.haarXf := by
    obtain ⟨C, hC⟩ := hfl_bdd
    exact Integrable.of_bound hfl_meas.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun x => le_trans (hC x) (le_max_left _ _))
  have hfπ_int : Integrable (fl ∘ π) μY := hπ_mp.integrable_comp_of_integrable hfl_int
  have hfπ_zero : ∫ y, (fl ∘ π) y ∂μY = 0 := by
    have hmap := integral_map hπ_mp.measurable.aemeasurable
      (by rw [hπ_mp.map_eq]; exact hfl_meas.aestronglyMeasurable)
    rw [hπ_mp.map_eq] at hmap
    change ∫ y, fl (π y) ∂μY = 0
    rw [← hmap, hfl_zero]
  have htail_le : ℱ.tail ≤ mY := (iInf_le ℱ.F 0).trans (ℱ.F_le 0)
  have hfl_tail : μY[f l | ℱ.tail] =ᵐ[μY] 0 := by
    rw [hf_slot]
    exact condExp_eq_zero_of_trivial_sigma htail_le
      (algPullbackFiltration_tail_trivial D sys π hπ_mp.measurable hπ_mp v hlift) hfπ_int hfπ_zero
  have hact : (fun m : Fin (k + 1) => (commutingMPSAction sys).act (stdGen (k + 1) m)) = sys.T :=
    funext (commutingMPSAction_stdGen sys)
  have hres := theorem2b_tail_reduction_untwisted
    (commutingMPSAction sys) (stdGen (k + 1)) l
    (negWeightedHom (fun m => v m (Fin.last d)))
    (negWeightedHom_isLTransverse (fun m => v m (Fin.last d)) l hl0 hldist) ℱ f
    (fun m => by
      by_cases hm : m = l
      · subst hm; rw [hf_slot]; exact hfl_meas.comp hπ_mp.measurable
      · exact hf_meas m hm)
    (fun m => by
      by_cases hm : m = l
      · subst hm; rw [hf_slot]
        obtain ⟨C, hC⟩ := hfl_bdd
        exact ⟨C, fun y => hC (π y)⟩
      · exact hf_bdd m hm)
    (by
      rw [hf_slot, algPullbackFiltration_join]
      exact hfl_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl))
    hfl_tail hHK
  simpa [hact] using hres

/-- **Theorem 4(b) — One-ratio unitary-cocycle twisted tail reduction on commuting extensions
of a principal algebraic `ℤ^{d+1}`-action.** -/
theorem theorem4b_principal_algebraic_twisted
    {K : Type*} [CommRing K] [IsDomain K] [IsNoetherianRing K]
    [UniqueFactorizationMonoid K] [Countable K] {d : ℕ}
    (D : AdaptedLaurentPoly K d)
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    {k d₀ : ℕ} (sys : CommutingMPS Y μY (k + 1))
    (π : Y → D.Xf)
    (hπ_mp : @MeasurePreserving Y D.Xf mY D.measXf π μY D.haarXf)
    (v : Fin (k + 1) → Fin (d + 1) → ℤ)
    (hlift : ∀ (m : Fin (k + 1)) (y : Y),
      π (sys.T m y) = D.dualShiftHom (v m) (π y))
    (l i j : Fin (k + 1)) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hl0 : v l (Fin.last d) ≠ 0)
    (hldist : ∀ m : Fin (k + 1), m ≠ l → v l (Fin.last d) ≠ v m (Fin.last d))
    (A : Y → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A)
    (a₀ b₀ : Fin d₀)
    (fl : D.Xf → ℂ) (hfl_meas : @Measurable D.Xf ℂ D.measXf _ fl)
    (hfl_bdd : ∃ C : ℝ, ∀ x, ‖fl x‖ ≤ C)
    (hfl_zero : ∫ x, fl x ∂D.haarXf = 0)
    (f : Fin (k + 1) → Y → ℂ) (hf_slot : f l = fl ∘ π)
    (hf_meas : ∀ m, m ≠ l → Measurable (f m))
    (hf_bdd : ∀ m, m ≠ l → ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C)
    (hHK : HostKraLocalCriterion) :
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
        atTop (nhds 0)) := by
  let : MeasurableSpace D.Xf := D.measXf
  have : IsProbabilityMeasure D.haarXf := ⟨dualHaarMeasure_univ D.Mring⟩
  let ℱ := algPullbackFiltration D sys π hπ_mp.measurable v hlift
  have hfl_int : Integrable fl D.haarXf := by
    obtain ⟨C, hC⟩ := hfl_bdd
    exact Integrable.of_bound hfl_meas.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun x => le_trans (hC x) (le_max_left _ _))
  have hfπ_int : Integrable (fl ∘ π) μY := hπ_mp.integrable_comp_of_integrable hfl_int
  have hfπ_zero : ∫ y, (fl ∘ π) y ∂μY = 0 := by
    have hmap := integral_map hπ_mp.measurable.aemeasurable
      (by rw [hπ_mp.map_eq]; exact hfl_meas.aestronglyMeasurable)
    rw [hπ_mp.map_eq] at hmap
    change ∫ y, fl (π y) ∂μY = 0
    rw [← hmap, hfl_zero]
  have htail_le : ℱ.tail ≤ mY := (iInf_le ℱ.F 0).trans (ℱ.F_le 0)
  have hfl_tail : μY[f l | ℱ.tail] =ᵐ[μY] 0 := by
    rw [hf_slot]
    exact condExp_eq_zero_of_trivial_sigma htail_le
      (algPullbackFiltration_tail_trivial D sys π hπ_mp.measurable hπ_mp v hlift) hfπ_int hfπ_zero
  have hact : (fun m : Fin (k + 1) => (commutingMPSAction sys).act (stdGen (k + 1) m)) = sys.T :=
    funext (commutingMPSAction_stdGen sys)
  have hres := theorem2b_tail_reduction_twisted
    (commutingMPSAction sys) (stdGen (k + 1)) l i j hij hil hjl
    (negWeightedHom (fun m => v m (Fin.last d)))
    (negWeightedHom_isLTransverse (fun m => v m (Fin.last d)) l hl0 hldist) ℱ A hA a₀ b₀ f
    (fun m => by
      by_cases hm : m = l
      · subst hm; rw [hf_slot]; exact hfl_meas.comp hπ_mp.measurable
      · exact hf_meas m hm)
    (fun m => by
      by_cases hm : m = l
      · subst hm; rw [hf_slot]
        obtain ⟨C, hC⟩ := hfl_bdd
        exact ⟨C, fun y => hC (π y)⟩
      · exact hf_bdd m hm)
    (by
      rw [hf_slot, algPullbackFiltration_join]
      exact hfl_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl))
    hfl_tail hHK
  simpa [hact] using hres

end PrincipalAlgebraic

/-! ### 4. Ledrappier's three-dot system: canonical Haar basis changes and square convergence -/

/-- Ledrappier's three-dot compact abelian group `X_Led = PontryaginDual (𝔽_2[u_1^{±1}, u_2^{±1}] / (1 + u_1 + u_2))`. -/
abbrev LedrappierSpace := ledrappierAdapted_phi2.Xf

/-- Borel σ-algebra on `LedrappierSpace`. -/
noncomputable abbrev ledMeas : MeasurableSpace LedrappierSpace := ledrappierAdapted_phi2.measXf

/-- Normalized Haar probability measure `m_{X_Led}` on `LedrappierSpace`. -/
noncomputable abbrev ledHaar : @Measure LedrappierSpace ledMeas := ledrappierAdapted_phi2.haarXf

/-- Canonical `ℤ^2`-action on `LedrappierSpace`. -/
noncomputable abbrev ledAction := ledrappierAdapted_phi2.algAction

/-- First coordinate shift `T_1 = T^{(1, 0)}` on `LedrappierSpace`. -/
noncomputable def ledT1 :
    letI : MeasurableSpace LedrappierSpace := ledMeas
    LedrappierSpace ≃ᵐ LedrappierSpace :=
  ledrappierAdapted_phi2.dualShiftMeasEquiv ![1, 0]

/-- Second coordinate shift `T_2 = T^{(0, 1)}` on `LedrappierSpace`. -/
noncomputable def ledT2 :
    letI : MeasurableSpace LedrappierSpace := ledMeas
    LedrappierSpace ≃ᵐ LedrappierSpace :=
  ledrappierAdapted_phi2.dualShiftMeasEquiv ![0, 1]

/-- Diagonal shift `T_1 T_2 = T^{(1, 1)}` on `LedrappierSpace`. -/
noncomputable def ledT12 :
    letI : MeasurableSpace LedrappierSpace := ledMeas
    LedrappierSpace ≃ᵐ LedrappierSpace :=
  ledrappierAdapted_phi2.dualShiftMeasEquiv ![1, 1]

section LedrappierBasisBridge

/-- Ring isomorphism `R_2 / (1 + u_1 + u_2) ≃+* R_2 / (e(1 + u_1 + u_2))` induced by a
unimodular `ℤ^2`-basis change `e`. -/
private noncomputable def ledQuotRingEquiv (e : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ))
    (D : AdaptedLaurentPoly (ZMod 2) 1) (hf : D.f = laurentBasisAut e ledrappierPoly) :
    ledrappierAdapted_phi2.Mring ≃+* D.Mring :=
  let toHom : ledrappierAdapted_phi2.Mring →+* D.Mring :=
    Ideal.Quotient.lift (Ideal.span {ledrappierPoly})
      ((Ideal.Quotient.mk (Ideal.span {D.f})).comp (laurentBasisAut e).toRingHom)
      (by
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        change Ideal.Quotient.mk (Ideal.span {D.f}) (laurentBasisAut e (ledrappierPoly * q)) = 0
        rw [map_mul, ← hf, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton D.f)))
  let invHom : D.Mring →+* ledrappierAdapted_phi2.Mring :=
    Ideal.Quotient.lift (Ideal.span {D.f})
      ((Ideal.Quotient.mk (Ideal.span {ledrappierPoly})).comp (laurentBasisAut e).symm.toRingHom)
      (by
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        change Ideal.Quotient.mk (Ideal.span {ledrappierPoly})
          ((laurentBasisAut e).symm (D.f * q)) = 0
        rw [map_mul, hf, RingEquiv.symm_apply_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton ledrappierPoly)))
  { toFun := toHom
    invFun := invHom
    left_inv := fun x => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk (Ideal.span {ledrappierPoly})
        ((laurentBasisAut e).symm (laurentBasisAut e p)) =
        Ideal.Quotient.mk (Ideal.span {ledrappierPoly}) p
      rw [RingEquiv.symm_apply_apply]
    right_inv := fun y => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (Ideal.span {D.f})
        (laurentBasisAut e ((laurentBasisAut e).symm p)) =
        Ideal.Quotient.mk (Ideal.span {D.f}) p
      rw [RingEquiv.apply_symm_apply]
    map_mul' := toHom.map_mul
    map_add' := toHom.map_add }

/-- Pontryagin dual isomorphism `LedrappierSpace → D.Xf` induced by `e`. -/
private noncomputable def ledDualBasisHom (e : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ))
    (D : AdaptedLaurentPoly (ZMod 2) 1) (hf : D.f = laurentBasisAut e ledrappierPoly) :
    letI : TopologicalSpace (Multiplicative ledrappierAdapted_phi2.Mring) := ⊥
    letI : TopologicalSpace (Multiplicative D.Mring) := ⊥
    ContinuousMonoidHom LedrappierSpace D.Xf := by
  letI : TopologicalSpace (Multiplicative ledrappierAdapted_phi2.Mring) := ⊥
  letI : TopologicalSpace (Multiplicative D.Mring) := ⊥
  haveI : DiscreteTopology (Multiplicative ledrappierAdapted_phi2.Mring) := ⟨rfl⟩
  haveI : DiscreteTopology (Multiplicative D.Mring) := ⟨rfl⟩
  let q := ledQuotRingEquiv e D hf
  let ψ : ContinuousMonoidHom (Multiplicative D.Mring) (Multiplicative ledrappierAdapted_phi2.Mring) :=
    { toFun := fun b => Multiplicative.ofAdd (q.symm (Multiplicative.toAdd b))
      map_one' := by simp
      map_mul' := fun a b => by
        change Multiplicative.ofAdd (q.symm (Multiplicative.toAdd a + Multiplicative.toAdd b)) = _
        rw [map_add]; rfl
      continuous_toFun := continuous_of_discreteTopology }
  exact PontryaginDual.map ψ

/-- Inverse Pontryagin dual isomorphism `D.Xf → LedrappierSpace` induced by `e`. -/
private noncomputable def ledDualBasisHomInv (e : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ))
    (D : AdaptedLaurentPoly (ZMod 2) 1) (hf : D.f = laurentBasisAut e ledrappierPoly) :
    letI : TopologicalSpace (Multiplicative ledrappierAdapted_phi2.Mring) := ⊥
    letI : TopologicalSpace (Multiplicative D.Mring) := ⊥
    ContinuousMonoidHom D.Xf LedrappierSpace := by
  letI : TopologicalSpace (Multiplicative ledrappierAdapted_phi2.Mring) := ⊥
  letI : TopologicalSpace (Multiplicative D.Mring) := ⊥
  haveI : DiscreteTopology (Multiplicative ledrappierAdapted_phi2.Mring) := ⟨rfl⟩
  haveI : DiscreteTopology (Multiplicative D.Mring) := ⟨rfl⟩
  let q := ledQuotRingEquiv e D hf
  let ψ : ContinuousMonoidHom (Multiplicative ledrappierAdapted_phi2.Mring) (Multiplicative D.Mring) :=
    { toFun := fun a => Multiplicative.ofAdd (q (Multiplicative.toAdd a))
      map_one' := by simp
      map_mul' := fun a b => by
        change Multiplicative.ofAdd (q (Multiplicative.toAdd a + Multiplicative.toAdd b)) = _
        rw [map_add]; rfl
      continuous_toFun := continuous_of_discreteTopology }
  exact PontryaginDual.map ψ

private lemma ledDualBasisHom_left_inv (e : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ))
    (D : AdaptedLaurentPoly (ZMod 2) 1) (hf : D.f = laurentBasisAut e ledrappierPoly)
    (x : LedrappierSpace) :
    ledDualBasisHomInv e D hf (ledDualBasisHom e D hf x) = x := by
  let : TopologicalSpace (Multiplicative ledrappierAdapted_phi2.Mring) := ⊥
  refine PontryaginDual.ext fun a => ?_
  change x (Multiplicative.ofAdd ((ledQuotRingEquiv e D hf).symm
    ((ledQuotRingEquiv e D hf) (Multiplicative.toAdd a)))) = x a
  rw [RingEquiv.symm_apply_apply]
  rfl

private lemma ledDualBasisHom_right_inv (e : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ))
    (D : AdaptedLaurentPoly (ZMod 2) 1) (hf : D.f = laurentBasisAut e ledrappierPoly)
    (z : D.Xf) :
    ledDualBasisHom e D hf (ledDualBasisHomInv e D hf z) = z := by
  let : TopologicalSpace (Multiplicative D.Mring) := ⊥
  refine PontryaginDual.ext fun b => ?_
  change z (Multiplicative.ofAdd ((ledQuotRingEquiv e D hf)
    ((ledQuotRingEquiv e D hf).symm (Multiplicative.toAdd b)))) = z b
  rw [RingEquiv.apply_symm_apply]
  rfl

private lemma ledDualBasisHom_mp (e : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ))
    (D : AdaptedLaurentPoly (ZMod 2) 1) (hf : D.f = laurentBasisAut e ledrappierPoly) :
    @MeasurePreserving LedrappierSpace D.Xf ledMeas D.measXf
      (ledDualBasisHom e D hf) ledHaar D.haarXf := by
  let : TopologicalSpace (Multiplicative ledrappierAdapted_phi2.Mring) := ⊥
  let : TopologicalSpace (Multiplicative D.Mring) := ⊥
  have : DiscreteTopology (Multiplicative ledrappierAdapted_phi2.Mring) := ⟨rfl⟩
  have : DiscreteTopology (Multiplicative D.Mring) := ⟨rfl⟩
  let : MeasurableSpace LedrappierSpace := ledMeas
  let : MeasurableSpace D.Xf := D.measXf
  have : BorelSpace LedrappierSpace := ⟨rfl⟩
  have : BorelSpace D.Xf := ⟨rfl⟩
  have : Measure.IsHaarMeasure ledHaar := Measure.isHaarMeasure_haarMeasure _
  have : Measure.IsHaarMeasure D.haarXf := Measure.isHaarMeasure_haarMeasure _
  have hsurj : Function.Surjective (ledDualBasisHom e D hf) := fun z =>
    ⟨ledDualBasisHomInv e D hf z, ledDualBasisHom_right_inv e D hf z⟩
  have huniv : ledHaar Set.univ = D.haarXf Set.univ := by
    change dualHaarMeasure _ Set.univ = dualHaarMeasure _ Set.univ
    rw [dualHaarMeasure_univ, dualHaarMeasure_univ]
  exact MonoidHom.measurePreserving (f := (ledDualBasisHom e D hf).toMonoidHom)
    (ledDualBasisHom e D hf).continuous hsurj huniv

private lemma ledDualBasisHomInv_mp (e : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ))
    (D : AdaptedLaurentPoly (ZMod 2) 1) (hf : D.f = laurentBasisAut e ledrappierPoly) :
    @MeasurePreserving D.Xf LedrappierSpace D.measXf ledMeas
      (ledDualBasisHomInv e D hf) D.haarXf ledHaar := by
  let : TopologicalSpace (Multiplicative ledrappierAdapted_phi2.Mring) := ⊥
  let : TopologicalSpace (Multiplicative D.Mring) := ⊥
  have : DiscreteTopology (Multiplicative ledrappierAdapted_phi2.Mring) := ⟨rfl⟩
  have : DiscreteTopology (Multiplicative D.Mring) := ⟨rfl⟩
  let : MeasurableSpace LedrappierSpace := ledMeas
  let : MeasurableSpace D.Xf := D.measXf
  have : BorelSpace LedrappierSpace := ⟨rfl⟩
  have : BorelSpace D.Xf := ⟨rfl⟩
  have : Measure.IsHaarMeasure ledHaar := Measure.isHaarMeasure_haarMeasure _
  have : Measure.IsHaarMeasure D.haarXf := Measure.isHaarMeasure_haarMeasure _
  have hsurj : Function.Surjective (ledDualBasisHomInv e D hf) := fun x =>
    ⟨ledDualBasisHom e D hf x, ledDualBasisHom_left_inv e D hf x⟩
  have huniv : D.haarXf Set.univ = ledHaar Set.univ := by
    change dualHaarMeasure _ Set.univ = dualHaarMeasure _ Set.univ
    rw [dualHaarMeasure_univ, dualHaarMeasure_univ]
  exact MonoidHom.measurePreserving (f := (ledDualBasisHomInv e D hf).toMonoidHom)
    (ledDualBasisHomInv e D hf).continuous hsurj huniv

private lemma ledDualBasisHom_equivariant (e : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ))
    (D : AdaptedLaurentPoly (ZMod 2) 1) (hf : D.f = laurentBasisAut e ledrappierPoly)
    (v : Fin 2 → ℤ) (x : LedrappierSpace) :
    ledDualBasisHom e D hf (ledrappierAdapted_phi2.dualShiftHom v x) =
      D.dualShiftHom (e v) (ledDualBasisHom e D hf x) := by
  let : TopologicalSpace (Multiplicative D.Mring) := ⊥
  let q := ledQuotRingEquiv e D hf
  refine PontryaginDual.ext fun b => ?_
  change evalChar (q.symm (Multiplicative.toAdd b)) (ledrappierAdapted_phi2.dualShiftHom v x) =
    evalChar (q.symm ((D.monomialUnit (e v) : D.Mring) * Multiplicative.toAdd b)) x
  rw [ledrappierAdapted_phi2.dualShiftHom_apply, map_mul]
  congr 1
  congr 1
  apply q.injective
  rw [RingEquiv.apply_symm_apply]
  change Ideal.Quotient.mk (Ideal.span {D.f}) (laurentBasisAut e (AddMonoidAlgebra.single v 1)) =
    Ideal.Quotient.mk (Ideal.span {D.f}) (AddMonoidAlgebra.single (e v) 1)
  congr 1
  change AddMonoidAlgebra.mapDomain e (AddMonoidAlgebra.single v 1) =
    AddMonoidAlgebra.single (e v) 1
  exact AddMonoidAlgebra.mapDomain_single

end LedrappierBasisBridge

/-- **Theorem 4(b) — Untwisted unconditional reduction of `f_3 ∘ π` to `∫ f_3` on any commuting
extension of Ledrappier's system for the 2D square configuration `(T_1, T_2, T_1 T_2)`.** -/
theorem theorem4b_ledrappier_extension_reduction_untwisted
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    (sys : CommutingMPS Y μY 3)
    (π : Y → LedrappierSpace)
    (hπ_mp : @MeasurePreserving Y LedrappierSpace mY ledMeas π μY ledHaar)
    (hlift :
      (∀ y, π (sys.T 0 y) = ledrappierAdapted_phi2.dualShiftHom ![1, 0] (π y)) ∧
      (∀ y, π (sys.T 1 y) = ledrappierAdapted_phi2.dualShiftHom ![0, 1] (π y)) ∧
      (∀ y, π (sys.T 2 y) = ledrappierAdapted_phi2.dualShiftHom ![1, 1] (π y)))
    (f₀ f₁ : Y → ℂ) (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_bdd : ∃ C : ℝ, ∀ y, ‖f₀ y‖ ≤ C) (hf₁_bdd : ∃ C : ℝ, ∀ y, ‖f₁ y‖ ≤ C)
    (f₃ : LedrappierSpace → ℂ) (hf₃_meas : @Measurable LedrappierSpace ℂ ledMeas _ f₃)
    (hf₃_bdd : ∃ C : ℝ, ∀ x, ‖f₃ x‖ ≤ C)
    (hHK : HostKraLocalCriterion) :
    let f : Fin 3 → Y → ℂ := ![f₀, f₁, fun y => f₃ (π y) - ∫ x, f₃ x ∂ledHaar]
    (∀ᵐ y ∂μY,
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
        atTop (nhds 0)) := by
  let : MeasurableSpace LedrappierSpace := ledMeas
  let : MeasurableSpace ledrappierAdapted_negPhi3.Xf := ledrappierAdapted_negPhi3.measXf
  have : IsProbabilityMeasure ledHaar := ⟨dualHaarMeasure_univ ledrappierAdapted_phi2.Mring⟩
  have : IsProbabilityMeasure ledrappierAdapted_negPhi3.haarXf :=
    ⟨dualHaarMeasure_univ ledrappierAdapted_negPhi3.Mring⟩
  let Φ₃ := ledDualBasisHom ledrappierBasis3 ledrappierAdapted_negPhi3 rfl
  let Φ₃inv := ledDualBasisHomInv ledrappierBasis3 ledrappierAdapted_negPhi3 rfl
  have hΦ₃_mp := ledDualBasisHom_mp ledrappierBasis3 ledrappierAdapted_negPhi3 rfl
  have hΦ₃inv_mp := ledDualBasisHomInv_mp ledrappierBasis3 ledrappierAdapted_negPhi3 rfl
  let π' : Y → ledrappierAdapted_negPhi3.Xf := Φ₃ ∘ π
  have hπ'_mp : MeasurePreserving π' μY ledrappierAdapted_negPhi3.haarXf :=
    hΦ₃_mp.comp hπ_mp
  let v' : Fin 3 → Fin 2 → ℤ :=
    ![ledrappierBasis3 ![1, 0], ledrappierBasis3 ![0, 1], ledrappierBasis3 ![1, 1]]
  have hlift' : ∀ (m : Fin 3) (y : Y),
      π' (sys.T m y) = ledrappierAdapted_negPhi3.dualShiftHom (v' m) (π' y) := by
    intro m y
    fin_cases m
    · change Φ₃ (π (sys.T 0 y)) = _
      rw [hlift.1 y]
      exact ledDualBasisHom_equivariant ledrappierBasis3 ledrappierAdapted_negPhi3 rfl ![1, 0] (π y)
    · change Φ₃ (π (sys.T 1 y)) = _
      rw [hlift.2.1 y]
      exact ledDualBasisHom_equivariant ledrappierBasis3 ledrappierAdapted_negPhi3 rfl ![0, 1] (π y)
    · change Φ₃ (π (sys.T 2 y)) = _
      rw [hlift.2.2 y]
      exact ledDualBasisHom_equivariant ledrappierBasis3 ledrappierAdapted_negPhi3 rfl ![1, 1] (π y)
  have hl0 : v' 2 (Fin.last 1) ≠ 0 := by decide
  have hldist : ∀ m : Fin 3, m ≠ 2 → v' 2 (Fin.last 1) ≠ v' m (Fin.last 1) := by
    intro m hm
    fin_cases m
    · decide
    · decide
    · exact (hm rfl).elim
  let c₃ : ℂ := ∫ x, f₃ x ∂ledHaar
  let fl : ledrappierAdapted_negPhi3.Xf → ℂ := fun z => f₃ (Φ₃inv z) - c₃
  have hfl_meas : Measurable fl :=
    (hf₃_meas.comp hΦ₃inv_mp.measurable).sub measurable_const
  have hfl_bdd : ∃ C : ℝ, ∀ z, ‖fl z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hf₃_bdd
    exact ⟨C + ‖c₃‖, fun z => le_trans (norm_sub_le _ _) (add_le_add (hC _) le_rfl)⟩
  have hfl_zero : ∫ z, fl z ∂ledrappierAdapted_negPhi3.haarXf = 0 := by
    have hf₃_int : Integrable f₃ ledHaar := by
      obtain ⟨C, hC⟩ := hf₃_bdd
      exact Integrable.of_bound hf₃_meas.aestronglyMeasurable (max C 0)
        (ae_of_all _ fun x => le_trans (hC x) (le_max_left _ _))
    have hcomp_int : Integrable (f₃ ∘ Φ₃inv) ledrappierAdapted_negPhi3.haarXf :=
      hΦ₃inv_mp.integrable_comp_of_integrable hf₃_int
    have hmap := integral_map hΦ₃inv_mp.measurable.aemeasurable
      (by rw [hΦ₃inv_mp.map_eq]; exact hf₃_meas.aestronglyMeasurable)
    rw [hΦ₃inv_mp.map_eq] at hmap
    change ∫ z, ((f₃ ∘ Φ₃inv) z - c₃) ∂ledrappierAdapted_negPhi3.haarXf = 0
    rw [integral_sub hcomp_int (integrable_const c₃), integral_const]
    simp [Function.comp_apply, c₃, hmap, Φ₃inv]
  have hf_slot : (![f₀, f₁, fun y => f₃ (π y) - c₃] : Fin 3 → Y → ℂ) 2 = fl ∘ π' := by
    funext y
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Function.comp_apply, fl, π']
    rw [ledDualBasisHom_left_inv ledrappierBasis3 ledrappierAdapted_negPhi3 rfl (π y)]
  exact theorem4b_principal_algebraic_untwisted ledrappierAdapted_negPhi3 sys π' hπ'_mp
    v' hlift' 2 hl0 hldist fl hfl_meas hfl_bdd hfl_zero
    ![f₀, f₁, fun y => f₃ (π y) - c₃] hf_slot
    (fun m hm => by
      fin_cases m
      · exact hf₀_meas
      · exact hf₁_meas
      · exact (hm rfl).elim)
    (fun m hm => by
      fin_cases m
      · exact hf₀_bdd
      · exact hf₁_bdd
      · exact (hm rfl).elim)
    hHK

/-- **Theorem 4(b) — One-ratio unitary-cocycle twisted unconditional reduction of `f_3 ∘ π` to
`∫ f_3` on any commuting extension of Ledrappier's system for `(T_1, T_2, T_1 T_2)`.** -/
theorem theorem4b_ledrappier_extension_reduction_twisted
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    {d₀ : ℕ} (sys : CommutingMPS Y μY 3)
    (π : Y → LedrappierSpace)
    (hπ_mp : @MeasurePreserving Y LedrappierSpace mY ledMeas π μY ledHaar)
    (hlift :
      (∀ y, π (sys.T 0 y) = ledrappierAdapted_phi2.dualShiftHom ![1, 0] (π y)) ∧
      (∀ y, π (sys.T 1 y) = ledrappierAdapted_phi2.dualShiftHom ![0, 1] (π y)) ∧
      (∀ y, π (sys.T 2 y) = ledrappierAdapted_phi2.dualShiftHom ![1, 1] (π y)))
    (i j : Fin 3) (hij : i ≠ j) (hi2 : i ≠ 2) (hj2 : j ≠ 2)
    (A : Y → Matrix.unitaryGroup (Fin d₀) ℂ) (hA : Measurable A)
    (a₀ b₀ : Fin d₀)
    (f₀ f₁ : Y → ℂ) (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_bdd : ∃ C : ℝ, ∀ y, ‖f₀ y‖ ≤ C) (hf₁_bdd : ∃ C : ℝ, ∀ y, ‖f₁ y‖ ≤ C)
    (f₃ : LedrappierSpace → ℂ) (hf₃_meas : @Measurable LedrappierSpace ℂ ledMeas _ f₃)
    (hf₃_bdd : ∃ C : ℝ, ∀ x, ‖f₃ x‖ ≤ C)
    (hHK : HostKraLocalCriterion) :
    let f : Fin 3 → Y → ℂ := ![f₀, f₁, fun y => f₃ (π y) - ∫ x, f₃ x ∂ledHaar]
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
        atTop (nhds 0)) := by
  let : MeasurableSpace LedrappierSpace := ledMeas
  let : MeasurableSpace ledrappierAdapted_negPhi3.Xf := ledrappierAdapted_negPhi3.measXf
  have : IsProbabilityMeasure ledHaar := ⟨dualHaarMeasure_univ ledrappierAdapted_phi2.Mring⟩
  have : IsProbabilityMeasure ledrappierAdapted_negPhi3.haarXf :=
    ⟨dualHaarMeasure_univ ledrappierAdapted_negPhi3.Mring⟩
  let Φ₃ := ledDualBasisHom ledrappierBasis3 ledrappierAdapted_negPhi3 rfl
  let Φ₃inv := ledDualBasisHomInv ledrappierBasis3 ledrappierAdapted_negPhi3 rfl
  have hΦ₃_mp := ledDualBasisHom_mp ledrappierBasis3 ledrappierAdapted_negPhi3 rfl
  have hΦ₃inv_mp := ledDualBasisHomInv_mp ledrappierBasis3 ledrappierAdapted_negPhi3 rfl
  let π' : Y → ledrappierAdapted_negPhi3.Xf := Φ₃ ∘ π
  have hπ'_mp : MeasurePreserving π' μY ledrappierAdapted_negPhi3.haarXf :=
    hΦ₃_mp.comp hπ_mp
  let v' : Fin 3 → Fin 2 → ℤ :=
    ![ledrappierBasis3 ![1, 0], ledrappierBasis3 ![0, 1], ledrappierBasis3 ![1, 1]]
  have hlift' : ∀ (m : Fin 3) (y : Y),
      π' (sys.T m y) = ledrappierAdapted_negPhi3.dualShiftHom (v' m) (π' y) := by
    intro m y
    fin_cases m
    · change Φ₃ (π (sys.T 0 y)) = _
      rw [hlift.1 y]
      exact ledDualBasisHom_equivariant ledrappierBasis3 ledrappierAdapted_negPhi3 rfl ![1, 0] (π y)
    · change Φ₃ (π (sys.T 1 y)) = _
      rw [hlift.2.1 y]
      exact ledDualBasisHom_equivariant ledrappierBasis3 ledrappierAdapted_negPhi3 rfl ![0, 1] (π y)
    · change Φ₃ (π (sys.T 2 y)) = _
      rw [hlift.2.2 y]
      exact ledDualBasisHom_equivariant ledrappierBasis3 ledrappierAdapted_negPhi3 rfl ![1, 1] (π y)
  have hl0 : v' 2 (Fin.last 1) ≠ 0 := by decide
  have hldist : ∀ m : Fin 3, m ≠ 2 → v' 2 (Fin.last 1) ≠ v' m (Fin.last 1) := by
    intro m hm
    fin_cases m
    · decide
    · decide
    · exact (hm rfl).elim
  let c₃ : ℂ := ∫ x, f₃ x ∂ledHaar
  let fl : ledrappierAdapted_negPhi3.Xf → ℂ := fun z => f₃ (Φ₃inv z) - c₃
  have hfl_meas : Measurable fl :=
    (hf₃_meas.comp hΦ₃inv_mp.measurable).sub measurable_const
  have hfl_bdd : ∃ C : ℝ, ∀ z, ‖fl z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hf₃_bdd
    exact ⟨C + ‖c₃‖, fun z => le_trans (norm_sub_le _ _) (add_le_add (hC _) le_rfl)⟩
  have hfl_zero : ∫ z, fl z ∂ledrappierAdapted_negPhi3.haarXf = 0 := by
    have hf₃_int : Integrable f₃ ledHaar := by
      obtain ⟨C, hC⟩ := hf₃_bdd
      exact Integrable.of_bound hf₃_meas.aestronglyMeasurable (max C 0)
        (ae_of_all _ fun x => le_trans (hC x) (le_max_left _ _))
    have hcomp_int : Integrable (f₃ ∘ Φ₃inv) ledrappierAdapted_negPhi3.haarXf :=
      hΦ₃inv_mp.integrable_comp_of_integrable hf₃_int
    have hmap := integral_map hΦ₃inv_mp.measurable.aemeasurable
      (by rw [hΦ₃inv_mp.map_eq]; exact hf₃_meas.aestronglyMeasurable)
    rw [hΦ₃inv_mp.map_eq] at hmap
    change ∫ z, ((f₃ ∘ Φ₃inv) z - c₃) ∂ledrappierAdapted_negPhi3.haarXf = 0
    rw [integral_sub hcomp_int (integrable_const c₃), integral_const]
    simp [Function.comp_apply, c₃, hmap, Φ₃inv]
  have hf_slot : (![f₀, f₁, fun y => f₃ (π y) - c₃] : Fin 3 → Y → ℂ) 2 = fl ∘ π' := by
    funext y
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Function.comp_apply, fl, π']
    rw [ledDualBasisHom_left_inv ledrappierBasis3 ledrappierAdapted_negPhi3 rfl (π y)]
  exact theorem4b_principal_algebraic_twisted ledrappierAdapted_negPhi3 sys π' hπ'_mp
    v' hlift' 2 i j hij hi2 hj2 hl0 hldist A hA a₀ b₀ fl hfl_meas hfl_bdd hfl_zero
    ![f₀, f₁, fun y => f₃ (π y) - c₃] hf_slot
    (fun m hm => by
      fin_cases m
      · exact hf₀_meas
      · exact hf₁_meas
      · exact (hm rfl).elim)
    (fun m hm => by
      fin_cases m
      · exact hf₀_bdd
      · exact hf₁_bdd
      · exact (hm rfl).elim)
    hHK

/-- **Theorem 4(b) — Combined untwisted & unitary-cocycle twisted extension reduction on
Ledrappier's three-dot system for `(T_1, T_2, T_1 T_2)`.** -/
theorem theorem4b_ledrappier_extension_reduction
    {Y : Type*} [mY : MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    (sys : CommutingMPS Y μY 3)
    (π : Y → LedrappierSpace)
    (hπ_mp : @MeasurePreserving Y LedrappierSpace mY ledMeas π μY ledHaar)
    (hlift :
      (∀ y, π (sys.T 0 y) = ledrappierAdapted_phi2.dualShiftHom ![1, 0] (π y)) ∧
      (∀ y, π (sys.T 1 y) = ledrappierAdapted_phi2.dualShiftHom ![0, 1] (π y)) ∧
      (∀ y, π (sys.T 2 y) = ledrappierAdapted_phi2.dualShiftHom ![1, 1] (π y)))
    (f₀ f₁ : Y → ℂ) (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_bdd : ∃ C : ℝ, ∀ y, ‖f₀ y‖ ≤ C) (hf₁_bdd : ∃ C : ℝ, ∀ y, ‖f₁ y‖ ≤ C)
    (f₃ : LedrappierSpace → ℂ) (hf₃_meas : @Measurable LedrappierSpace ℂ ledMeas _ f₃)
    (hf₃_bdd : ∃ C : ℝ, ∀ x, ‖f₃ x‖ ≤ C)
    (hHK : HostKraLocalCriterion) :
    let f : Fin 3 → Y → ℂ := ![f₀, f₁, fun y => f₃ (π y) - ∫ x, f₃ x ∂ledHaar]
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
          atTop (nhds 0))) :=
  ⟨theorem4b_ledrappier_extension_reduction_untwisted sys π hπ_mp hlift f₀ f₁
      hf₀_meas hf₁_meas hf₀_bdd hf₁_bdd f₃ hf₃_meas hf₃_bdd hHK,
   fun _ i j hij hi2 hj2 A hA a₀ b₀ =>
     theorem4b_ledrappier_extension_reduction_twisted sys π hπ_mp hlift i j hij hi2 hj2
       A hA a₀ b₀ f₀ f₁ hf₀_meas hf₁_meas hf₀_bdd hf₁_bdd f₃ hf₃_meas hf₃_bdd hHK⟩

/-- **Theorem 4(b) — Simultaneous pointwise convergence of the 2D square average on Ledrappier's
three-dot system for all nilsequences.** -/
theorem theorem4b_ledrappier_square_convergence
    (f₁ f₂ f₃ : LedrappierSpace → ℂ)
    (hf₁_meas : @Measurable LedrappierSpace ℂ ledMeas _ f₁)
    (hf₂_meas : @Measurable LedrappierSpace ℂ ledMeas _ f₂)
    (hf₃_meas : @Measurable LedrappierSpace ℂ ledMeas _ f₃)
    (hf₁_bdd : ∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C)
    (hf₂_bdd : ∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C)
    (hf₃_bdd : ∃ C : ℝ, ∀ x, ‖f₃ x‖ ≤ C)
    (hHK : HostKraLocalCriterion)
    (hLeib : LeibmanNilsequenceConvergence) :
    letI : MeasurableSpace LedrappierSpace := ledMeas
    ∀ᵐ x ∂ledHaar, ∀ w : ℤ → ℂ, IsNilsequence w →
      ∃ Lw : ℂ,
        Tendsto (fun N : ℕ =>
          ((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n)
          atTop (nhds Lw) ∧
        Tendsto (fun N : ℕ =>
          multAvg (fun n => w (n : ℤ))
            (prodSeq ![ledT1, ledT2, ledT12] ![f₁, f₂, f₃] x) N)
          atTop (nhds (Lw * (∫ y, f₁ y ∂ledHaar) * (∫ y, f₂ y ∂ledHaar) * (∫ y, f₃ y ∂ledHaar))) := by
  let : MeasurableSpace LedrappierSpace := ledMeas
  let : MeasurableSpace ledrappierAdapted_phi1.Xf := ledrappierAdapted_phi1.measXf
  have : IsProbabilityMeasure ledHaar := ⟨dualHaarMeasure_univ ledrappierAdapted_phi2.Mring⟩
  have : IsProbabilityMeasure ledrappierAdapted_phi1.haarXf :=
    ⟨dualHaarMeasure_univ ledrappierAdapted_phi1.Mring⟩
  let c₁ : ℂ := ∫ y, f₁ y ∂ledHaar
  let c₂ : ℂ := ∫ y, f₂ y ∂ledHaar
  let c₃ : ℂ := ∫ y, f₃ y ∂ledHaar
  let g₁ : LedrappierSpace → ℂ := fun x => f₁ x - c₁
  let g₂ : LedrappierSpace → ℂ := fun x => f₂ x - c₂
  let g₃ : LedrappierSpace → ℂ := fun x => f₃ x - c₃
  -- Stage 1: peel `f₃ - c₃` on `(T_1, T_2, T_1 T_2)` via `ledrappierAdapted_negPhi3`.
  let sys3 : CommutingMPS LedrappierSpace ledHaar 3 :=
    ledAction.toCommutingMPS
      ![Multiplicative.ofAdd ![1, 0], Multiplicative.ofAdd ![0, 1], Multiplicative.ofAdd ![1, 1]]
  have hsys3_T : sys3.T = ![ledT1, ledT2, ledT12] := by
    funext m; fin_cases m <;> ext x <;> rfl
  have hstage3_raw := theorem4b_ledrappier_extension_reduction_untwisted sys3 id
    (MeasurePreserving.id ledHaar)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    f₁ f₂ hf₁_meas hf₂_meas hf₁_bdd hf₂_bdd f₃ hf₃_meas hf₃_bdd hHK
  have hstage3 : ∀ᵐ x ∂ledHaar, ∀ w : ℤ → ℂ, IsNilsequence w →
      Tendsto (fun N : ℕ =>
        multAvg (fun n => w (n : ℤ))
          (prodSeq ![ledT1, ledT2, ledT12] ![f₁, f₂, g₃] x) N)
        atTop (nhds 0) := by
    filter_upwards [hstage3_raw.1] with x hx
    simpa [hsys3_T, g₃, c₃] using hx.2
  -- Stage 2: peel `f₁ - c₁` on `(T_1, T_2)` via `ledrappierAdapted_phi1`.
  let sys2 : CommutingMPS LedrappierSpace ledHaar 2 :=
    ledAction.toCommutingMPS ![Multiplicative.ofAdd ![1, 0], Multiplicative.ofAdd ![0, 1]]
  have hsys2_T : sys2.T = ![ledT1, ledT2] := by
    funext m; fin_cases m <;> ext x <;> rfl
  let Φ₁ := ledDualBasisHom ledrappierBasis1 ledrappierAdapted_phi1 rfl
  let Φ₁inv := ledDualBasisHomInv ledrappierBasis1 ledrappierAdapted_phi1 rfl
  have hΦ₁_mp := ledDualBasisHom_mp ledrappierBasis1 ledrappierAdapted_phi1 rfl
  have hΦ₁inv_mp := ledDualBasisHomInv_mp ledrappierBasis1 ledrappierAdapted_phi1 rfl
  let v₁ : Fin 2 → Fin 2 → ℤ := ![ledrappierBasis1 ![1, 0], ledrappierBasis1 ![0, 1]]
  have hlift₁ : ∀ (m : Fin 2) (x : LedrappierSpace),
      Φ₁ (sys2.T m x) = ledrappierAdapted_phi1.dualShiftHom (v₁ m) (Φ₁ x) := by
    intro m x
    fin_cases m
    · exact ledDualBasisHom_equivariant ledrappierBasis1 ledrappierAdapted_phi1 rfl ![1, 0] x
    · exact ledDualBasisHom_equivariant ledrappierBasis1 ledrappierAdapted_phi1 rfl ![0, 1] x
  let fl₁ : ledrappierAdapted_phi1.Xf → ℂ := fun z => f₁ (Φ₁inv z) - c₁
  have hfl₁_meas : Measurable fl₁ :=
    (hf₁_meas.comp hΦ₁inv_mp.measurable).sub measurable_const
  have hfl₁_bdd : ∃ C : ℝ, ∀ z, ‖fl₁ z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hf₁_bdd
    exact ⟨C + ‖c₁‖, fun z => le_trans (norm_sub_le _ _) (add_le_add (hC _) le_rfl)⟩
  have hfl₁_zero : ∫ z, fl₁ z ∂ledrappierAdapted_phi1.haarXf = 0 := by
    have hf₁_int : Integrable f₁ ledHaar := by
      obtain ⟨C, hC⟩ := hf₁_bdd
      exact Integrable.of_bound hf₁_meas.aestronglyMeasurable (max C 0)
        (ae_of_all _ fun x => le_trans (hC x) (le_max_left _ _))
    have hcomp_int : Integrable (f₁ ∘ Φ₁inv) ledrappierAdapted_phi1.haarXf :=
      hΦ₁inv_mp.integrable_comp_of_integrable hf₁_int
    have hmap := integral_map hΦ₁inv_mp.measurable.aemeasurable
      (by rw [hΦ₁inv_mp.map_eq]; exact hf₁_meas.aestronglyMeasurable)
    rw [hΦ₁inv_mp.map_eq] at hmap
    change ∫ z, ((f₁ ∘ Φ₁inv) z - c₁) ∂ledrappierAdapted_phi1.haarXf = 0
    rw [integral_sub hcomp_int (integrable_const c₁), integral_const]
    simp [Function.comp_apply, c₁, hmap, Φ₁inv]
  have hstage1_raw := theorem4b_principal_algebraic_untwisted ledrappierAdapted_phi1 sys2
    Φ₁ hΦ₁_mp v₁ hlift₁ 0 (by decide)
    (fun m hm => by fin_cases m; exact (hm rfl).elim; decide)
    fl₁ hfl₁_meas hfl₁_bdd hfl₁_zero ![g₁, f₂]
    (by
      funext x
      simp only [Matrix.cons_val_zero, Function.comp_apply, g₁, fl₁]
      rw [ledDualBasisHom_left_inv ledrappierBasis1 ledrappierAdapted_phi1 rfl x])
    (fun m hm => by fin_cases m; exact (hm rfl).elim; exact hf₂_meas)
    (fun m hm => by fin_cases m; exact (hm rfl).elim; exact hf₂_bdd)
    hHK
  have hstage1 : ∀ᵐ x ∂ledHaar, ∀ w : ℤ → ℂ, IsNilsequence w →
      Tendsto (fun N : ℕ =>
        multAvg (fun n => w (n : ℤ)) (prodSeq ![ledT1, ledT2] ![g₁, f₂] x) N)
        atTop (nhds 0) := by
    filter_upwards [hstage1_raw.1] with x hx
    simpa [hsys2_T] using hx.2
  -- Stage 3: peel `f₂ - c₂` on `(T_2)` via `ledrappierAdapted_phi2`.
  let sys1 : CommutingMPS LedrappierSpace ledHaar 1 :=
    ledAction.toCommutingMPS ![Multiplicative.ofAdd ![0, 1]]
  have hsys1_T : sys1.T = ![ledT2] := by
    funext m; fin_cases m; ext x; rfl
  have hg₂_meas : Measurable g₂ := hf₂_meas.sub measurable_const
  have hg₂_bdd : ∃ C : ℝ, ∀ x, ‖g₂ x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hf₂_bdd
    exact ⟨C + ‖c₂‖, fun x => le_trans (norm_sub_le _ _) (add_le_add (hC x) le_rfl)⟩
  have hg₂_zero : ∫ x, g₂ x ∂ledHaar = 0 := by
    have hf₂_int : Integrable f₂ ledHaar := by
      obtain ⟨C, hC⟩ := hf₂_bdd
      exact Integrable.of_bound hf₂_meas.aestronglyMeasurable (max C 0)
        (ae_of_all _ fun x => le_trans (hC x) (le_max_left _ _))
    rw [integral_sub hf₂_int (integrable_const c₂)]
    simp [c₂]
  have hstage2_raw := theorem4b_principal_algebraic_untwisted ledrappierAdapted_phi2 sys1
    id (MeasurePreserving.id ledHaar) ![![0, 1]]
    (fun m _ => by fin_cases m; rfl)
    0 (by decide) (fun m hm => by fin_cases m; exact (hm rfl).elim)
    g₂ hg₂_meas hg₂_bdd hg₂_zero ![g₂] rfl
    (fun m hm => by fin_cases m; exact (hm rfl).elim)
    (fun m hm => by fin_cases m; exact (hm rfl).elim)
    hHK
  have hstage2 : ∀ᵐ x ∂ledHaar, ∀ w : ℤ → ℂ, IsNilsequence w →
      Tendsto (fun N : ℕ =>
        multAvg (fun n => w (n : ℤ)) (prodSeq ![ledT2] ![g₂] x) N)
        atTop (nhds 0) := by
    filter_upwards [hstage2_raw.1] with x hx
    simpa [hsys1_T] using hx.2
  -- Combine all three stages on a single conull set.
  filter_upwards [hstage3, hstage1, hstage2] with x hx3 hx1 hx2 w hw
  obtain ⟨Lw, hLw⟩ := leibman_nilsequence_converges hLeib hw
  refine ⟨Lw, hLw, ?_⟩
  have hdecomp : ∀ n : ℤ,
      prodSeq ![ledT1, ledT2, ledT12] ![f₁, f₂, f₃] x n =
        prodSeq ![ledT1, ledT2, ledT12] ![f₁, f₂, g₃] x n +
        c₃ * prodSeq ![ledT1, ledT2] ![g₁, f₂] x n +
        (c₁ * c₃) * prodSeq ![ledT2] ![g₂] x n +
        (if 1 ≤ n then c₁ * c₂ * c₃ else 0) := by
    intro n
    unfold prodSeq
    split_ifs with hn
    · simp only [Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, g₁, g₂, g₃]
      ring
    · simp
  have havg_eq : ∀ᶠ N : ℕ in atTop,
      multAvg (fun n => w (n : ℤ)) (prodSeq ![ledT1, ledT2, ledT12] ![f₁, f₂, f₃] x) N =
        multAvg (fun n => w (n : ℤ)) (prodSeq ![ledT1, ledT2, ledT12] ![f₁, f₂, g₃] x) N +
        c₃ * multAvg (fun n => w (n : ℤ)) (prodSeq ![ledT1, ledT2] ![g₁, f₂] x) N +
        (c₁ * c₃) * multAvg (fun n => w (n : ℤ)) (prodSeq ![ledT2] ![g₂] x) N +
        (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n) * (c₁ * c₂ * c₃) := by
    refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    rw [show prodSeq ![ledT1, ledT2, ledT12] ![f₁, f₂, f₃] x = fun n =>
        prodSeq ![ledT1, ledT2, ledT12] ![f₁, f₂, g₃] x n +
        c₃ * prodSeq ![ledT1, ledT2] ![g₁, f₂] x n +
        (c₁ * c₃) * prodSeq ![ledT2] ![g₂] x n +
        (if 1 ≤ n then c₁ * c₂ * c₃ else 0) from funext hdecomp]
    rw [multAvg_add_seq, multAvg_add_seq, multAvg_add_seq,
      multAvg_const_mul_seq, multAvg_const_mul_seq, multAvg_const_indicator w _ hN]
  have hlim : Tendsto (fun N : ℕ =>
      multAvg (fun n => w (n : ℤ)) (prodSeq ![ledT1, ledT2, ledT12] ![f₁, f₂, g₃] x) N +
      c₃ * multAvg (fun n => w (n : ℤ)) (prodSeq ![ledT1, ledT2] ![g₁, f₂] x) N +
      (c₁ * c₃) * multAvg (fun n => w (n : ℤ)) (prodSeq ![ledT2] ![g₂] x) N +
      (((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n) * (c₁ * c₂ * c₃))
      atTop (nhds (Lw * c₁ * c₂ * c₃)) := by
    have h1 := hx3 w hw
    have h2 := (hx1 w hw).const_mul c₃
    have h3 := (hx2 w hw).const_mul (c₁ * c₃)
    have h4 := hLw.mul_const (c₁ * c₂ * c₃)
    have htot := ((h1.add h2).add h3).add h4
    have hval : (0 : ℂ) + c₃ * 0 + (c₁ * c₃) * 0 + Lw * (c₁ * c₂ * c₃) = Lw * c₁ * c₂ * c₃ := by
      ring
    rwa [hval] at htot
  exact hlim.congr' (havg_eq.mono fun _ h => h.symm)

end BoxGowers
