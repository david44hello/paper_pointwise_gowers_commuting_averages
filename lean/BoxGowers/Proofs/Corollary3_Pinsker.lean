/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Proofs.Theorem2_Halfspace
public import BoxGowers.Proofs.Lemma9_CRS
public import Mathlib.Algebra.Module.PID
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.MeasureTheory.Function.Floor

/-!
# BoxGowers.Proofs.Corollary3_Pinsker — Self-Contained `ℤ^r`-Pinsker Reduction (Corollary 3)

Complete Lean 4 formalization of Corollary 3 (`cor:pinsker`) of
the paper, covering both the untwisted case (`prodSeq`) and the one-ratio unitary-cocycle
twisted case (`twistedProdSeq`):
1. Structure splitting `fg_abelian_split_finite_prod_free` of any finitely generated abelian
   group `G` as `G ≃* F × Multiplicative (Fin r → ℤ)` with finite torsion group `F`.
2. Explicit construction of a surjective `l`-transverse homomorphism `φ₁ : ℤ^{d+1} → ℤ`
   avoiding finitely many nonzero vectors (`exists_surjective_hom_avoiding`).
3. Box-tiling comparison proving `pinskerFactorZr α₁ ≤ pinskerFactor α` for the restricted
   free-part action `α₁`.
4. Dyadic quantization of bounded `f_l` into `F`-invariant finite partitions `P'_j`, Lemma 9
   (`lemma9_halfspace_tail_in_pinsker`), Theorem 2(b), and `l1_approx_transfer_gowers_and_nil`
   yielding `corollary3_pinsker_untwisted` and `corollary3_pinsker_twisted`.
-/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace DirectSum
open MeasureTheory Filter Topology

set_option warn.classDefReducibility false

namespace BoxGowers

/-! ### 1. Structure theorem for finitely generated abelian groups -/

section FGAbelianSplit

private lemma module_finite_int_additive {G : Type*} [CommGroup G] [Group.FG G] :
    Module.Finite ℤ (Additive G) := by
  classical
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG G
  rw [Module.finite_def]
  refine ⟨S.image Additive.ofMul, ?_⟩
  rw [eq_top_iff]
  intro x _
  let M : Submodule ℤ (Additive G) := Submodule.span ℤ (S.image Additive.ofMul : Set (Additive G))
  let H : Subgroup G :=
    { carrier := { g : G | Additive.ofMul g ∈ M }
      one_mem' := by simp [M]
      mul_mem' := fun {a b} ha hb => by
        show Additive.ofMul (a * b) ∈ M
        rw [ofMul_mul]
        exact M.add_mem ha hb
      inv_mem' := fun {a} ha => by
        show Additive.ofMul a⁻¹ ∈ M
        rw [ofMul_inv]
        exact M.neg_mem ha }
  have hSsub : (S : Set G) ⊆ (H : Set G) := fun s hs => by
    show Additive.ofMul s ∈ M
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Additive.ofMul hs))
  have htop : ⊤ ≤ H := by
    rw [← hS]
    exact (Subgroup.closure_le (K := H)).mpr hSsub
  exact htop (Subgroup.mem_top (Additive.toMul x))

private lemma finite_int_quotient_span_singleton {a : ℤ} (ha : a ≠ 0) :
    Finite (ℤ ⧸ Ideal.span ({a} : Set ℤ)) := by
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  let f : Fin a.natAbs → ℤ ⧸ Ideal.span ({a} : Set ℤ) :=
    fun k => Ideal.Quotient.mk _ (k.1 : ℤ)
  refine Finite.of_surjective f fun q => ?_
  obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective q
  let r : ℤ := m % (a.natAbs : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg m (by exact_mod_cast ha_pos.ne')
  have hrlt : r < (a.natAbs : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast ha_pos)
  refine ⟨⟨r.toNat, by omega⟩, ?_⟩
  dsimp only [f]
  rw [Ideal.Quotient.eq]
  rw [Ideal.mem_span_singleton]
  have htoNat : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  rw [htoNat]
  have hdvd1 : (a.natAbs : ℤ) ∣ r - m := by
    have hdiv := Int.emod_add_mul_ediv m (a.natAbs : ℤ)
    refine ⟨-(m / (a.natAbs : ℤ)), ?_⟩
    linarith
  have hdvd2 : a ∣ (a.natAbs : ℤ) := by
    rcases Int.natAbs_eq a with h | h
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  exact dvd_trans hdvd2 hdvd1

/-- Every finitely generated abelian group `G` splits as `F × Multiplicative (Fin r → ℤ)` for a
finite commutative group `F` and some rank `r : ℕ`. -/
lemma fg_abelian_split_finite_prod_free (G : Type*) [CommGroup G] [Group.FG G] :
    ∃ (F : Type) (_ : CommGroup F) (_ : Fintype F) (r : ℕ),
      Nonempty (G ≃* F × Multiplicative (Fin r → ℤ)) := by
  classical
  have : Module.Finite ℤ (Additive G) := module_finite_int_additive
  obtain ⟨r, ι, hι_fin, p, hp_irr, e, ⟨eLin⟩⟩ :=
    Module.equiv_free_prod_directSum (R := ℤ) (M := Additive G)
  have hfin_factor : ∀ i : ι, Finite (ℤ ⧸ Ideal.span ({p i ^ e i} : Set ℤ)) := fun i =>
    finite_int_quotient_span_singleton (pow_ne_zero (e i) (hp_irr i).ne_zero)
  let Tadd := ∀ i : ι, ℤ ⧸ Ideal.span ({p i ^ e i} : Set ℤ)
  have : Finite Tadd := Pi.finite
  let F := Multiplicative Tadd
  let hF_fin : Fintype F := Fintype.ofFinite F
  let e1 : (Fin r →₀ ℤ) ≃+ (Fin r → ℤ) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv
  let e2 : (⨁ i : ι, ℤ ⧸ Ideal.span ({p i ^ e i} : Set ℤ)) ≃+ Tadd :=
    { toFun := fun x i => x i
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := fun x => DFinsupp.equivFunOnFintype.symm_apply_apply x
      right_inv := fun x => DFinsupp.equivFunOnFintype.apply_symm_apply x
      map_add' := fun x y => by ext i; rfl }
  let eAdd : Additive G ≃+ Tadd × (Fin r → ℤ) :=
    (eLin.toAddEquiv.trans (e1.prodCongr e2)).trans AddEquiv.prodComm
  let eMul : G ≃* F × Multiplicative (Fin r → ℤ) :=
    { toFun := fun g =>
        (Multiplicative.ofAdd (eAdd (Additive.ofMul g)).1,
         Multiplicative.ofAdd (eAdd (Additive.ofMul g)).2)
      invFun := fun q =>
        Additive.toMul (eAdd.symm (Multiplicative.toAdd q.1, Multiplicative.toAdd q.2))
      left_inv := fun g => by simp
      right_inv := fun ⟨a, v⟩ => by ext <;> simp
      map_mul' := fun g h => by
        apply Prod.ext
        · simp [ofMul_mul, map_add, ofAdd_add]
        · simp [ofMul_mul, map_add, ofAdd_add] }
  exact ⟨F, inferInstance, hF_fin, r, ⟨eMul⟩⟩

/-- In a split `G ≃* F × Multiplicative (Fin r → ℤ)` with finite `F`, any element of infinite
order (`orderOf g = 0`) has nonzero free-part projection `(eG g).2 ≠ 1`. -/
lemma snd_ne_one_of_orderOf_eq_zero {G F : Type*} [CommGroup G] [CommGroup F] [Fintype F]
    {r : ℕ} (eG : G ≃* F × Multiplicative (Fin r → ℤ)) {g : G} (hg : orderOf g = 0) :
    (eG g).2 ≠ 1 := by
  intro h1
  have hpos : 0 < orderOf (eG g).1 := orderOf_pos (eG g).1
  have hpow : eG (g ^ orderOf (eG g).1) = 1 := by
    rw [map_pow]
    ext
    · simp
    · simp [h1]
  have hgp : g ^ orderOf (eG g).1 = 1 := eG.injective (by simpa using hpow)
  have hdvd : orderOf g ∣ orderOf (eG g).1 := orderOf_dvd_of_pow_eq_one hgp
  rw [hg, zero_dvd_iff] at hdvd
  omega

end FGAbelianSplit

/-! ### 2. Surjective homomorphism avoiding finitely many nonzero vectors -/

/-- For any finite family of nonzero vectors `v : Fin m → (Fin (d + 1) → ℤ)`, there exists a
surjective homomorphism `φ₁ : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ))` with
`∀ i, φ₁ (Multiplicative.ofAdd (v i)) ≠ 0`. -/
lemma exists_surjective_hom_avoiding {d m : ℕ}
    (v : Fin m → Fin (d + 1) → ℤ) (hv : ∀ i, v i ≠ 0) :
    ∃ φ₁ : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ)),
      Function.Surjective φ₁ ∧ ∀ i : Fin m, φ₁ (Multiplicative.ofAdd (v i)) ≠ 0 := by
  let B : ℕ := Finset.univ.sup fun p : Fin m × Fin (d + 1) => (v p.1 p.2).natAbs
  let M : ℕ := (d + 1) * B + 2
  have hM2 : 2 ≤ M := by omega
  have hM_gt : ((d + 1) * B : ℤ) < (M : ℤ) := by
    dsimp only [M]; push_cast; linarith
  let c : Fin (d + 1) → ℤ := fun j => ((M : ℤ) ^ j.1)
  let φ₁ : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ)) :=
    { toFun := fun g => ∑ j : Fin (d + 1), c j * Multiplicative.toAdd g j
      map_mul' := fun g h => by
        simp only [toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  refine ⟨φ₁, ?_, ?_⟩
  · -- Surjectivity: `c 0 = 1`, so `φ₁ (ofAdd (Pi.single 0 n)) = n`
    intro n
    refine ⟨Multiplicative.ofAdd (Pi.single 0 n), ?_⟩
    simp only [φ₁, toAdd_ofAdd]
    rw [Finset.sum_eq_single (0 : Fin (d + 1))]
    · simp [c]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- Non-vanishing on every `v i`: largest nonzero coordinate dominates
    intro i
    have hne : ∃ j : Fin (d + 1), v i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv i (funext hall)
    let S : Finset (Fin (d + 1)) := Finset.univ.filter fun j => v i j ≠ 0
    have hSne : S.Nonempty := by
      rcases hne with ⟨j, hj⟩
      exact ⟨j, by simp [S, hj]⟩
    let jmax : Fin (d + 1) := S.max' hSne
    have hjmax_mem : jmax ∈ S := Finset.max'_mem S hSne
    have hjmax_ne : v i jmax ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
    have hgt_zero : ∀ j : Fin (d + 1), jmax < j → v i j = 0 := by
      intro j hj
      by_contra hnz
      have hmem : j ∈ S := by simp [S, hnz]
      exact not_le_of_gt hj (Finset.le_max' S j hmem)
    intro hzero
    change ∑ j : Fin (d + 1), c j * v i j = 0 at hzero
    have hsplit : c jmax * v i jmax + ∑ j ∈ Finset.univ.erase jmax, c j * v i j = 0 := by
      rwa [Finset.add_sum_erase Finset.univ (fun j => c j * v i j) (Finset.mem_univ jmax)]
    have hmain_ge : (M : ℤ) ^ jmax.1 ≤ |c jmax * v i jmax| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (M : ℤ) ^ jmax.1)]
      have h1 : (1 : ℤ) ≤ |v i jmax| := Int.one_le_abs hjmax_ne
      nlinarith [pow_nonneg (by omega : (0 : ℤ) ≤ (M : ℤ)) jmax.1]
    have hrest_le : |∑ j ∈ Finset.univ.erase jmax, c j * v i j| < (M : ℤ) ^ jmax.1 := by
      cases hj0 : jmax.1 with
      | zero =>
        have hall0 : ∑ j ∈ Finset.univ.erase jmax, c j * v i j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne' : j ≠ jmax := Finset.ne_of_mem_erase hj
          have hlt : jmax < j := by
            change jmax.1 < j.1
            have : j.1 ≠ jmax.1 := fun h => hne' (Fin.ext h)
            omega
          simp [hgt_zero j hlt]
        rw [hall0, abs_zero, pow_zero]; omega
      | succ p =>
        have hterm : ∀ j ∈ Finset.univ.erase jmax, |c j * v i j| ≤ (M : ℤ) ^ p * (B : ℤ) := by
          intro j hj
          by_cases hlt : j < jmax
          · have hjp : j.1 ≤ p := by
              change j.1 < jmax.1 at hlt
              omega
            have hpow : (M : ℤ) ^ j.1 ≤ (M : ℤ) ^ p :=
              pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ (M : ℤ)) hjp
            have hB : |v i j| ≤ (B : ℤ) := by
              have hle : (v i j).natAbs ≤ B :=
                Finset.le_sup (f := fun q : Fin m × Fin (d + 1) => (v q.1 q.2).natAbs)
                  (Finset.mem_univ (i, j))
              have h1 : |v i j| = ((v i j).natAbs : ℤ) := Int.abs_eq_natAbs _
              omega
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (M : ℤ) ^ j.1)]
            exact mul_le_mul hpow hB (abs_nonneg _) (by positivity)
          · have hne' : j ≠ jmax := Finset.ne_of_mem_erase hj
            have hgt : jmax < j := lt_of_le_of_ne (not_lt.mp hlt) hne'.symm
            rw [hgt_zero j hgt, mul_zero, abs_zero]
            positivity
        have hsum_abs : |∑ j ∈ Finset.univ.erase jmax, c j * v i j| ≤
            ∑ j ∈ Finset.univ.erase jmax, |c j * v i j| :=
          Finset.abs_sum_le_sum_abs _ _
        have hcard_le : ((Finset.univ.erase jmax).card : ℤ) ≤ (d + 1 : ℤ) := by
          have : (Finset.univ.erase jmax).card ≤ (Finset.univ : Finset (Fin (d + 1))).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
          simp only [Finset.card_univ, Fintype.card_fin] at this
          omega
        calc
          |∑ j ∈ Finset.univ.erase jmax, c j * v i j|
            ≤ ∑ j ∈ Finset.univ.erase jmax, |c j * v i j| := hsum_abs
          _ ≤ ∑ _j ∈ Finset.univ.erase jmax, ((M : ℤ) ^ p * (B : ℤ)) :=
              Finset.sum_le_sum hterm
          _ = ((Finset.univ.erase jmax).card : ℤ) * ((M : ℤ) ^ p * (B : ℤ)) := by simp
          _ ≤ (d + 1 : ℤ) * ((M : ℤ) ^ p * (B : ℤ)) := by
              exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = ((d + 1) * B : ℤ) * (M : ℤ) ^ p := by ring
          _ < (M : ℤ) * (M : ℤ) ^ p := by
              exact mul_lt_mul_of_pos_right hM_gt (by positivity)
          _ = (M : ℤ) ^ (p + 1) := by rw [pow_succ']
    have heq_abs : |c jmax * v i jmax| = |∑ j ∈ Finset.univ.erase jmax, c j * v i j| := by
      have : c jmax * v i jmax = -(∑ j ∈ Finset.univ.erase jmax, c j * v i j) := by linarith
      rw [this, abs_neg]
    linarith

/-! ### 3. Box-tiling entropy bound: `pinskerFactorZr α₁ ≤ pinskerFactor α` -/

section BoxTilingPinsker

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- Subadditivity of `shannonEntropy` for `partitionJoin` over a union of finite subsets of `G`. -/
lemma shannonEntropy_partitionJoin_union_le {G : Type*} [CommGroup G] [DecidableEq G]
    (α : AbelianMPS G X μ) (S₁ S₂ : Finset G) {ι : Type*} [Fintype ι]
    {P : X → ι} (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    shannonEntropy μ (partitionJoin α (S₁ ∪ S₂) P) ≤
      shannonEntropy μ (partitionJoin α S₁ P) + shannonEntropy μ (partitionJoin α S₂ P) := by
  have hmeas_join : ∀ S : Finset G, ∀ f : S → ι,
      MeasurableSet ((partitionJoin α S P) ⁻¹' {f}) := by
    intro S f
    have heq : (partitionJoin α S P) ⁻¹' {f} =
        ⋂ s : S, (fun x => P (α.act s.1 x)) ⁻¹' {f s} := by
      ext x; simp [partitionJoin, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun s => (α.act s.1).measurable (hP (f s))
  have hpair_meas : ∀ p : (S₁ → ι) × (S₂ → ι),
      MeasurableSet ((fun x => (partitionJoin α S₁ P x, partitionJoin α S₂ P x)) ⁻¹' {p}) := by
    rintro ⟨f₁, f₂⟩
    have heq : (fun x => (partitionJoin α S₁ P x, partitionJoin α S₂ P x)) ⁻¹' {(f₁, f₂)} =
        (partitionJoin α S₁ P) ⁻¹' {f₁} ∩ (partitionJoin α S₂ P) ⁻¹' {f₂} := by ext x; simp
    rw [heq]
    exact (hmeas_join S₁ f₁).inter (hmeas_join S₂ f₂)
  have hcomap : MeasurableSpace.comap (partitionJoin α (S₁ ∪ S₂) P) ⊤ ≤
      MeasurableSpace.comap (fun x => (partitionJoin α S₁ P x, partitionJoin α S₂ P x)) ⊤ := by
    rw [comap_top_le_iff]
    intro f
    have heq : (partitionJoin α (S₁ ∪ S₂) P) ⁻¹' {f} =
        ⋂ s : (S₁ ∪ S₂ : Finset G), (fun x => P (α.act s.1 x)) ⁻¹' {f s} := by
      ext x; simp [partitionJoin, funext_iff]
    rw [heq]
    refine MeasurableSet.iInter fun ⟨g, hg⟩ => ?_
    rcases Finset.mem_union.mp hg with hg1 | hg2
    · let E : Set ((S₁ → ι) × (S₂ → ι)) := { p | p.1 ⟨g, hg1⟩ = f ⟨g, hg⟩ }
      exact ⟨E, trivial, by ext x; simp [E, partitionJoin]⟩
    · let E : Set ((S₁ → ι) × (S₂ → ι)) := { p | p.2 ⟨g, hg2⟩ = f ⟨g, hg⟩ }
      exact ⟨E, trivial, by ext x; simp [E, partitionJoin]⟩
  calc
    shannonEntropy μ (partitionJoin α (S₁ ∪ S₂) P)
      ≤ shannonEntropy μ (fun x => (partitionJoin α S₁ P x, partitionJoin α S₂ P x)) :=
        shannonEntropy_mono_comap (hmeas_join (S₁ ∪ S₂)) hpair_meas hcomap
    _ ≤ shannonEntropy μ (partitionJoin α S₁ P) + shannonEntropy μ (partitionJoin α S₂ P) := by
        rw [← condEntropy_bot hpair_meas, ← condEntropy_bot (hmeas_join S₁),
          ← condEntropy_bot (hmeas_join S₂)]
        exact condEntropy_subadd_prod (hmeas_join S₁) (hmeas_join S₂) bot_le

/-- Subadditivity of `shannonEntropy` for `partitionJoin` over a `Finset.biUnion`. -/
lemma shannonEntropy_partitionJoin_biUnion_le {G κ : Type*} [CommGroup G] [DecidableEq G]
    (α : AbelianMPS G X μ) (I : Finset κ) (S : κ → Finset G) {ι : Type*} [Fintype ι]
    {P : X → ι} (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    shannonEntropy μ (partitionJoin α (I.biUnion S) P) ≤
      ∑ i ∈ I, shannonEntropy μ (partitionJoin α (S i) P) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h0 : shannonEntropy μ (partitionJoin α (∅ : Finset G) P) = 0 := by
      unfold shannonEntropy
      have huniq : Unique ((∅ : Finset G) → ι) := inferInstance
      rw [Fintype.sum_unique]
      have huniv : (partitionJoin α (∅ : Finset G) P) ⁻¹' {default} = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact Subsingleton.elim _ _
      rw [huniv, probReal_univ, Real.negMulLog_one]
    rw [Finset.biUnion_empty, Finset.sum_empty, h0]
  | @insert a I ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (shannonEntropy_partitionJoin_union_le α (S a) (I.biUnion S) hP)
      (add_le_add le_rfl ih)

/-- Translation invariance of `shannonEntropy μ (partitionJoin α (B.image (t * ·)) P)`. -/
lemma shannonEntropy_partitionJoin_translate {G : Type*} [CommGroup G] [DecidableEq G]
    (α : AbelianMPS G X μ) (t : G) (B : Finset G) {ι : Type*} [Fintype ι]
    {P : X → ι} (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    shannonEntropy μ (partitionJoin α (B.image fun b => t * b) P) =
      shannonEntropy μ (partitionJoin α B P) := by
  have hmeas_join : ∀ S : Finset G, ∀ f : S → ι,
      MeasurableSet ((partitionJoin α S P) ⁻¹' {f}) := by
    intro S f
    have heq : (partitionJoin α S P) ⁻¹' {f} =
        ⋂ s : S, (fun x => P (α.act s.1 x)) ⁻¹' {f s} := by
      ext x; simp [partitionJoin, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun s => (α.act s.1).measurable (hP (f s))
  rw [← shannonEntropy_measurePreserving (α.mp t) (hmeas_join B)]
  refine shannonEntropy_congr_comap (hmeas_join _)
    (fun f => (α.act t).measurable (hmeas_join B f)) ?_
  let hequiv : (B.image fun b => t * b) ≃ B :=
    { toFun := fun ⟨g, hg⟩ =>
        ⟨t⁻¹ * g, by
          rcases Finset.mem_image.mp hg with ⟨b, hb, rfl⟩
          simpa using hb⟩
      invFun := fun ⟨b, hb⟩ => ⟨t * b, Finset.mem_image_of_mem _ hb⟩
      left_inv := fun ⟨g, hg⟩ => by ext; simp
      right_inv := fun ⟨b, hb⟩ => by ext; simp }
  have hcomp : partitionJoin α (B.image fun b => t * b) P =
      (fun (f : B → ι) (s : B.image fun b => t * b) => f (hequiv s)) ∘
        ((partitionJoin α B P) ∘ α.act t) := by
    ext x ⟨g, hg⟩
    rcases Finset.mem_image.mp hg with ⟨b, hb, rfl⟩
    simp only [Function.comp_apply, partitionJoin]
    have hmul : α.act (t * b) x = α.act (t⁻¹ * (t * b)) (α.act t x) := by
      rw [← α.act_mul, mul_comm (t⁻¹ * (t * b)) t, inv_mul_cancel_left]
    rw [hmul]
    rfl
  have hcomp' : (partitionJoin α B P) ∘ α.act t =
      (fun (f : (B.image fun b => t * b) → ι) (b : B) => f (hequiv.symm b)) ∘
        partitionJoin α (B.image fun b => t * b) P := by
    ext x ⟨b, hb⟩
    simp only [Function.comp_apply, partitionJoin]
    rw [← α.act_mul, mul_comm b t]
    rfl
  apply le_antisymm
  · rw [hcomp, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono le_top
  · rw [hcomp', ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono le_top

/-- Singleton `partitionJoin` has the same Shannon entropy as `P`. -/
lemma shannonEntropy_partitionJoin_singleton {G : Type*} [CommGroup G] [DecidableEq G]
    (α : AbelianMPS G X μ) (g : G) {ι : Type*} [Fintype ι]
    {P : X → ι} (hP : ∀ i : ι, MeasurableSet (P ⁻¹' {i})) :
    shannonEntropy μ (partitionJoin α {g} P) = shannonEntropy μ P := by
  have h1 : ({g} : Finset G) = ({1} : Finset G).image (fun b => g * b) := by simp
  rw [h1, shannonEntropy_partitionJoin_translate α g {1} hP]
  have hmeas1 : ∀ f : ({1} : Finset G) → ι, MeasurableSet ((partitionJoin α {1} P) ⁻¹' {f}) := by
    intro f
    have heq : (partitionJoin α {1} P) ⁻¹' {f} = P ⁻¹' {f ⟨1, Finset.mem_singleton_self 1⟩} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, partitionJoin, funext_iff]
      constructor
      · intro h; simpa [α.act_one] using h ⟨1, Finset.mem_singleton_self 1⟩
      · rintro h ⟨b, hb⟩
        have hb1 : b = 1 := Finset.mem_singleton.mp hb
        subst hb1; simpa [α.act_one] using h
    rw [heq]; exact hP _
  refine shannonEntropy_congr_comap hmeas1 hP ?_
  apply le_antisymm
  · have hcomp : partitionJoin α {1} P = (fun i (_ : ({1} : Finset G)) => i) ∘ P := by
      ext x ⟨b, hb⟩
      have hb1 : b = 1 := Finset.mem_singleton.mp hb
      subst hb1; simp [partitionJoin, α.act_one]
    rw [hcomp, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono le_top
  · have hcomp : P = (fun f : ({1} : Finset G) → ι => f ⟨1, Finset.mem_singleton_self 1⟩) ∘
        partitionJoin α {1} P := by
      ext x; simp [partitionJoin, α.act_one]
    conv_lhs => rw [hcomp]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top

/-- **Box-tiling comparison**: if `G ≃* F × Multiplicative (Fin (d + 1) → ℤ)` with finite `F`,
and `α₁` is the restricted `ℤ^{d+1}`-action, then `pinskerFactorZr α₁ ≤ pinskerFactor α`. -/
theorem pinskerFactorZr_le_pinskerFactor
    {G F : Type*} [CommGroup G] [CommGroup F] [Fintype F] {d : ℕ}
    (eG : G ≃* F × Multiplicative (Fin (d + 1) → ℤ))
    (α : AbelianMPS G X μ) :
    let α₁ : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ :=
      { act := fun v => α.act (eG.symm (1, v))
        act_one := fun x => by
          change α.act (eG.symm 1) x = x
          rw [map_one, α.act_one]
        act_mul := fun u v x => by
          have hmul : eG.symm (1, u * v) = eG.symm (1, u) * eG.symm (1, v) := by
            rw [← map_mul, Prod.mk_mul_mk, one_mul]
          rw [hmul, α.act_mul]
        mp := fun v => α.mp (eG.symm (1, v)) }
    pinskerFactorZr α₁ ≤ pinskerFactor α := by
  classical
  intro α₁
  have hInfG : ¬ Finite G := by
    intro hfin
    have hfinZ : Finite ℤ := by
      let emb : ℤ → G := fun n => eG.symm (1, Multiplicative.ofAdd (fun _ => n))
      have hemb : Function.Injective emb := by
        intro a b hab
        have h1 := congrArg (fun g => Multiplicative.toAdd (eG g).2 0) hab
        simpa [emb] using h1
      exact Finite.of_injective emb hemb
    exact not_finite ℤ
  unfold pinskerFactor
  rw [ite_eq_right (fun h => (hInfG h).elim)]
  unfold pinskerFactorZr
  refine iSup_le fun n => iSup_le fun P => iSup_le fun hP => iSup_le fun hdyn0 => ?_
  have hP_sets : ∀ i : Fin n, MeasurableSet (P ⁻¹' {i}) := fun i =>
    hP (measurableSet_singleton i)
  have hP_all_folner : ∀ Fol : ℕ → Finset G, IsFolnerSeq Fol → dynEntropyAlong α Fol P = 0 := by
    intro Fol hFol
    -- Step 1: For every `K ≥ 1`, `dynEntropyAlong α Fol P ≤ H(P_{B_K}) / |B_K|`
    have hle_K : ∀ K : ℕ, 1 ≤ K →
        dynEntropyAlong α Fol P ≤
          shannonEntropy μ (partitionJoin α₁ ((lexFolnerBox d K).image Multiplicative.ofAdd) P) /
            ((lexFolnerBox d K).card : ℝ) := by
      intro K hK
      have hK_pos : (0 : ℤ) < (K : ℤ) := by omega
      have h2K1_pos : (0 : ℤ) < (2 * (K : ℤ) + 1) := by omega
      let BK : Finset (Fin (d + 1) → ℤ) := lexFolnerBox d K
      let Bg : Finset G := BK.image fun u => eG.symm (1, Multiplicative.ofAdd u)
      have hBg_inj : Set.InjOn (fun u : Fin (d + 1) → ℤ => eG.symm (1, Multiplicative.ofAdd u)) (BK : Set _) := by
        intro u₁ _ u₂ _ heq
        have h1 := congrArg (fun g => Multiplicative.toAdd (eG g).2) heq
        simpa using h1
      have hBg_card : Bg.card = BK.card := Finset.card_image_of_injOn hBg_inj
      have hBK_pos : 0 < BK.card := by
        have h0mem : (0 : Fin (d + 1) → ℤ) ∈ BK := by
          simp only [BK, lexFolnerBox, Fintype.mem_piFinset]
          intro j
          split_ifs
          · simp; omega
          · simp
        exact Finset.card_pos.mpr ⟨0, h0mem⟩
      have hBg_pos : (0 : ℝ) < (Bg.card : ℝ) := by
        rw [hBg_card]; exact_mod_cast hBK_pos
      have hHBg_eq : shannonEntropy μ (partitionJoin α Bg P) =
          shannonEntropy μ (partitionJoin α₁ (BK.image Multiplicative.ofAdd) P) := by
        have hmeas1 : ∀ f : Bg → Fin n, MeasurableSet ((partitionJoin α Bg P) ⁻¹' {f}) := by
          intro f
          have heq : (partitionJoin α Bg P) ⁻¹' {f} =
              ⋂ s : Bg, (fun x => P (α.act s.1 x)) ⁻¹' {f s} := by
            ext x; simp [partitionJoin, funext_iff]
          rw [heq]; exact MeasurableSet.iInter fun s => (α.act s.1).measurable (hP_sets _)
        have hmeas2 : ∀ f : (BK.image Multiplicative.ofAdd) → Fin n,
            MeasurableSet ((partitionJoin α₁ (BK.image Multiplicative.ofAdd) P) ⁻¹' {f}) := by
          intro f
          have heq : (partitionJoin α₁ (BK.image Multiplicative.ofAdd) P) ⁻¹' {f} =
              ⋂ s : (BK.image Multiplicative.ofAdd), (fun x => P (α₁.act s.1 x)) ⁻¹' {f s} := by
            ext x; simp [partitionJoin, funext_iff]
          rw [heq]; exact MeasurableSet.iInter fun s => (α₁.act s.1).measurable (hP_sets _)
        refine shannonEntropy_congr_comap hmeas1 hmeas2 ?_
        let eqv : Bg ≃ (BK.image Multiplicative.ofAdd) :=
          { toFun := fun ⟨g, hg⟩ =>
              ⟨(eG g).2, by
                rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
                simpa using Finset.mem_image_of_mem Multiplicative.ofAdd hu⟩
            invFun := fun ⟨v, hv⟩ =>
              ⟨eG.symm (1, v), by
                rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
                exact Finset.mem_image_of_mem _ hu⟩
            left_inv := fun ⟨g, hg⟩ => by
              rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
              ext; simp
            right_inv := fun ⟨v, hv⟩ => by ext; simp }
        apply le_antisymm
        · have hcomp : partitionJoin α Bg P =
              (fun (f : (BK.image Multiplicative.ofAdd) → Fin n) (s : Bg) => f (eqv s)) ∘
                partitionJoin α₁ (BK.image Multiplicative.ofAdd) P := by
            ext x ⟨g, hg⟩
            rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
            simp [partitionJoin, eqv, α₁]
          rw [hcomp, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono le_top
        · have hcomp : partitionJoin α₁ (BK.image Multiplicative.ofAdd) P =
              (fun (f : Bg → Fin n) (s : BK.image Multiplicative.ofAdd) => f (eqv.symm s)) ∘
                partitionJoin α Bg P := by
            ext x ⟨v, hv⟩
            simp [partitionJoin, eqv, α₁]
          rw [hcomp, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono le_top
      -- Define exact lattice tiling `tileOf : G → G` and `remOf : G → G` for `Bg`
      let qCoord : Fin (d + 1) → ℤ → ℤ := fun j z =>
        if j.1 = d then (z / (K : ℤ)) * (K : ℤ)
        else ((z + (K : ℤ)) / (2 * (K : ℤ) + 1)) * (2 * (K : ℤ) + 1)
      let rCoord : Fin (d + 1) → ℤ → ℤ := fun j z =>
        if j.1 = d then z % (K : ℤ)
        else (z + (K : ℤ)) % (2 * (K : ℤ) + 1) - (K : ℤ)
      have hqr_add : ∀ j z, qCoord j z + rCoord j z = z := by
        intro j z
        simp only [qCoord, rCoord]
        split_ifs
        · have := Int.emod_add_mul_ediv z (K : ℤ); linarith
        · have := Int.emod_add_mul_ediv (z + (K : ℤ)) (2 * (K : ℤ) + 1); linarith
      have hr_mem : ∀ v : Fin (d + 1) → ℤ, (fun j => rCoord j (v j)) ∈ BK := by
        intro v
        simp only [BK, lexFolnerBox, Fintype.mem_piFinset]
        intro j
        simp only [rCoord]
        split_ifs with hj
        · simp only [Finset.mem_Ico]
          exact ⟨Int.emod_nonneg _ hK_pos.ne', Int.emod_lt_of_pos _ hK_pos⟩
        · simp only [Finset.mem_Icc]
          have h1 := Int.emod_nonneg (v j + (K : ℤ)) h2K1_pos.ne'
          have h2 := Int.emod_lt_of_pos (v j + (K : ℤ)) h2K1_pos
          omega
      have hq_tile : ∀ (j : Fin (d + 1)) (z u : ℤ),
          (if j.1 = d then 0 ≤ u ∧ u < (K : ℤ) else -(K : ℤ) ≤ u ∧ u ≤ (K : ℤ)) →
          qCoord j (qCoord j z + u) = qCoord j z := by
        intro j z u hu
        simp only [qCoord] at hu ⊢
        split_ifs with hj
        · simp only [hj, ↓reduceIte] at hu
          have hdiv : ((z / (K : ℤ)) * (K : ℤ) + u) / (K : ℤ) = z / (K : ℤ) := by
            rw [add_comm, Int.add_mul_ediv_right _ _ hK_pos.ne',
              Int.ediv_eq_zero_of_lt hu.1 hu.2, zero_add]
          rw [hdiv]
        · simp only [hj, ↓reduceIte] at hu
          have hdiv : (((z + (K : ℤ)) / (2 * (K : ℤ) + 1)) * (2 * (K : ℤ) + 1) + u + (K : ℤ)) /
              (2 * (K : ℤ) + 1) = (z + (K : ℤ)) / (2 * (K : ℤ) + 1) := by
            have hrew : ((z + (K : ℤ)) / (2 * (K : ℤ) + 1)) * (2 * (K : ℤ) + 1) + u + (K : ℤ) =
                (u + (K : ℤ)) + ((z + (K : ℤ)) / (2 * (K : ℤ) + 1)) * (2 * (K : ℤ) + 1) := by ring
            rw [hrew, Int.add_mul_ediv_right _ _ h2K1_pos.ne',
              Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
          rw [hdiv]
      let tileOf : G → G := fun g =>
        eG.symm ((eG g).1, Multiplicative.ofAdd (fun j => qCoord j (Multiplicative.toAdd (eG g).2 j)))
      let remOf : G → G := fun g =>
        eG.symm (1, Multiplicative.ofAdd (fun j => rCoord j (Multiplicative.toAdd (eG g).2 j)))
      have hrem_mem : ∀ g : G, remOf g ∈ Bg := fun g =>
        Finset.mem_image.mpr ⟨fun j => rCoord j (Multiplicative.toAdd (eG g).2 j), hr_mem _, rfl⟩
      have htile_mul_rem : ∀ g : G, tileOf g * remOf g = g := by
        intro g
        apply eG.injective
        rw [map_mul]
        apply Prod.ext
        · simp [tileOf, remOf]
        · apply Multiplicative.toAdd.injective
          simp only [tileOf, remOf, Prod.snd_mul, MulEquiv.apply_symm_apply, toAdd_mul,
            toAdd_ofAdd]
          funext j
          exact hqr_add j _
      have htile_inv : ∀ (g₀ b : G), b ∈ Bg → tileOf (tileOf g₀ * b) = tileOf g₀ := by
        intro g₀ b hb
        rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
        apply eG.injective
        apply Prod.ext
        · simp [tileOf]
        · apply Multiplicative.toAdd.injective
          simp only [tileOf, MulEquiv.apply_symm_apply, map_mul, Prod.snd_mul, toAdd_mul,
            toAdd_ofAdd, Pi.add_apply]
          funext j
          simp only [BK, lexFolnerBox, Fintype.mem_piFinset] at hu
          have huj := hu j
          refine hq_tile j _ (u j) ?_
          split_ifs at huj ⊢
          · exact Finset.mem_Ico.mp huj
          · exact Finset.mem_Icc.mp huj
      -- For each `N`, split `Fol N` into interior tiles and boundary
      have hN_bound : ∀ N : ℕ,
          shannonEntropy μ (partitionJoin α (Fol N) P) / ((Fol N).card : ℝ) ≤
            shannonEntropy μ (partitionJoin α Bg P) / (Bg.card : ℝ) +
            (((Bg ×ˢ Bg).sum fun p =>
                ((Fol N).filter fun g => (p.1 * p.2⁻¹) * g ∉ Fol N).card : ℕ) : ℝ) /
              ((Fol N).card : ℝ) * shannonEntropy μ P := by
        intro N
        have hFN_pos : (0 : ℝ) < ((Fol N).card : ℝ) := by exact_mod_cast hFol.1 N
        let Anch : Finset G := ((Fol N).image tileOf).filter fun t => ∀ b ∈ Bg, t * b ∈ Fol N
        let IntSet : Finset G := Anch.biUnion fun t => Bg.image fun b => t * b
        let Bdry : Finset G := (Fol N) \ IntSet
        have hInt_sub : IntSet ⊆ Fol N := by
          intro g hg
          rcases Finset.mem_biUnion.mp hg with ⟨t, ht, hgb⟩
          rcases Finset.mem_image.mp hgb with ⟨b, hb, rfl⟩
          exact (Finset.mem_filter.mp ht).2 b hb
        have hFN_eq : Fol N = IntSet ∪ Bdry := (Finset.union_sdiff_of_subset hInt_sub).symm
        have htiles_disj : Set.PairwiseDisjoint (Anch : Set G) (fun t => Bg.image fun b => t * b) := by
          intro t₁ ht₁ t₂ ht₂ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro g hg₁ hg₂
          rcases Finset.mem_image.mp (Finset.mem_filter.mp ht₁).1 with ⟨g₁, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp ht₂).1 with ⟨g₂, _, rfl⟩
          rcases Finset.mem_image.mp hg₁ with ⟨b₁, hb₁, rfl⟩
          rcases Finset.mem_image.mp hg₂ with ⟨b₂, hb₂, heq⟩
          have ht1 := htile_inv g₁ b₁ hb₁
          have ht2 := htile_inv g₂ b₂ hb₂
          rw [heq] at ht2
          exact hne (ht1.symm.trans ht2)
        have hAnch_card : Anch.card * Bg.card ≤ (Fol N).card := by
          have hcard_int : IntSet.card = Anch.card * Bg.card := by
            rw [Finset.card_biUnion htiles_disj]
            have hEach : ∀ t ∈ Anch, (Bg.image fun b => t * b).card = Bg.card := fun t _ =>
              Finset.card_image_of_injective Bg (mul_right_injective t)
            rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
          rw [← hcard_int]
          exact Finset.card_le_card hInt_sub
        have hBdry_sub : Bdry ⊆ (Bg ×ˢ Bg).biUnion fun p =>
            (Fol N).filter fun g => (p.1 * p.2⁻¹) * g ∉ Fol N := by
          intro g hg
          rcases Finset.mem_sdiff.mp hg with ⟨hgF, hgNotInt⟩
          have hnotAnch : tileOf g ∉ Anch := by
            intro hA
            apply hgNotInt
            refine Finset.mem_biUnion.mpr ⟨tileOf g, hA, ?_⟩
            exact Finset.mem_image.mpr ⟨remOf g, hrem_mem g, htile_mul_rem g⟩
          have htMem : tileOf g ∈ (Fol N).image tileOf := Finset.mem_image_of_mem tileOf hgF
          have hex : ∃ b ∈ Bg, tileOf g * b ∉ Fol N := by
            by_contra hall
            push Not at hall
            exact hnotAnch (Finset.mem_filter.mpr ⟨htMem, hall⟩)
          rcases hex with ⟨b, hb, hnotF⟩
          refine Finset.mem_biUnion.mpr ⟨(b, remOf g), Finset.mem_product.mpr ⟨hb, hrem_mem g⟩, ?_⟩
          refine Finset.mem_filter.mpr ⟨hgF, ?_⟩
          have heq : (b * (remOf g)⁻¹) * g = tileOf g * b := by
            have h1 := htile_mul_rem g
            calc
              (b * (remOf g)⁻¹) * g = (b * (remOf g)⁻¹) * (tileOf g * remOf g) := by rw [h1]
              _ = tileOf g * (b * (remOf g * (remOf g)⁻¹)) := by
                  rw [mul_comm (b * (remOf g)⁻¹), mul_assoc, mul_left_comm (remOf g)]
              _ = tileOf g * b := by rw [mul_inv_cancel, mul_one]
          rw [heq]
          exact hnotF
        have hBdry_card : Bdry.card ≤
            (Bg ×ˢ Bg).sum fun p => ((Fol N).filter fun g => (p.1 * p.2⁻¹) * g ∉ Fol N).card :=
          le_trans (Finset.card_le_card hBdry_sub) Finset.card_biUnion_le
        have hH_Int : shannonEntropy μ (partitionJoin α IntSet P) ≤
            (Anch.card : ℝ) * shannonEntropy μ (partitionJoin α Bg P) := by
          have h1 := shannonEntropy_partitionJoin_biUnion_le α Anch
            (fun t => Bg.image fun b => t * b) hP_sets
          have h2 : ∀ t ∈ Anch,
              shannonEntropy μ (partitionJoin α (Bg.image fun b => t * b) P) =
              shannonEntropy μ (partitionJoin α Bg P) := fun t _ =>
            shannonEntropy_partitionJoin_translate α t Bg hP_sets
          rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul] at h1
          exact h1
        have hH_Bdry : shannonEntropy μ (partitionJoin α Bdry P) ≤
            (Bdry.card : ℝ) * shannonEntropy μ P := by
          have hbi : Bdry = Bdry.biUnion fun g => ({g} : Finset G) := by ext g; simp
          conv_lhs => rw [hbi]
          have h1 := shannonEntropy_partitionJoin_biUnion_le α Bdry (fun g => ({g} : Finset G)) hP_sets
          have h2 : ∀ g ∈ Bdry, shannonEntropy μ (partitionJoin α {g} P) = shannonEntropy μ P :=
            fun g _ => shannonEntropy_partitionJoin_singleton α g hP_sets
          rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul] at h1
          exact h1
        have hH_tot : shannonEntropy μ (partitionJoin α (Fol N) P) ≤
            (Anch.card : ℝ) * shannonEntropy μ (partitionJoin α Bg P) +
              (Bdry.card : ℝ) * shannonEntropy μ P := by
          conv_lhs => rw [hFN_eq]
          exact le_trans (shannonEntropy_partitionJoin_union_le α IntSet Bdry hP_sets)
            (add_le_add hH_Int hH_Bdry)
        have hAnch_div : (Anch.card : ℝ) / ((Fol N).card : ℝ) ≤ 1 / (Bg.card : ℝ) := by
          rw [div_le_div_iff₀ hFN_pos hBg_pos, one_mul]
          exact_mod_cast hAnch_card
        have hHP_nn : 0 ≤ shannonEntropy μ P := shannonEntropy_nonneg hP_sets
        have hHBg_nn : 0 ≤ shannonEntropy μ (partitionJoin α Bg P) := by
          refine shannonEntropy_nonneg fun f => ?_
          have heq : (partitionJoin α Bg P) ⁻¹' {f} =
              ⋂ s : Bg, (fun x => P (α.act s.1 x)) ⁻¹' {f s} := by
            ext x; simp [partitionJoin, funext_iff]
          rw [heq]; exact MeasurableSet.iInter fun s => (α.act s.1).measurable (hP_sets _)
        calc
          shannonEntropy μ (partitionJoin α (Fol N) P) / ((Fol N).card : ℝ)
            ≤ ((Anch.card : ℝ) * shannonEntropy μ (partitionJoin α Bg P) +
                (Bdry.card : ℝ) * shannonEntropy μ P) / ((Fol N).card : ℝ) :=
              div_le_div_of_nonneg_right hH_tot hFN_pos.le
          _ = ((Anch.card : ℝ) / ((Fol N).card : ℝ)) * shannonEntropy μ (partitionJoin α Bg P) +
                ((Bdry.card : ℝ) / ((Fol N).card : ℝ)) * shannonEntropy μ P := by ring
          _ ≤ (1 / (Bg.card : ℝ)) * shannonEntropy μ (partitionJoin α Bg P) +
                ((((Bg ×ˢ Bg).sum fun p =>
                  ((Fol N).filter fun g => (p.1 * p.2⁻¹) * g ∉ Fol N).card : ℕ) : ℝ) /
                    ((Fol N).card : ℝ)) * shannonEntropy μ P := by
              gcongr
          _ = shannonEntropy μ (partitionJoin α Bg P) / (Bg.card : ℝ) +
                ((((Bg ×ˢ Bg).sum fun p =>
                  ((Fol N).filter fun g => (p.1 * p.2⁻¹) * g ∉ Fol N).card : ℕ) : ℝ) /
                    ((Fol N).card : ℝ)) * shannonEntropy μ P := by ring
      -- Take `limsup` as `N → ∞` using `IsFolnerSeq Fol`
      have hbdry_tend : Tendsto (fun N : ℕ =>
          (((Bg ×ˢ Bg).sum fun p =>
              ((Fol N).filter fun g => (p.1 * p.2⁻¹) * g ∉ Fol N).card : ℕ) : ℝ) /
            ((Fol N).card : ℝ) * shannonEntropy μ P) atTop (nhds 0) := by
        have hsum_tend : Tendsto (fun N : ℕ =>
            ∑ p ∈ Bg ×ˢ Bg,
              ((((Fol N).filter fun g => (p.1 * p.2⁻¹) * g ∉ Fol N).card : ℝ) /
                ((Fol N).card : ℝ))) atTop (nhds 0) := by
          have : (0 : ℝ) = ∑ _p ∈ Bg ×ˢ Bg, (0 : ℝ) := by simp
          rw [this]
          exact tendsto_finset_sum_normed fun p _ => hFol.2 (p.1 * p.2⁻¹)
        have hrew : (fun N : ℕ =>
            (((Bg ×ˢ Bg).sum fun p =>
                ((Fol N).filter fun g => (p.1 * p.2⁻¹) * g ∉ Fol N).card : ℕ) : ℝ) /
              ((Fol N).card : ℝ) * shannonEntropy μ P) =
            fun N => (∑ p ∈ Bg ×ˢ Bg,
              ((((Fol N).filter fun g => (p.1 * p.2⁻¹) * g ∉ Fol N).card : ℝ) /
                ((Fol N).card : ℝ))) * shannonEntropy μ P := by
          ext N; rw [Nat.cast_sum, Finset.sum_div]
        rw [hrew]
        simpa using hsum_tend.mul_const (shannonEntropy μ P)
      have hRHS_tend : Tendsto (fun N : ℕ =>
          shannonEntropy μ (partitionJoin α Bg P) / (Bg.card : ℝ) +
          (((Bg ×ˢ Bg).sum fun p =>
              ((Fol N).filter fun g => (p.1 * p.2⁻¹) * g ∉ Fol N).card : ℕ) : ℝ) /
            ((Fol N).card : ℝ) * shannonEntropy μ P) atTop
          (nhds (shannonEntropy μ (partitionJoin α Bg P) / (Bg.card : ℝ))) := by
        simpa using tendsto_const_nhds.add hbdry_tend
      have hLHS_nn : ∀ N, 0 ≤ (if (Fol N).card = 0 then (0 : ℝ)
          else shannonEntropy μ (partitionJoin α (Fol N) P) / ((Fol N).card : ℝ)) := by
        intro N
        split_ifs
        · exact le_rfl
        · refine div_nonneg (shannonEntropy_nonneg fun f => ?_) (Nat.cast_nonneg _)
          have heq : (partitionJoin α (Fol N) P) ⁻¹' {f} =
              ⋂ s : Fol N, (fun x => P (α.act s.1 x)) ⁻¹' {f s} := by
            ext x; simp [partitionJoin, funext_iff]
          rw [heq]; exact MeasurableSet.iInter fun s => (α.act s.1).measurable (hP_sets _)
      have hle_ev : ∀ N,
          (if (Fol N).card = 0 then (0 : ℝ)
           else shannonEntropy μ (partitionJoin α (Fol N) P) / ((Fol N).card : ℝ)) ≤
          shannonEntropy μ (partitionJoin α Bg P) / (Bg.card : ℝ) +
          (((Bg ×ˢ Bg).sum fun p =>
              ((Fol N).filter fun g => (p.1 * p.2⁻¹) * g ∉ Fol N).card : ℕ) : ℝ) /
            ((Fol N).card : ℝ) * shannonEntropy μ P := by
        intro N
        have hne : (Fol N).card ≠ 0 := (hFol.1 N).ne'
        rw [ite_eq_right (fun h => (hne h).elim)]
        exact hN_bound N
      have hlim := limsup_le_limsup (Eventually.of_forall hle_ev)
        (isCoboundedUnder_le_of_le atTop hLHS_nn)
        hRHS_tend.isBoundedUnder_le
      rw [hRHS_tend.limsup_eq, hHBg_eq, hBg_card] at hlim
      exact hlim
    -- Step 2: Let `K → ∞` using `lemma9_lex_entropy_eq`
    have hK_tend : Tendsto (fun K : ℕ =>
        shannonEntropy μ (partitionJoin α₁ ((lexFolnerBox d K).image Multiplicative.ofAdd) P) /
          ((lexFolnerBox d K).card : ℝ)) atTop (nhds 0) := by
      have h1 := lemma9_lex_entropy_eq α₁ hP_sets
      have h2 := dynEntropyZr_eq_condEntropy_revLexPast α₁ hP_sets
      rw [← h2, hdyn0] at h1
      exact h1
    have hle0 : dynEntropyAlong α Fol P ≤ 0 :=
      ge_of_tendsto hK_tend (by filter_upwards [Filter.eventually_ge_atTop 1] with K hK; exact hle_K K hK)
    have hge0 : 0 ≤ dynEntropyAlong α Fol P := by
      unfold dynEntropyAlong
      refine le_limsup_of_le ?_ (fun b hb => by
        obtain ⟨N, hN⟩ := hb.exists
        have hne : (Fol N).card ≠ 0 := (hFol.1 N).ne'
        rw [ite_eq_right (fun h => (hne h).elim)] at hN
        have hnn : 0 ≤ shannonEntropy μ (partitionJoin α (Fol N) P) / ((Fol N).card : ℝ) := by
          refine div_nonneg (shannonEntropy_nonneg fun f => ?_) (Nat.cast_nonneg _)
          have heq : (partitionJoin α (Fol N) P) ⁻¹' {f} =
              ⋂ s : Fol N, (fun x => P (α.act s.1 x)) ⁻¹' {f s} := by
            ext x; simp [partitionJoin, funext_iff]
          rw [heq]; exact MeasurableSet.iInter fun s => (α.act s.1).measurable (hP_sets _)
        exact le_trans hnn hN)
      refine ⟨shannonEntropy μ P, eventually_map.mpr (Eventually.of_forall fun N => ?_)⟩
      have hne : (Fol N).card ≠ 0 := (hFol.1 N).ne'
      rw [ite_eq_right (fun h => (hne h).elim)]
      have hFN_pos : (0 : ℝ) < ((Fol N).card : ℝ) := by exact_mod_cast hFol.1 N
      dsimp only
      rw [div_le_iff₀ hFN_pos]
      have hbi : Fol N = (Fol N).biUnion fun g => ({g} : Finset G) := by ext g; simp
      conv_lhs => rw [hbi]
      have h1 := shannonEntropy_partitionJoin_biUnion_le α (Fol N) (fun g => ({g} : Finset G)) hP_sets
      have h2 : ∀ g ∈ Fol N, shannonEntropy μ (partitionJoin α {g} P) = shannonEntropy μ P :=
        fun g _ => shannonEntropy_partitionJoin_singleton α g hP_sets
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm] at h1
      exact h1
    exact le_antisymm hle0 hge0
  exact le_iSup_of_le n (le_iSup_of_le P (le_iSup_of_le hP (le_iSup_of_le hP_all_folner le_rfl)))

end BoxTilingPinsker

/-! ### 4. Dyadic quantization and `F`-invariant covariant half-space filtrations -/

section DyadicQuantization

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- Quantize a `1`-bounded measurable function `fl : X → ℂ` into a finite measurable partition
`P : X → Fin (2 * M + 1) × Fin (2 * M + 1)` together with a `P`-measurable simple approximation
`q : X → ℂ` satisfying `‖fl x - q x‖ ≤ 2 / M` everywhere. -/
lemma exists_dyadic_partition_approx {fl : X → ℂ} (hfl_meas : Measurable fl)
    (hfl_bdd : ∀ x, ‖fl x‖ ≤ 1) (j : ℕ) :
    ∃ (N : ℕ) (P : X → Fin N), Measurable P ∧
      ∃ q : X → ℂ, StronglyMeasurable[MeasurableSpace.comap P ⊤] q ∧
        (∀ x, ‖fl x - q x‖ ≤ (1 / 2 : ℝ) ^ j) := by
  let M : ℕ := 2 ^ (j + 2)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let cellOf : ℝ → Fin (2 * M + 1) := fun t =>
    let n : ℕ := Nat.floor ((t + 1) * (M : ℝ))
    if h : n < 2 * M + 1 then ⟨n, h⟩ else ⟨2 * M, by omega⟩
  have hcell_meas : Measurable cellOf := by
    have hfl' : Measurable (fun t : ℝ => Nat.floor ((t + 1) * (M : ℝ))) :=
      Nat.measurable_floor.comp ((measurable_id.add measurable_const).mul measurable_const)
    have hcomp : cellOf =
        (fun n : ℕ => if h : n < 2 * M + 1 then (⟨n, h⟩ : Fin (2 * M + 1)) else ⟨2 * M, by omega⟩) ∘
          (fun t : ℝ => Nat.floor ((t + 1) * (M : ℝ))) := rfl
    rw [hcomp]
    exact Measurable.comp (measurable_of_countable _) hfl'
  have hcell_approx : ∀ t : ℝ, |t| ≤ 1 → |t - (((cellOf t).1 : ℝ) / (M : ℝ) - 1)| ≤ 1 / (M : ℝ) := by
    intro t ht
    rw [abs_le] at ht
    have hnn : 0 ≤ (t + 1) * (M : ℝ) := mul_nonneg (by linarith) hM_pos.le
    have hle2M : (t + 1) * (M : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by
      push_cast; linarith [mul_le_mul_of_nonneg_right (by linarith : t + 1 ≤ 2) hM_pos.le]
    have hfl_le : Nat.floor ((t + 1) * (M : ℝ)) ≤ 2 * M := Nat.floor_le_of_le hle2M
    have hval : ((cellOf t).1 : ℝ) = (Nat.floor ((t + 1) * (M : ℝ)) : ℝ) := by
      simp [cellOf, hfl_le]
    rw [hval]
    have h1 : (Nat.floor ((t + 1) * (M : ℝ)) : ℝ) ≤ (t + 1) * (M : ℝ) := Nat.floor_le hnn
    have h2 : (t + 1) * (M : ℝ) < (Nat.floor ((t + 1) * (M : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor
    · have : ((Nat.floor ((t + 1) * (M : ℝ)) : ℝ) - (t + 1) * (M : ℝ)) / (M : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hM_pos.le
      have hrew : t - ((Nat.floor ((t + 1) * (M : ℝ)) : ℝ) / (M : ℝ) - 1) =
          ((t + 1) * (M : ℝ) - (Nat.floor ((t + 1) * (M : ℝ)) : ℝ)) / (M : ℝ) := by
        field_simp [hM_pos.ne']; ring
      rw [hrew]
      have : 0 ≤ ((t + 1) * (M : ℝ) - (Nat.floor ((t + 1) * (M : ℝ)) : ℝ)) / (M : ℝ) :=
        div_nonneg (by linarith) hM_pos.le
      linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
    · have hrew : t - ((Nat.floor ((t + 1) * (M : ℝ)) : ℝ) / (M : ℝ) - 1) =
          ((t + 1) * (M : ℝ) - (Nat.floor ((t + 1) * (M : ℝ)) : ℝ)) / (M : ℝ) := by
        field_simp [hM_pos.ne']; ring
      rw [hrew]
      exact (div_le_div_iff_of_pos_right hM_pos).mpr (by linarith)
  let eqv : Fin (2 * M + 1) × Fin (2 * M + 1) ≃ Fin ((2 * M + 1) * (2 * M + 1)) :=
    finProdFinEquiv
  let P : X → Fin ((2 * M + 1) * (2 * M + 1)) := fun x =>
    eqv (cellOf (fl x).re, cellOf (fl x).im)
  have hP_meas : Measurable P :=
    (measurable_of_countable eqv).comp
      ((hcell_meas.comp (Complex.continuous_re.measurable.comp hfl_meas)).prodMk
        (hcell_meas.comp (Complex.continuous_im.measurable.comp hfl_meas)))
  let valOf : Fin ((2 * M + 1) * (2 * M + 1)) → ℂ := fun idx =>
    let p := eqv.symm idx
    (((p.1.1 : ℝ) / (M : ℝ) - 1 : ℝ) : ℂ) + Complex.I * (((p.2.1 : ℝ) / (M : ℝ) - 1 : ℝ) : ℂ)
  let q : X → ℂ := valOf ∘ P
  have hq_sm : StronglyMeasurable[MeasurableSpace.comap P ⊤] q := by
    refine Measurable.stronglyMeasurable ?_
    intro s _
    exact ⟨valOf ⁻¹' s, trivial, rfl⟩
  refine ⟨(2 * M + 1) * (2 * M + 1), P, hP_meas, q, hq_sm, fun x => ?_⟩
  have hre_bdd : |(fl x).re| ≤ 1 := le_trans (Complex.abs_re_le_norm (fl x)) (hfl_bdd x)
  have him_bdd : |(fl x).im| ≤ 1 := le_trans (Complex.abs_im_le_norm (fl x)) (hfl_bdd x)
  have hqx : q x = (((cellOf (fl x).re).1 : ℝ) / (M : ℝ) - 1 : ℂ) +
      Complex.I * (((cellOf (fl x).im).1 : ℝ) / (M : ℝ) - 1 : ℂ) := by
    simp [q, valOf, P]
  have hdecomp : fl x - q x =
      (((fl x).re - (((cellOf (fl x).re).1 : ℝ) / (M : ℝ) - 1) : ℝ) : ℂ) +
      Complex.I * (((fl x).im - (((cellOf (fl x).im).1 : ℝ) / (M : ℝ) - 1) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hqx]
  calc
    ‖fl x - q x‖
      ≤ ‖(((fl x).re - (((cellOf (fl x).re).1 : ℝ) / (M : ℝ) - 1) : ℝ) : ℂ)‖ +
          ‖Complex.I * (((fl x).im - (((cellOf (fl x).im).1 : ℝ) / (M : ℝ) - 1) : ℝ) : ℂ)‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ = |(fl x).re - (((cellOf (fl x).re).1 : ℝ) / (M : ℝ) - 1)| +
          |(fl x).im - (((cellOf (fl x).im).1 : ℝ) / (M : ℝ) - 1)| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 / (M : ℝ) + 1 / (M : ℝ) :=
        add_le_add (hcell_approx _ hre_bdd) (hcell_approx _ him_bdd)
    _ ≤ (1 / 2 : ℝ) ^ j := by
        have hM_eq : (M : ℝ) = 4 * (2 : ℝ) ^ j := by
          dsimp only [M]; push_cast; rw [pow_add]; ring
        rw [hM_eq, one_div_pow]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        field_simp [h2pos.ne']
        norm_num

/-- Construct the `G`-covariant `φ`-filtration `ℱ_m = halfSpaceSigma α φ P' m` from a finite
measurable partition `P'`. -/
def halfSpaceFiltration {G : Type*} [CommGroup G]
    (α : AbelianMPS G X μ) (φ : GroupHomZ G)
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P' : X → ι} (hP' : Measurable P') : CovariantFiltration α φ where
  F := halfSpaceSigma α φ P'
  F_le := fun m => by
    unfold halfSpaceSigma
    exact iSup₂_le fun g _ => (hP'.comp (α.act g).measurable).comap_le
  mono := fun m₁ m₂ hm => by
    unfold halfSpaceSigma
    exact iSup₂_le fun g hg => le_iSup₂_of_le g (le_trans hg hm) le_rfl
  covariant := fun g m => by
    unfold halfSpaceSigma
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    apply le_antisymm
    · refine iSup₂_le fun h hh => ?_
      have hact : (fun x => P' (α.act h x)) ∘ α.act g = fun x => P' (α.act (h * g) x) := by
        ext x; simp [Function.comp_apply, α.act_mul]
      rw [hact]
      have hle : φ (h * g) ≤ m + φ g := by rw [φ.map_mul]; omega
      exact le_iSup₂_of_le (h * g) hle le_rfl
    · refine iSup₂_le fun h hh => ?_
      have hact : (fun x => P' (α.act h x)) = (fun x => P' (α.act (h * g⁻¹) x)) ∘ α.act g := by
        ext x; simp [Function.comp_apply, ← α.act_mul]
      rw [hact]
      have hle : φ (h * g⁻¹) ≤ m := by rw [φ.map_mul, φ.map_inv]; omega
      exact le_iSup₂_of_le (h * g⁻¹) hle le_rfl

/-- Core Pinsker approximation lemma: given a split `G ≃* F × Multiplicative (Fin (d + 1) → ℤ)`,
an `l`-transverse homomorphism `φ(a, v) = φ₁(v)` with surjective `φ₁`, and a `1`-bounded
measurable `fl` with `μ[fl | pinskerFactor α] =ᵐ 0`, there exist `G`-covariant `φ`-filtrations
`ℱ_j` and `1`-bounded `ℱ_j.join`-measurable functions `h_j` with `μ[h_j | ℱ_j.tail] =ᵐ 0` and
`∑_j ∫ ‖fl - h_j‖ < ∞`. -/
lemma exists_pinsker_filtration_approx
    {G F : Type*} [CommGroup G] [CommGroup F] [Fintype F] {d : ℕ}
    (eG : G ≃* F × Multiplicative (Fin (d + 1) → ℤ))
    (α : AbelianMPS G X μ)
    (φ₁ : GroupHomZ (Multiplicative (Fin (d + 1) → ℤ))) (hφ₁_surj : Function.Surjective φ₁)
    {fl : X → ℂ} (hfl_meas : Measurable fl) (hfl_bdd : ∀ x, ‖fl x‖ ≤ 1)
    (hfl_pinsker : μ[fl | pinskerFactor α] =ᵐ[μ] 0) :
    let φ : GroupHomZ G :=
      { toFun := fun g => φ₁ (eG g).2
        map_mul' := fun g h => by simp [φ₁.map_mul] }
    ∃ (ℱs : ℕ → CovariantFiltration α φ) (h : ℕ → X → ℂ),
      (∀ j, StronglyMeasurable[(ℱs j).join] (h j)) ∧
      (∀ j, Measurable (h j)) ∧
      (∀ j x, ‖h j x‖ ≤ 1) ∧
      (∀ j, μ[h j | (ℱs j).tail] =ᵐ[μ] 0) ∧
      Summable (fun j : ℕ => ∫ x, ‖fl x - h j x‖ ∂μ) := by
  classical
  intro φ
  let α₁ : AbelianMPS (Multiplicative (Fin (d + 1) → ℤ)) X μ :=
    { act := fun v => α.act (eG.symm (1, v))
      act_one := fun x => by
        change α.act (eG.symm 1) x = x
        rw [map_one, α.act_one]
      act_mul := fun u v x => by
        have hmul : eG.symm (1, u * v) = eG.symm (1, u) * eG.symm (1, v) := by
          rw [← map_mul, Prod.mk_mul_mk, one_mul]
        rw [hmul, α.act_mul]
      mp := fun v => α.mp (eG.symm (1, v)) }
  have hpinsker_le : pinskerFactorZr α₁ ≤ pinskerFactor α :=
    pinskerFactorZr_le_pinskerFactor eG α
  have hfl_mem2 : MemLp fl 2 μ :=
    MemLp.of_bound hfl_meas.aestronglyMeasurable 1 (ae_of_all _ hfl_bdd)
  -- For each `j`, build `ℱ_j` and `h_j`
  have hbuild : ∀ j : ℕ, ∃ (ℱ : CovariantFiltration α φ) (hj : X → ℂ),
      StronglyMeasurable[ℱ.join] hj ∧ Measurable hj ∧ (∀ x, ‖hj x‖ ≤ 1) ∧
      μ[hj | ℱ.tail] =ᵐ[μ] 0 ∧ ∫ x, ‖fl x - hj x‖ ∂μ ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    obtain ⟨N, P, hP_meas, q, hq_sm, hq_close⟩ := exists_dyadic_partition_approx hfl_meas hfl_bdd j
    let Ffin : Finset G := Finset.univ.image fun a : F => eG.symm (a, 1)
    let P' : X → (Ffin → Fin N) := partitionJoin α Ffin P
    have hP'_meas : Measurable P' :=
      Measurable.of_eval fun s => hP_meas.comp (α.act s.1).measurable
    let ℱ : CovariantFiltration α φ := halfSpaceFiltration α φ hP'_meas
    have hjoin_le : ℱ.join ≤ mX := iSup_le ℱ.F_le
    have htail_le_join : ℱ.tail ≤ ℱ.join := (iInf_le ℱ.F 0).trans (le_iSup ℱ.F 0)
    -- Show `P` is `ℱ.join`-measurable (since `1 ∈ Ffin` and `φ 1 = 0 ≤ 0`)
    have hP_le_join : MeasurableSpace.comap P ⊤ ≤ ℱ.join := by
      have h1F : (1 : G) ∈ Ffin := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
      have hP_le_P' : MeasurableSpace.comap P ⊤ ≤ MeasurableSpace.comap P' ⊤ := by
        have hcomp : P = (fun f : Ffin → Fin N => f ⟨1, h1F⟩) ∘ P' := by
          ext x; simp [P', partitionJoin, α.act_one]
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono le_top
      have hP'_le_F0 : MeasurableSpace.comap P' ⊤ ≤ ℱ.F 0 := by
        have htop : (inferInstance : MeasurableSpace (Ffin → Fin N)) = ⊤ :=
          measurableSpace_eq_top_of_fintype
        rw [← htop]
        have hact1 : P' = fun x => P' (α.act 1 x) := by ext x; simp [α.act_one]
        rw [hact1]
        exact le_iSup₂_of_le (1 : G) (by simp [φ, φ₁.map_one]) le_rfl
      exact hP_le_P'.trans (hP'_le_F0.trans (le_iSup ℱ.F 0))
    -- Show `ℱ.tail = halfSpaceTail α₁ φ₁ P'` (using `F`-invariance of `P'`)
    have htail_eq : ℱ.tail = halfSpaceTail α₁ φ₁ P' := by
      have htop : (inferInstance : MeasurableSpace (Ffin → Fin N)) = ⊤ :=
        measurableSpace_eq_top_of_fintype
      have hFinv : ∀ (a : F) (v : Multiplicative (Fin (d + 1) → ℤ)),
          MeasurableSpace.comap (fun x => P' (α.act (eG.symm (a, v)) x)) ⊤ =
          MeasurableSpace.comap (fun x => P' (α₁.act v x)) ⊤ := by
        intro a v
        let eqvF : Ffin ≃ Ffin :=
          { toFun := fun ⟨g, hg⟩ =>
              ⟨g * eG.symm (a, 1), by
                rcases Finset.mem_image.mp hg with ⟨b, _, rfl⟩
                refine Finset.mem_image.mpr ⟨b * a, Finset.mem_univ _, ?_⟩
                rw [← map_mul]; simp⟩
            invFun := fun ⟨g, hg⟩ =>
              ⟨g * eG.symm (a⁻¹, 1), by
                rcases Finset.mem_image.mp hg with ⟨b, _, rfl⟩
                refine Finset.mem_image.mpr ⟨b * a⁻¹, Finset.mem_univ _, ?_⟩
                rw [← map_mul]; simp⟩
            left_inv := fun ⟨g, hg⟩ => by
              ext; simp [mul_assoc, ← map_mul]
            right_inv := fun ⟨g, hg⟩ => by
              ext; simp [mul_assoc, ← map_mul] }
        have hcomp1 : (fun x => P' (α.act (eG.symm (a, v)) x)) =
            (fun (f : Ffin → Fin N) (s : Ffin) => f (eqvF s)) ∘ (fun x => P' (α₁.act v x)) := by
          ext x ⟨s, hs⟩
          simp only [Function.comp_apply, P', partitionJoin, eqvF, Equiv.coe_fn_mk, α₁,
            ← α.act_mul]
          congr 2
          rw [mul_assoc, ← map_mul]; simp
        have hcomp2 : (fun x => P' (α₁.act v x)) =
            (fun (f : Ffin → Fin N) (s : Ffin) => f (eqvF.symm s)) ∘
              (fun x => P' (α.act (eG.symm (a, v)) x)) := by
          ext x ⟨s, hs⟩
          simp only [Function.comp_apply, P', partitionJoin, eqvF, Equiv.coe_fn_symm_mk, α₁,
            ← α.act_mul]
          congr 2
          rw [mul_assoc, ← map_mul, Prod.mk_mul_mk, inv_mul_cancel, one_mul]
        apply le_antisymm
        · rw [hcomp1, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono le_top
        · rw [hcomp2, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono le_top
      change ⨅ m : ℤ, halfSpaceSigma α φ P' m = ⨅ m : ℤ, halfSpaceSigma α₁ φ₁ P' m
      refine iInf_congr fun m => ?_
      simp only [halfSpaceSigma, htop]
      apply le_antisymm
      · refine iSup₂_le fun g hg => ?_
        have hge : g = eG.symm ((eG g).1, (eG g).2) := by simp
        rw [hge, hFinv (eG g).1 (eG g).2]
        exact le_iSup₂_of_le (eG g).2 hg le_rfl
      · refine iSup₂_le fun v hv => ?_
        exact le_iSup₂_of_le (eG.symm (1, v)) (by simpa [φ] using hv) le_rfl
    have htail_le_pinsker : ℱ.tail ≤ pinskerFactor α := by
      rw [htail_eq]
      exact (lemma9_halfspace_tail_in_pinsker α₁ φ₁ hφ₁_surj hP'_meas).trans hpinsker_le
    -- Define `hj := clampCondExp ℱ.join μ 1 fl`
    let hj : X → ℂ := clampCondExp ℱ.join μ 1 fl
    have hhj_sm : StronglyMeasurable[ℱ.join] hj := clampCondExp_stronglyMeasurable ℱ.join μ 1 fl
    have hhj_meas : Measurable hj := (hhj_sm.mono hjoin_le).measurable
    have hhj_bdd : ∀ x, ‖hj x‖ ≤ 1 := fun x => clampCondExp_norm_le ℱ.join μ zero_le_one fl x
    have hhj_ae : hj =ᵐ[μ] μ[fl | ℱ.join] :=
      clampCondExp_ae_eq ℱ.join hfl_bdd
    have hhj_tail : μ[hj | ℱ.tail] =ᵐ[μ] 0 := by
      have hpinsker_le_mX : pinskerFactor α ≤ mX := by
        unfold pinskerFactor
        split_ifs
        · exact le_rfl
        · refine iSup_le fun n => iSup_le fun Q => iSup_le fun hQ => iSup_le fun _ => ?_
          rw [← measurableSpace_eq_top_of_fintype (ι := Fin n)]
          exact hQ.comap_le
      calc
        μ[hj | ℱ.tail] =ᵐ[μ] μ[μ[fl | ℱ.join] | ℱ.tail] := condExp_congr_ae hhj_ae
        _ =ᵐ[μ] μ[fl | ℱ.tail] := condExp_condExp_of_le htail_le_join hjoin_le
        _ =ᵐ[μ] μ[μ[fl | pinskerFactor α] | ℱ.tail] :=
            (condExp_condExp_of_le htail_le_pinsker hpinsker_le_mX).symm
        _ =ᵐ[μ] μ[(0 : X → ℂ) | ℱ.tail] := condExp_congr_ae hfl_pinsker
        _ =ᵐ[μ] 0 := by simp
    -- Bound `∫ ‖fl - hj‖ ≤ ‖fl - hj‖_{L^2} ≤ ‖fl - q‖_{L^2} ≤ (1/2)^j` via orthogonal projection!
    have herr_le : ∫ x, ‖fl x - hj x‖ ∂μ ≤ (1 / 2 : ℝ) ^ j := by
      let fl2 : Lp ℂ 2 μ := hfl_mem2.toLp fl
      have hq_bdd : ∀ x, ‖q x‖ ≤ 1 + (1 / 2 : ℝ) ^ j := fun x => by
        calc
          ‖q x‖ = ‖fl x - (fl x - q x)‖ := by ring_nf
          _ ≤ ‖fl x‖ + ‖fl x - q x‖ := norm_sub_le _ _
          _ ≤ 1 + (1 / 2 : ℝ) ^ j := add_le_add (hfl_bdd x) (hq_close x)
      have hq_mem2 : MemLp q 2 μ :=
        MemLp.of_bound ((hq_sm.mono (hP_le_join.trans hjoin_le)).aestronglyMeasurable)
          (1 + (1 / 2 : ℝ) ^ j) (ae_of_all _ hq_bdd)
      let q2 : Lp ℂ 2 μ := hq_mem2.toLp q
      let P_fl2 : Lp ℂ 2 μ := (condExpL2 ℂ ℂ hjoin_le fl2 : Lp ℂ 2 μ)
      have hq2_in : q2 ∈ lpMeas ℂ ℂ ℱ.join 2 μ := by
        rw [mem_lpMeas_iff_aestronglyMeasurable]
        exact ⟨q, hq_sm.mono hP_le_join, hq_mem2.coeFn_toLp⟩
      have hdiff_in : P_fl2 - q2 ∈ lpMeas ℂ ℂ ℱ.join 2 μ :=
        Submodule.sub_mem _ (condExpL2 ℂ ℂ hjoin_le fl2).2 hq2_in
      have horth : ⟪fl2 - P_fl2, P_fl2 - q2⟫_ℂ = 0 := by
        have h1 := inner_condExpL2_eq_inner_fun (𝕜 := ℂ) hjoin_le fl2 (P_fl2 - q2)
          (mem_lpMeas_iff_aestronglyMeasurable.mp hdiff_in)
        rw [inner_sub_left, ← h1, sub_self]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (fl2 - P_fl2) (P_fl2 - q2) horth
      have hsimp : (fl2 - P_fl2) + (P_fl2 - q2) = fl2 - q2 := by abel
      rw [hsimp] at hpyth
      have hL2_le : ‖fl2 - P_fl2‖ ≤ ‖fl2 - q2‖ := by
        have hsq : ‖fl2 - P_fl2‖ ^ 2 ≤ ‖fl2 - q2‖ ^ 2 := by linarith [sq_nonneg ‖P_fl2 - q2‖]
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      have hq_norm_le : ‖fl2 - q2‖ ≤ (1 / 2 : ℝ) ^ j := by
        have hae : ((fl2 - q2 : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => fl x - q x := by
          filter_upwards [Lp.coeFn_sub fl2 q2, hfl_mem2.coeFn_toLp, hq_mem2.coeFn_toLp] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        have hsq : ‖fl2 - q2‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := by
          have hinner := L2.inner_def (𝕜 := ℂ) (fl2 - q2) (fl2 - q2)
          have hre := congrArg (RCLike.re (K := ℂ)) hinner
          rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
          rw [hre, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
          have hpt : (fun x => RCLike.re ⟪(fl2 - q2 : Lp ℂ 2 μ) x, (fl2 - q2 : Lp ℂ 2 μ) x⟫_ℂ) =ᵐ[μ]
              fun x => ‖fl x - q x‖ ^ 2 := by
            filter_upwards [hae] with x hx
            rw [hx, inner_self_eq_norm_sq (𝕜 := ℂ)]
          rw [integral_congr_ae hpt]
          calc
            ∫ x, ‖fl x - q x‖ ^ 2 ∂μ
              ≤ ∫ _x, ((1 / 2 : ℝ) ^ j) ^ 2 ∂μ := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
                  (integrable_const _) (ae_of_all _ fun x => ?_)
                exact pow_le_pow_left₀ (norm_nonneg _) (hq_close x) 2
            _ = ((1 / 2 : ℝ) ^ j) ^ 2 := by simp
        exact le_of_sq_le_sq hsq (by positivity)
      have hL1_le : ∫ x, ‖fl x - hj x‖ ∂μ ≤ ‖fl2 - P_fl2‖ := by
        have h1 : ∫ x, ‖fl x - hj x‖ ∂μ = ∫ x, ‖(fl2 - P_fl2 : Lp ℂ 2 μ) x‖ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hfl_mem2.coeFn_toLp, hhj_ae,
            (hfl_mem2.condExpL2_ae_eq_condExp hjoin_le (𝕜 := ℂ)).symm, Lp.coeFn_sub fl2 P_fl2] with x h1 h2 h3 h4
          rw [h4, Pi.sub_apply, h1, h2, h3]
        rw [h1]
        have hmem := Lp.memLp (fl2 - P_fl2)
        have h12 : eLpNorm (fl2 - P_fl2 : Lp ℂ 2 μ) 1 μ ≤ eLpNorm (fl2 - P_fl2 : Lp ℂ 2 μ) 2 μ :=
          eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have h1eq : ENNReal.ofReal (∫ x, ‖(fl2 - P_fl2 : Lp ℂ 2 μ) x‖ ∂μ) =
            eLpNorm (fl2 - P_fl2 : Lp ℂ 2 μ) 1 μ := by
          rw [eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable,
            ofReal_integral_norm_eq_lintegral_eNorm
              (memLp_one_iff_integrable.mp (hmem.mono_exponent one_le_two))]
        rw [Lp.norm_def, ← ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), h1eq]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h12
      exact le_trans hL1_le (le_trans hL2_le hq_norm_le)
    exact ⟨ℱ, hj, hhj_sm, hhj_meas, hhj_bdd, hhj_tail, herr_le⟩
  choose ℱs h hh_sm hh_meas hh_bdd hh_tail herr using hbuild
  exact ⟨ℱs, h, hh_sm, hh_meas, hh_bdd, hh_tail,
    Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) herr
      (summable_geometric_of_lt_one (by positivity) (by norm_num))⟩

end DyadicQuantization

/-! ### 5. Proof of Corollary 3 (untwisted and one-ratio unitary-cocycle twisted) -/

/-- **Corollary 3 (`cor:pinsker`) — Untwisted self-contained `ℤ^r`-Pinsker reduction**. -/
theorem corollary3_pinsker_untwisted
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
        atTop (nhds 0)) := by
  -- Rescale `f` to `1`-bounded `f'`
  choose C₀ hC₀ using hf_bdd
  let c : Fin (k + 1) → ℝ := fun m => max (C₀ m) 1
  have hc_pos : ∀ m, 0 < c m := fun m => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let f' : Fin (k + 1) → X → ℂ := fun m x => ((c m)⁻¹ : ℂ) * f m x
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => measurable_const.mul (hf_meas m)
  have hf'_bdd : ∀ m x, ‖f' m x‖ ≤ 1 := fun m x => by
    simp only [f', norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hc_pos m).le]
    rw [inv_mul_le_iff₀ (hc_pos m), mul_one]
    exact le_trans (hC₀ m x) (le_max_left _ _)
  have hf'l_pinsker : μ[f' l | pinskerFactor α] =ᵐ[μ] 0 := by
    filter_upwards [condExp_smul ((c l)⁻¹ : ℂ) (f l) (pinskerFactor α), hfl_pinsker] with x h1 h2
    have hsmul : f' l = ((c l)⁻¹ : ℂ) • f l := rfl
    rw [hsmul]
    change (μ[((c l)⁻¹ : ℂ) • f l | pinskerFactor α]) x = 0
    rw [h1, Pi.smul_apply]
    change ((c l)⁻¹ : ℂ) * (μ[f l | pinskerFactor α]) x = 0
    rw [h2]; simp
  have hf_eq_scale : ∀ x n,
      prodSeq (fun m => α.act (T m)) f x n =
        (∏ m : Fin (k + 1), (c m : ℂ)) * prodSeq (fun m => α.act (T m)) f' x n := by
    intro x n
    rw [← prodSeq_const_mul]
    congr 1; funext m y
    have hne : (c m : ℂ) ≠ 0 := by exact_mod_cast (hc_pos m).ne'
    simp [f', mul_inv_cancel_left₀ hne]
  suffices h' :
      (∀ᵐ x ∂μ, VanishesGowersAndNil (prodSeq (fun m => α.act (T m)) f' x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (prodSeq (fun m => α.act (T m)) f' x) N)
          atTop (nhds 0)) by
    refine ⟨?_, fun w hw => ?_⟩
    · filter_upwards [h'.1] with x hx
      rw [show prodSeq (fun m => α.act (T m)) f x =
        fun n => (∏ m : Fin (k + 1), (c m : ℂ)) * prodSeq (fun m => α.act (T m)) f' x n from
          funext (hf_eq_scale x)]
      exact hx.const_mul _
    · filter_upwards [h'.2 w hw] with x hx
      rw [show prodSeq (fun m => α.act (T m)) f x =
        fun n => (∏ m : Fin (k + 1), (c m : ℂ)) * prodSeq (fun m => α.act (T m)) f' x n from
          funext (hf_eq_scale x)]
      simp_rw [multAvg_const_mul]
      simpa using hx.const_mul (∏ m : Fin (k + 1), (c m : ℂ))
  -- Split `G ≃* F × Multiplicative (Fin (d + 1) → ℤ)`
  obtain ⟨F, hF_grp, hF_fin, r, ⟨eG⟩⟩ := fg_abelian_split_finite_prod_free G
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    have h1 := snd_ne_one_of_orderOf_eq_zero eG hTl_inf
    apply h1
    apply Multiplicative.toAdd.injective
    funext i; exact Fin.elim0 i
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  -- Build the `k + 1` nonzero free-part vectors and choose surjective `l`-transverse `φ`
  let vecs : Fin (k + 1) → Fin (d + 1) → ℤ := fun q =>
    Multiplicative.toAdd (eG (slotGroupElems T l q)).2
  have hvecs_ne : ∀ q : Fin (k + 1), vecs q ≠ 0 := by
    intro q h0
    have h1 : (eG (slotGroupElems T l q)).2 = 1 := by
      apply Multiplicative.toAdd.injective; simpa [vecs] using h0
    induction q using Fin.cases with
    | zero => exact snd_ne_one_of_orderOf_eq_zero eG hTl_inf (by simpa [slotGroupElems] using h1)
    | succ m =>
      exact snd_ne_one_of_orderOf_eq_zero eG (hdiff_inf (l.succAbove m) (Fin.succAbove_ne l m))
        (by simpa [slotGroupElems] using h1)
  obtain ⟨φ₁, hφ₁_surj, hφ₁_avoid⟩ := exists_surjective_hom_avoiding vecs hvecs_ne
  let φ : GroupHomZ G :=
    { toFun := fun g => φ₁ (eG g).2
      map_mul' := fun g h => by simp [φ₁.map_mul] }
  have hφ_trans : IsLTransverse T l φ := by
    refine ⟨?_, fun m hm => ?_⟩
    · have h0 := hφ₁_avoid 0
      simpa [φ, vecs, slotGroupElems, ofAdd_toAdd] using h0
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hm
      have hne := hφ₁_avoid q.succ
      simp only [vecs, slotGroupElems, Fin.cons_succ, ofAdd_toAdd] at hne
      intro heq
      apply hne
      have hsub : φ (T l * (T (l.succAbove q))⁻¹) = 0 := by
        rw [φ.map_mul, φ.map_inv, heq]; omega
      simpa [φ] using hsub
  -- Obtain approximating sequence `(ℱs, h)` and transfer via `l1_approx_transfer_gowers_and_nil`
  obtain ⟨ℱs, h, hh_sm, hh_meas, hh_bdd, hh_tail, hsum_err⟩ :=
    exists_pinsker_filtration_approx eG α φ₁ hφ₁_surj (hf'_meas l) (hf'_bdd l) hf'l_pinsker
  let g_seq : ℕ → X → ℤ → ℂ := fun j =>
    prodSeq (fun m => α.act (T m)) (Function.update f' l (h j))
  have htr := l1_approx_transfer_gowers_and_nil (α.mp (T l)) zero_le_one
    (fun x n => norm_prodSeq_le (fun m => α.act (T m)) hf'_bdd x n)
    (g_seq := g_seq)
    (e := fun j x => ‖f' l x - h j x‖)
    (fun _ _ => norm_nonneg _)
    (fun j => Integrable.of_bound ((hf'_meas l).sub (hh_meas j)).norm.aestronglyMeasurable 2
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        linarith [norm_sub_le (f' l x) (h j x), hf'_bdd l x, hh_bdd j x]))
    hsum_err
    (fun j x n hn => by
      have hupd : Function.update f' l (f' l) = f' := Function.update_eq_self l f'
      conv_lhs => rw [← hupd]
      exact norm_prodSeq_update_sub_le (fun m => α.act (T m)) f' l
        (fun m _ y => hf'_bdd m y) (f' l) (h j) x (by omega))
  have hj_ok : ∀ j : ℕ,
      (∀ᵐ x ∂μ, VanishesGowersAndNil (g_seq j x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (g_seq j x) N) atTop (nhds 0)) := fun j =>
    theorem2b_tail_reduction_untwisted α T l φ hφ_trans (ℱs j)
      (Function.update f' l (h j))
      (fun m => by by_cases hm : m = l; subst hm; simpa using hh_meas j; simpa [hm] using hf'_meas m)
      (fun m => ⟨1, fun x => by by_cases hm : m = l; subst hm; simpa using hh_bdd j x; simpa [hm] using hf'_bdd m x⟩)
      (by simpa using hh_sm j) (by simpa using hh_tail j) hHK
  exact ⟨htr.1 fun j => (hj_ok j).1, fun w hw => htr.2 w hw fun j => (hj_ok j).2 w hw⟩

/-- **Corollary 3 (`cor:pinsker`) — One-ratio unitary-cocycle twisted self-contained
`ℤ^r`-Pinsker reduction**. -/
theorem corollary3_pinsker_twisted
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
        atTop (nhds 0)) := by
  choose C₀ hC₀ using hf_bdd
  let c : Fin (k + 1) → ℝ := fun m => max (C₀ m) 1
  have hc_pos : ∀ m, 0 < c m := fun m => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let f' : Fin (k + 1) → X → ℂ := fun m x => ((c m)⁻¹ : ℂ) * f m x
  have hf'_meas : ∀ m, Measurable (f' m) := fun m => measurable_const.mul (hf_meas m)
  have hf'_bdd : ∀ m x, ‖f' m x‖ ≤ 1 := fun m x => by
    simp only [f', norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hc_pos m).le]
    rw [inv_mul_le_iff₀ (hc_pos m), mul_one]
    exact le_trans (hC₀ m x) (le_max_left _ _)
  have hf'l_pinsker : μ[f' l | pinskerFactor α] =ᵐ[μ] 0 := by
    filter_upwards [condExp_smul ((c l)⁻¹ : ℂ) (f l) (pinskerFactor α), hfl_pinsker] with x h1 h2
    have hsmul : f' l = ((c l)⁻¹ : ℂ) • f l := rfl
    rw [hsmul]
    change (μ[((c l)⁻¹ : ℂ) • f l | pinskerFactor α]) x = 0
    rw [h1, Pi.smul_apply]
    change ((c l)⁻¹ : ℂ) * (μ[f l | pinskerFactor α]) x = 0
    rw [h2]; simp
  have hf_eq_scale : ∀ x n,
      twistedProdSeq (fun m => α.act (T m)) i j A a b f x n =
        (∏ m : Fin (k + 1), (c m : ℂ)) *
          twistedProdSeq (fun m => α.act (T m)) i j A a b f' x n := by
    intro x n
    rw [← twistedProdSeq_const_mul]
    congr 1; funext m y
    have hne : (c m : ℂ) ≠ 0 := by exact_mod_cast (hc_pos m).ne'
    simp [f', mul_inv_cancel_left₀ hne]
  suffices h' :
      (∀ᵐ x ∂μ, VanishesGowersAndNil (twistedProdSeq (fun m => α.act (T m)) i j A a b f' x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto
          (fun N : ℕ => multAvg w (twistedProdSeq (fun m => α.act (T m)) i j A a b f' x) N)
          atTop (nhds 0)) by
    refine ⟨?_, fun w hw => ?_⟩
    · filter_upwards [h'.1] with x hx
      rw [show twistedProdSeq (fun m => α.act (T m)) i j A a b f x =
        fun n => (∏ m : Fin (k + 1), (c m : ℂ)) *
          twistedProdSeq (fun m => α.act (T m)) i j A a b f' x n from
          funext (hf_eq_scale x)]
      exact hx.const_mul _
    · filter_upwards [h'.2 w hw] with x hx
      rw [show twistedProdSeq (fun m => α.act (T m)) i j A a b f x =
        fun n => (∏ m : Fin (k + 1), (c m : ℂ)) *
          twistedProdSeq (fun m => α.act (T m)) i j A a b f' x n from
          funext (hf_eq_scale x)]
      simp_rw [multAvg_const_mul]
      simpa using hx.const_mul (∏ m : Fin (k + 1), (c m : ℂ))
  obtain ⟨F, hF_grp, hF_fin, r, ⟨eG⟩⟩ := fg_abelian_split_finite_prod_free G
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    have h1 := snd_ne_one_of_orderOf_eq_zero eG hTl_inf
    apply h1
    apply Multiplicative.toAdd.injective
    funext idx; exact Fin.elim0 idx
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  let vecs : Fin (k + 1) → Fin (d + 1) → ℤ := fun q =>
    Multiplicative.toAdd (eG (slotGroupElems T l q)).2
  have hvecs_ne : ∀ q : Fin (k + 1), vecs q ≠ 0 := by
    intro q h0
    have h1 : (eG (slotGroupElems T l q)).2 = 1 := by
      apply Multiplicative.toAdd.injective; simpa [vecs] using h0
    induction q using Fin.cases with
    | zero => exact snd_ne_one_of_orderOf_eq_zero eG hTl_inf (by simpa [slotGroupElems] using h1)
    | succ m =>
      exact snd_ne_one_of_orderOf_eq_zero eG (hdiff_inf (l.succAbove m) (Fin.succAbove_ne l m))
        (by simpa [slotGroupElems] using h1)
  obtain ⟨φ₁, hφ₁_surj, hφ₁_avoid⟩ := exists_surjective_hom_avoiding vecs hvecs_ne
  let φ : GroupHomZ G :=
    { toFun := fun g => φ₁ (eG g).2
      map_mul' := fun g h => by simp [φ₁.map_mul] }
  have hφ_trans : IsLTransverse T l φ := by
    refine ⟨?_, fun m hm => ?_⟩
    · have h0 := hφ₁_avoid 0
      simpa [φ, vecs, slotGroupElems, ofAdd_toAdd] using h0
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hm
      have hne := hφ₁_avoid q.succ
      simp only [vecs, slotGroupElems, Fin.cons_succ, ofAdd_toAdd] at hne
      intro heq
      apply hne
      have hsub : φ (T l * (T (l.succAbove q))⁻¹) = 0 := by
        rw [φ.map_mul, φ.map_inv, heq]; omega
      simpa [φ] using hsub
  obtain ⟨ℱs, h, hh_sm, hh_meas, hh_bdd, hh_tail, hsum_err⟩ :=
    exists_pinsker_filtration_approx eG α φ₁ hφ₁_surj (hf'_meas l) (hf'_bdd l) hf'l_pinsker
  let g_seq : ℕ → X → ℤ → ℂ := fun t =>
    twistedProdSeq (fun m => α.act (T m)) i j A a b (Function.update f' l (h t))
  have htr := l1_approx_transfer_gowers_and_nil (α.mp (T l)) zero_le_one
    (fun x n => norm_twistedProdSeq_le (fun m => α.act (T m)) i j A a b hf'_bdd x n)
    (g_seq := g_seq)
    (e := fun t x => ‖f' l x - h t x‖)
    (fun _ _ => norm_nonneg _)
    (fun t => Integrable.of_bound ((hf'_meas l).sub (hh_meas t)).norm.aestronglyMeasurable 2
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        linarith [norm_sub_le (f' l x) (h t x), hf'_bdd l x, hh_bdd t x]))
    hsum_err
    (fun t x n hn => by
      have hupd : Function.update f' l (f' l) = f' := Function.update_eq_self l f'
      conv_lhs => rw [← hupd]
      exact norm_twistedProdSeq_update_sub_le (fun m => α.act (T m)) i j A a b f' l
        (fun m _ y => hf'_bdd m y) (f' l) (h t) x (by omega))
  have ht_ok : ∀ t : ℕ,
      (∀ᵐ x ∂μ, VanishesGowersAndNil (g_seq t x)) ∧
      (∀ w : ℕ → ℂ, (∃ W : ℝ, ∀ n, ‖w n‖ ≤ W) →
        ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => multAvg w (g_seq t x) N) atTop (nhds 0)) := fun t =>
    theorem2b_tail_reduction_twisted α T l i j hij hil hjl φ hφ_trans (ℱs t) A hA a b
      (Function.update f' l (h t))
      (fun m => by by_cases hm : m = l; subst hm; simpa using hh_meas t; simpa [hm] using hf'_meas m)
      (fun m => ⟨1, fun x => by by_cases hm : m = l; subst hm; simpa using hh_bdd t x; simpa [hm] using hf'_bdd m x⟩)
      (by simpa using hh_sm t) (by simpa using hh_tail t) hHK
  exact ⟨htr.1 fun t => (ht_ok t).1, fun w hw => htr.2 w hw fun t => (ht_ok t).2 w hw⟩

end BoxGowers
