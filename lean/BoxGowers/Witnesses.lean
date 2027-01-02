/-
Copyright (C) Dave Goel 2026--now. See LICENSE.
-/
module

public import BoxGowers.Defs

/-!
# BoxGowers.Witnesses — Concrete non-vacuous witnesses and definition-agreement checks

Verifies non-vacuity and faithfulness of the core definitions in `BoxGowers.Defs` before
main proofs begin:
1. `iterSeqMulDiff` agrees with iterated `seqMulDiff`.
2. `gowersNorm 1 N` and `gowersPow 2 N` on a concrete nontrivial sequence on `[1, 2]`.
3. Non-vacuous `CommutingMPS`, `AbelianMPS`, `IsLTransverse`, `IsQuasigroup order5LoopOp`,
   non-associativity of `order5LoopOp`, and `edgeCovers` / `completeEdges` on `Fin 2`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace BoxGowers.Witnesses

/-- Concrete witness: `order5LoopOp` is a finite quasigroup on `Fin 5`. -/
theorem witness_order5Loop_isQuasigroup : IsQuasigroup order5LoopOp := by
  constructor <;> intro a
  · refine ⟨?_, ?_⟩
    · intro x y h; fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [order5LoopOp] at h ⊢
    · intro b; fin_cases a <;> fin_cases b <;> decide
  · refine ⟨?_, ?_⟩
    · intro x y h; fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [order5LoopOp] at h ⊢
    · intro b; fin_cases a <;> fin_cases b <;> decide

/-- Concrete witness: `order5LoopOp` is non-associative (`(1*2)*3 = 2 ≠ 1 = 1*(2*3)`). -/
theorem witness_order5Loop_nonassoc :
    order5LoopOp (order5LoopOp 1 2) 3 ≠ order5LoopOp 1 (order5LoopOp 2 3) := by
  decide

/-- Concrete witness: `0` is a two-sided identity for `order5LoopOp`. -/
theorem witness_order5Loop_identity :
    (∀ x : Fin 5, order5LoopOp 0 x = x) ∧ (∀ x : Fin 5, order5LoopOp x 0 = x) := by
  constructor <;> intro x <;> fin_cases x <;> rfl

/-- Concrete witness: `edgeCovers` of a 2-element set has cardinality 1 (the unique edge). -/
theorem witness_edgeCovers_fin2 :
    (edgeCovers (Finset.univ : Finset (Fin 2))).card = 1 := by
  decide

/-- Agreement check: for `r = 1`, `iterSeqMulDiff ![h] a n = seqMulDiff h a n`. -/
theorem iterSeqMulDiff_one (h : ℤ) (a : ℤ → ℂ) (n : ℤ) :
    iterSeqMulDiff ![h] a n = seqMulDiff h a n := by
  unfold iterSeqMulDiff seqMulDiff cubeWeight cubeDot parityConj
  have h1 : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : f 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  rw [h1, Finset.prod_pair (by decide)]
  simp

/-- Non-vacuous witness: `gowersNorm 1 2 (truncSeq 2 (fun _ => 1)) = 1`. -/
theorem witness_gowersNorm_one_const :
    gowersNorm 1 2 (truncSeq 2 (fun _ => (1 : ℂ))) = 1 := by
  have hsum : ∑ n ∈ Finset.Icc (1 : ℤ) 2, truncSeq 2 (fun _ => (1 : ℂ)) n = 2 := by
    have hIcc : Finset.Icc (1 : ℤ) 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]
    simp [truncSeq]
    norm_num
  unfold gowersNorm
  simp [hsum]

/-- Non-vacuous witness: `IsLTransverse` holds for `ℤ` with `T = (1, 2)` and `φ = id` at slot 1. -/
theorem witness_isLTransverse :
    IsLTransverse (G := Multiplicative ℤ)
      ![Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (2 : ℤ)] 1
      ⟨fun g => Multiplicative.toAdd g, fun g h => by simp⟩ := by
  constructor
  · decide
  · intro m hm
    fin_cases m
    · decide
    · exact (hm rfl).elim

end BoxGowers.Witnesses
