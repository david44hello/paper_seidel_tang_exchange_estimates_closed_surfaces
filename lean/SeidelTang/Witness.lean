-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SeidelTangDefs

@[expose] public section

/-!
# Concrete Non-Vacuous Witnesses for `SeidelTangDefs`

Verifies that the structures in `SeidelTangDefs` are mutually consistent and non-vacuous
(including nonzero two-field data and explicit values of `ell` and `cT`).
-/

open scoped ComplexConjugate InnerProductSpace
open Finset

noncomputable section

namespace SeidelTang

namespace Witness

/-- Sample values of `ell k a` matching `(3.1)`. -/
theorem ell_zero_zero : ell 0 0 = 1 := by
  simp [ell]

theorem ell_zero_one : ell 0 1 = -1 / 2 := by
  simp [ell]

theorem ell_one_zero : ell 1 0 = 1 / 2 := by
  simp [ell]

theorem ell_one_one : ell 1 1 = 1 / 2 := by
  simp [ell, Finset.sum_range_succ]
  norm_num

theorem ell_one_two : ell 1 2 = -5 / 8 := by
  simp [ell, Finset.sum_range_succ]
  norm_num

/-- Explicit identity `q3 a = -2 * ell 1 a` (needed for the witness below). -/
theorem q3_eq_neg_two_ell_one_witness (a : ℕ) :
    LaughlinGap.q3 a = -2 * ell 1 a := by
  cases a with
  | zero =>
    simp [LaughlinGap.q3, ell]
  | succ n =>
    have hmin : min 1 (n + 1) = 1 := Nat.min_eq_left (Nat.succ_pos n)
    rw [ell, hmin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have hc1 : Nat.choose (1 + (n + 1)) 1 = n + 2 := by rw [Nat.choose_one_right]; omega
    have hc2 : Nat.choose (1 + (n + 1) - 1) 1 = n + 1 := by
      rw [show 1 + (n + 1) - 1 = n + 1 by omega, Nat.choose_one_right]
    simp only [zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero,
      Nat.sub_self, pow_zero, mul_one,
      Nat.add_sub_cancel_right, hc1, hc2,
      LaughlinGap.q3, pow_succ]
    push_cast
    ring

/-- Concrete non-trivial `TwoFieldData` with nonzero `b`, nonempty `I`, and nonzero `α`. -/
def sampleTwoFieldData : TwoFieldData where
  b t := if t then 0 else 1 / 2
  I t := if t then ∅ else {0}
  α t j p := if !t ∧ j = 0 ∧ p = 0 then 1 else 0
  deg_le t j hj m hm := by
    cases t
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hj hm ⊢
      omega
    · simp at hj

theorem sample_Xcoeff_zero : sampleTwoFieldData.Xcoeff false 0 0 = 1 := by
  simp [TwoFieldData.Xcoeff, TwoFieldData.al, TwoFieldData.tval, sampleTwoFieldData,
    LaughlinGap.s3, LaughlinGap.coup]

theorem sample_planarTrimer_zero : sampleTwoFieldData.planarTrimer 0 = 4 / 3 := by
  have hX0 : sampleTwoFieldData.Xcoeff false 0 0 = 1 := sample_Xcoeff_zero
  have hX_pos : ∀ T, 0 < T → sampleTwoFieldData.Xcoeff false 0 T = 0 := by
    intro T hT
    simp only [TwoFieldData.Xcoeff, TwoFieldData.tval, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_le, Nat.sub_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hne : T ≠ 0 := hT.ne'
    simp [TwoFieldData.al, sampleTwoFieldData, hne]
  have hXt : ∀ T, sampleTwoFieldData.Xcoeff true 0 T = 0 := by
    intro T
    simp [TwoFieldData.Xcoeff, TwoFieldData.al, sampleTwoFieldData]
  unfold TwoFieldData.planarTrimer
  rw [Fintype.sum_bool]
  have hsum_t : ∑ T ∈ Finset.range 17,
      (2 * sampleTwoFieldData.b true * LaughlinGap.s3 0 T (TwoFieldData.tval true) *
        sampleTwoFieldData.Xcoeff true 0 T + sampleTwoFieldData.Xcoeff true 0 T ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun T _ => by simp [hXt T]
  have hsum_f : ∑ T ∈ Finset.range 17,
      (2 * sampleTwoFieldData.b false * LaughlinGap.s3 0 T (TwoFieldData.tval false) *
        sampleTwoFieldData.Xcoeff false 0 T + sampleTwoFieldData.Xcoeff false 0 T ^ 2) = 2 := by
    rw [Finset.sum_eq_single 0]
    · rw [hX0]
      simp only [sampleTwoFieldData, TwoFieldData.tval, Bool.false_eq_true, ↓reduceIte,
        LaughlinGap.s3, LaughlinGap.coup, le_refl, and_self, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_self (one_ne_zero), Real.sqrt_one, pow_zero,
        Polynomial.coeff_one_zero]
      norm_num
    · intro T _ hT0
      rw [hX_pos T (Nat.pos_of_ne_zero hT0)]
      ring
    · simp
  rw [hsum_t, hsum_f]
  norm_num

theorem sample_planarTrimer_pos (a : ℕ) (ha : 0 < a) :
    sampleTwoFieldData.planarTrimer a = 0 := by
  have hXt : ∀ T, sampleTwoFieldData.Xcoeff true a T = 0 := fun T => by
    simp [TwoFieldData.Xcoeff, TwoFieldData.al, sampleTwoFieldData]
  have hXf : ∀ T, sampleTwoFieldData.Xcoeff false a T = 0 := by
    intro T
    by_cases hT : T = 0
    · subst hT
      simp [TwoFieldData.Xcoeff, TwoFieldData.tval, LaughlinGap.s3, LaughlinGap.coup,
        Nat.not_le.2 ha]
    · simp only [TwoFieldData.Xcoeff, TwoFieldData.tval, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_le, Nat.sub_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      simp [TwoFieldData.al, sampleTwoFieldData, hT]
  unfold TwoFieldData.planarTrimer
  rw [Fintype.sum_bool]
  have h1 : ∑ T ∈ Finset.range 17,
      (2 * sampleTwoFieldData.b true * LaughlinGap.s3 a T (TwoFieldData.tval true) *
        sampleTwoFieldData.Xcoeff true a T + sampleTwoFieldData.Xcoeff true a T ^ 2) = 0 :=
    Finset.sum_eq_zero fun T _ => by simp [hXt T]
  have h2 : ∑ T ∈ Finset.range 17,
      (2 * sampleTwoFieldData.b false * LaughlinGap.s3 a T (TwoFieldData.tval false) *
        sampleTwoFieldData.Xcoeff false a T + sampleTwoFieldData.Xcoeff false a T ^ 2) = 0 :=
    Finset.sum_eq_zero fun T _ => by simp [hXf T]
  rw [h1, h2]; ring

theorem sample_M_eq_zero {D : ℕ} (hD : 1 ≤ D) (r s : ℕ) :
    sampleTwoFieldData.M D r s = 0 := by
  unfold TwoFieldData.M
  rw [Fintype.sum_bool]
  have h1 : ∑ j ∈ sampleTwoFieldData.I true, ∑ m ∈ sampleTwoFieldData.I true,
      ∑ p ∈ Finset.range (TwoFieldData.tval true + j + 1),
      ∑ q ∈ Finset.range (TwoFieldData.tval true + m + 1),
        sampleTwoFieldData.al true j p * sampleTwoFieldData.al true m q *
          (LaughlinGap.s4 D r p (TwoFieldData.tval true + j - p) m *
            LaughlinGap.s4 D s q (TwoFieldData.tval true + m - q) j) = 0 := by
    simp [sampleTwoFieldData]
  have h2 : ∑ j ∈ sampleTwoFieldData.I false, ∑ m ∈ sampleTwoFieldData.I false,
      ∑ p ∈ Finset.range (TwoFieldData.tval false + j + 1),
      ∑ q ∈ Finset.range (TwoFieldData.tval false + m + 1),
        sampleTwoFieldData.al false j p * sampleTwoFieldData.al false m q *
          (LaughlinGap.s4 D r p (TwoFieldData.tval false + j - p) m *
            LaughlinGap.s4 D s q (TwoFieldData.tval false + m - q) j) = 0 := by
    simp [sampleTwoFieldData, TwoFieldData.tval, LaughlinGap.s4, Nat.not_le.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)]
  rw [h1, h2]; ring

/-- Concrete non-vacuous compiled witness of `TwoFieldPlanarInput` with nonzero `b`, `I`, `α`,
`σ`, and `t_w`, verifying all structural hypotheses hold simultaneously. -/
def sampleTwoFieldPlanarInput : TwoFieldPlanarInput (1 / 4) 0 2 where
  data := sampleTwoFieldData
  h_eq := by simp [sampleTwoFieldData]; norm_num
  σ a := if a = 0 then -(4 / 3) else 0
  σ_vanish a ha := by simp [show a ≠ 0 by omega]
  trimer_planar a := by
    cases a with
    | zero => simp [sample_planarTrimer_zero]
    | succ n => simp [sample_planarTrimer_pos (n + 1) (Nat.succ_pos n)]
  quartet_planar D hD v := by
    have hD1 : 1 ≤ D := (Finset.mem_Icc.1 hD).1
    have hsum : (∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
        (((if r = 1 ∧ s = 1 then (0 : ℝ) else 0) - sampleTwoFieldData.M D r s : ℝ) : ℂ) *
          conj (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D r A : ℂ) * v A) *
          (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D s A : ℂ) * v A)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      simp [sample_M_eq_zero hD1 r s]
    rw [hsum]; simp
  t_w k := if k = 1 then 2 else 0
  t_nonneg k := by split_ifs <;> norm_num
  t_decay := ⟨4, by norm_num, fun k => by
    by_cases hk : k = 1
    · subst hk; norm_num
    · simp only [hk, ↓reduceIte]; positivity⟩
  B_eq := by
    rw [tsum_eq_single 1]
    · simp
    · intro k hk; simp [hk]
  scalar_budget a ha0 _ _ := by
    rw [tsum_eq_single 1]
    · simp only [ha0, ↓reduceIte, add_zero, q3_eq_neg_two_ell_one_witness]
      linarith
    · intro k hk; simp [hk]

end Witness

end SeidelTang
