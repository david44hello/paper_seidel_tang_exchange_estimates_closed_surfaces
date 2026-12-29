-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SeidelTangDefs

@[expose] public section

/-!
# Generating Function and Cauchy Estimate for `ell k a`

Proves the generating function `(3.1)`, the identity `q3 a = -2 * ell 1 a`, the closed-form
binomial-expansion identity and exponential generating function for `ell k a`, and the Cauchy
contour estimate `∑_{a ≥ 0} (a + 1) |ell k a| ≤ 4 e³ (k + 3)²`.
-/

open scoped ComplexConjugate Topology
open Complex Finset

noncomputable section

namespace SeidelTang

/-! ## Relation to `LaughlinGap.q3` -/

theorem q3_eq_neg_two_mul_ell_one_proof (a : ℕ) :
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
      Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel_right, hc1, hc2,
      LaughlinGap.q3, pow_succ]
    push_cast
    ring

/-! ## Negative binomial series and generating function `(3.1)` -/

private lemma choose_sum_range (k n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), Nat.choose (k + m) k = Nat.choose (k + 1 + n) (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + 1 + (n + 1) = (k + (n + 1)) + 1 := by omega
    have h2 : k + 1 + n = k + (n + 1) := by omega
    rw [h1, h2, Nat.choose_succ_succ]
    ring

private lemma choose_le_pow (k n : ℕ) : (Nat.choose (k + n) k : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
  have h1 : Nat.choose (k + n) k ≤ (n + 1) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 : Nat.choose (k + 1 + n) (k + 1) * (k + 1) =
          Nat.choose (k + n) k * (k + 1 + n) := by
        have := Nat.add_one_mul_choose_eq (k + n) k
        have heq : k + n + 1 = k + 1 + n := by omega
        rw [heq] at this
        linarith
      have h3 : Nat.choose (k + 1 + n) (k + 1) * (k + 1) ≤ (n + 1) ^ (k + 1) * (k + 1) := by
        calc Nat.choose (k + 1 + n) (k + 1) * (k + 1)
            = Nat.choose (k + n) k * (k + 1 + n) := h2
          _ ≤ (n + 1) ^ k * (k + 1 + n) := Nat.mul_le_mul_right _ ih
          _ ≤ (n + 1) ^ k * ((n + 1) * (k + 1)) := by
              refine Nat.mul_le_mul_left _ ?_
              nlinarith
          _ = (n + 1) ^ (k + 1) * (k + 1) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos k)
  exact_mod_cast h1

private lemma summable_negBinom (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun n : ℕ => ‖((Nat.choose (k + n) k : ℝ) : ℂ) * w ^ n‖ := by
  have hgeom : Summable fun n : ℕ => ((n : ℝ) + 1) ^ k * ‖w‖ ^ n := by
    have h0 := (summable_nat_add_iff 1).2
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k (r := ‖w‖) (by simpa using hw))
    have h1 := h0.mul_right (‖w‖⁻¹)
    by_cases hw0 : ‖w‖ = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [hw0, zero_pow hn0]
    · refine h1.congr fun n => ?_
      push_cast
      rw [pow_succ]
      field_simp [hw0]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (choose_le_pow k n) (pow_nonneg (norm_nonneg _) _)

/-- Negative binomial series `∑_n C(k+n, k) w^n = (1 - w)^{-(k+1)}` for `‖w‖ < 1`. -/
lemma hasSum_negBinom (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => ((Nat.choose (k + n) k : ℝ) : ℂ) * w ^ n) ((1 - w) ^ (k + 1))⁻¹ := by
  induction k with
  | zero =>
    simpa using hasSum_geometric_of_norm_lt_one hw
  | succ k ih =>
    have h0 : HasSum (fun n : ℕ => w ^ n) (1 - w)⁻¹ := hasSum_geometric_of_norm_lt_one hw
    have hs1 : Summable fun n : ℕ => ‖((Nat.choose (k + n) k : ℝ) : ℂ) * w ^ n‖ :=
      summable_negBinom k hw
    have hs2 : Summable fun n : ℕ => ‖w ^ n‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg w) hw
    have hprod := hasSum_sum_range_mul_of_summable_norm hs1 hs2
    rw [ih.tsum_eq, h0.tsum_eq, ← mul_inv, ← pow_succ] at hprod
    refine hprod.congr_fun fun n => ?_
    have hterm : ∀ m ∈ Finset.range (n + 1),
        ((Nat.choose (k + m) k : ℝ) : ℂ) * w ^ m * w ^ (n - m) =
          ((Nat.choose (k + m) k : ℝ) : ℂ) * w ^ n := fun m hm => by
      have hm' : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hm']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    have hnat : ∑ m ∈ Finset.range (n + 1), Nat.choose (k + m) k = Nat.choose (k + 1 + n) (k + 1) :=
      choose_sum_range k n
    exact_mod_cast hnat.symm

/-- Generating function `(3.1)` for `ell k a`. -/
theorem ell_generating_hasSum_proof (k : ℕ) {z : ℂ} (hz : ‖z‖ < 2) :
    HasSum (fun a : ℕ => (ell k a : ℂ) * z ^ a)
      ((z + 1 / 2) ^ k / (1 + z / 2) ^ (k + 1)) := by
  have hw : ‖-z / 2‖ < 1 := by
    rw [norm_div, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hnb := hasSum_negBinom k hw
  have h1w : (1 : ℂ) - (-z / 2) = 1 + z / 2 := by ring
  rw [h1w] at hnb
  -- For each j ≤ k, shift the series by j and multiply by C(k, j) (1/2)^(k-j) z^j
  have hshift : ∀ j : ℕ,
      HasSum (fun a : ℕ => if j ≤ a then
          ((Nat.choose k j : ℝ) : ℂ) * ((Nat.choose (k + a - j) k : ℝ) : ℂ) *
            ((1 / 2 : ℝ) : ℂ) ^ (k - j) * ((-1 / 2 : ℝ) : ℂ) ^ (a - j) * z ^ a else 0)
        (((Nat.choose k j : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - j) * z ^ j *
          ((1 + z / 2) ^ (k + 1))⁻¹) := by
    intro j
    rw [← hasSum_nat_add_iff' j]
    have hpre : ∑ a ∈ Finset.range j,
        (if j ≤ a then
          ((Nat.choose k j : ℝ) : ℂ) * ((Nat.choose (k + a - j) k : ℝ) : ℂ) *
            ((1 / 2 : ℝ) : ℂ) ^ (k - j) * ((-1 / 2 : ℝ) : ℂ) ^ (a - j) * z ^ a else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => if_neg (not_le.2 (Finset.mem_range.1 ha))
    rw [hpre, sub_zero]
    refine (hnb.mul_left (((Nat.choose k j : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - j) * z ^ j)).congr_fun
      fun n => ?_
    rw [if_pos (Nat.le_add_left j n), Nat.add_sub_cancel, show k + (n + j) - j = k + n by omega,
      pow_add]
    have heq : (-z / 2 : ℂ) ^ n = ((-1 / 2 : ℝ) : ℂ) ^ n * z ^ n := by
      rw [show (-z / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) * z by push_cast; ring, mul_pow]
    rw [heq]
    ring
  have hsum := hasSum_sum (s := Finset.range (k + 1)) fun j _ => hshift j
  have hrhs : ∑ j ∈ Finset.range (k + 1),
      ((Nat.choose k j : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - j) * z ^ j *
        ((1 + z / 2) ^ (k + 1))⁻¹ =
      (z + 1 / 2) ^ k / (1 + z / 2) ^ (k + 1) := by
    rw [← Finset.sum_mul, div_eq_mul_inv]
    congr 1
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun a => ?_
  unfold ell
  push_cast
  rw [Finset.sum_mul]
  have hfilt : (Finset.range (k + 1)).filter (fun j => j ≤ a) = Finset.range (min k a + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hfilt]

/-! ## Alternate expansion and exponential generating function -/

/-- A power series converging to `f` on `‖z‖ < 2` gives `HasFPowerSeriesOnBall` on radius `1`. -/
private lemma hasFPowerSeriesOnBall_of_hasSum_two {c : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ {z : ℂ}, ‖z‖ < 2 → HasSum (fun n : ℕ => c n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · have h1 : HasSum (fun n : ℕ => c n * (1 : ℂ) ^ n) (f 1) := h (by norm_num)
    have ht : Filter.Tendsto (fun n : ℕ => c n) Filter.atTop (nhds 0) := by
      simpa using h1.summable.tendsto_atTop_zero
    have htn : Filter.Tendsto (fun n : ℕ => ‖c n‖) Filter.atTop (nhds 0) := by
      simpa using ht.norm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (htn.eventually_le_const (by norm_num : (0 : ℝ) < 1))
    set C : ℝ := max 1 (∑ n ∈ Finset.range N, ‖c n‖)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n => ?_
    have hnorm : ‖FormalMultilinearSeries.ofScalars ℂ c n‖ ≤ ‖c n‖ := by
      rw [FormalMultilinearSeries.ofScalars, norm_smul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
      rw [ContinuousMultilinearMap.mkPiAlgebraFin_apply, one_mul]
      have hlist : ∀ l : List ℂ, ‖l.prod‖ = (l.map (‖·‖)).prod := fun l => by
        induction l with
        | nil => simp
        | cons a l ih => simp [norm_mul, ih]
      rw [hlist]
      simp [List.ofFn_eq_map, Fin.prod_univ_def]; rfl
    rw [NNReal.coe_one, one_pow, mul_one]
    refine hnorm.trans ?_
    by_cases hn : n < N
    · exact (Finset.single_le_sum (fun m _ => norm_nonneg (c m)) (Finset.mem_range.2 hn)).trans
        (le_max_right _ _)
    · exact (hN n (not_lt.1 hn)).trans (le_max_left _ _)
  · intro y hy
    change edist y 0 < 1 at hy
    rw [edist_zero_right] at hy
    have hy' : ‖y‖ < 2 := by
      have h1 : ‖y‖ < 1 := by
        rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_one] at hy
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 hy
      linarith
    simpa [FormalMultilinearSeries.ofScalars, zero_add] using h hy'

/-- The alternate expansion of `ell k a` coming from `(z + 1/2) = (1/2)(1 + z/2) + (3/4) z`:
`ell k a = ∑_{r=0}^k C(k, r) (1/2)^{k-r} (3/4)^r C(a, r) (-1/2)^{a-r}`. -/
lemma ell_eq_sum_choose (k a : ℕ) :
    ell k a = ∑ r ∈ Finset.range (k + 1),
      (Nat.choose k r : ℝ) * (1 / 2 : ℝ) ^ (k - r) * (3 / 4 : ℝ) ^ r *
        (Nat.choose a r : ℝ) * (-1 / 2 : ℝ) ^ (a - r) := by
  let c : ℕ → ℝ := fun a => ∑ r ∈ Finset.range (k + 1),
    (Nat.choose k r : ℝ) * (1 / 2 : ℝ) ^ (k - r) * (3 / 4 : ℝ) ^ r *
      (Nat.choose a r : ℝ) * (-1 / 2 : ℝ) ^ (a - r)
  have hgen_c : ∀ {z : ℂ}, ‖z‖ < 2 →
      HasSum (fun a : ℕ => (c a : ℂ) * z ^ a) ((z + 1 / 2) ^ k / (1 + z / 2) ^ (k + 1)) := by
    intro z hz
    have hw : ‖-z / 2‖ < 1 := by
      rw [norm_div, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
    have hterm : ∀ r : ℕ,
        HasSum (fun a : ℕ =>
            ((Nat.choose k r : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - r) *
              ((3 / 4 : ℝ) : ℂ) ^ r * ((Nat.choose a r : ℝ) : ℂ) *
              ((-1 / 2 : ℝ) : ℂ) ^ (a - r) * z ^ a)
          (((Nat.choose k r : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - r) *
            ((3 / 4 : ℝ) : ℂ) ^ r * z ^ r * ((1 + z / 2) ^ (r + 1))⁻¹) := by
      intro r
      have hnb := hasSum_negBinom r hw
      rw [show (1 : ℂ) - (-z / 2) = 1 + z / 2 by ring] at hnb
      rw [← hasSum_nat_add_iff' r]
      have hpre : ∑ a ∈ Finset.range r,
          ((Nat.choose k r : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - r) *
            ((3 / 4 : ℝ) : ℂ) ^ r * ((Nat.choose a r : ℝ) : ℂ) *
            ((-1 / 2 : ℝ) : ℂ) ^ (a - r) * z ^ a = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 ha)]
        simp
      rw [hpre, sub_zero]
      refine (hnb.mul_left (((Nat.choose k r : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - r) *
        ((3 / 4 : ℝ) : ℂ) ^ r * z ^ r)).congr_fun fun n => ?_
      rw [Nat.add_sub_cancel, add_comm n r, pow_add]
      have heq : (-z / 2 : ℂ) ^ n = ((-1 / 2 : ℝ) : ℂ) ^ n * z ^ n := by
        rw [show (-z / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) * z by push_cast; ring, mul_pow]
      rw [heq]
      ring
    have hsum := hasSum_sum (s := Finset.range (k + 1)) fun r _ => hterm r
    have hne : (1 + z / 2 : ℂ) ≠ 0 := by
      intro h0
      have : z = -2 := by linear_combination 2 * h0
      rw [this, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at hz
      linarith
    have hrhs : ∑ r ∈ Finset.range (k + 1),
        ((Nat.choose k r : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - r) *
          ((3 / 4 : ℝ) : ℂ) ^ r * z ^ r * ((1 + z / 2) ^ (r + 1))⁻¹ =
        (z + 1 / 2) ^ k / (1 + z / 2) ^ (k + 1) := by
      have hdecomp : z + 1 / 2 = (3 / 4 : ℂ) * z + (1 / 2 : ℂ) * (1 + z / 2) := by ring
      rw [hdecomp, add_pow, Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      have hpow : (1 + z / 2) ^ (k + 1) = (1 + z / 2) ^ (k - r) * (1 + z / 2) ^ (r + 1) := by
        rw [← pow_add]; congr 1; omega
      have hne1 : (1 + z / 2) ^ (k - r) ≠ 0 := pow_ne_zero _ hne
      have hne2 : (1 + z / 2) ^ (r + 1) ≠ 0 := pow_ne_zero _ hne
      rw [hpow, mul_pow, mul_pow]
      push_cast
      rw [eq_div_iff (mul_ne_zero hne1 hne2)]
      calc (Nat.choose k r : ℂ) * (1 / 2 : ℂ) ^ (k - r) * (3 / 4 : ℂ) ^ r * z ^ r *
            ((1 + z / 2) ^ (r + 1))⁻¹ * ((1 + z / 2) ^ (k - r) * (1 + z / 2) ^ (r + 1))
          = (Nat.choose k r : ℂ) * (1 / 2 : ℂ) ^ (k - r) * (3 / 4 : ℂ) ^ r * z ^ r *
            (1 + z / 2) ^ (k - r) * (((1 + z / 2) ^ (r + 1))⁻¹ * (1 + z / 2) ^ (r + 1)) := by ring
        _ = (Nat.choose k r : ℂ) * (1 / 2 : ℂ) ^ (k - r) * (3 / 4 : ℂ) ^ r * z ^ r *
            (1 + z / 2) ^ (k - r) * 1 := by rw [inv_mul_cancel₀ hne2]
        _ = _ := by ring
    rw [hrhs] at hsum
    refine hsum.congr_fun fun a => ?_
    simp only [c]
    push_cast
    rw [Finset.sum_mul]
  have hps1 := (hasFPowerSeriesOnBall_of_hasSum_two (fun hz => ell_generating_hasSum_proof k hz)).hasFPowerSeriesAt
  have hps2 := (hasFPowerSeriesOnBall_of_hasSum_two (fun hz => hgen_c hz)).hasFPowerSeriesAt
  have heq := hps1.eq_formalMultilinearSeries hps2
  have hcoeff := congrFun (congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ =>
    fun n => p n (fun _ => 1)) heq) a
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    one_pow, smul_eq_mul, mul_one] at hcoeff
  have hres : ell k a = c a := by exact_mod_cast hcoeff
  exact hres

/-- Exponential generating function for `ell k a`, used to sum `∑_a ell k a * planarR3 a`. -/
theorem ell_exp_generating (k : ℕ) (t : ℂ) :
    HasSum (fun a : ℕ => (ell k a : ℂ) * (t ^ a / (a.factorial : ℂ)))
      (exp (-t / 2) * ∑ r ∈ Finset.range (k + 1),
        ((Nat.choose k r : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - r) *
          (((3 / 4 : ℂ) * t) ^ r / (r.factorial : ℂ))) := by
  have hterm : ∀ r : ℕ,
      HasSum (fun a : ℕ =>
          ((Nat.choose k r : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - r) *
            ((3 / 4 : ℝ) : ℂ) ^ r * ((Nat.choose a r : ℝ) : ℂ) *
            ((-1 / 2 : ℝ) : ℂ) ^ (a - r) * (t ^ a / (a.factorial : ℂ)))
        (exp (-t / 2) * (((Nat.choose k r : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - r) *
          (((3 / 4 : ℂ) * t) ^ r / (r.factorial : ℂ)))) := by
    intro r
    have hexp : HasSum (fun n : ℕ => (-t / 2) ^ n / (n.factorial : ℂ)) (exp (-t / 2)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (-t / 2)
    rw [← hasSum_nat_add_iff' r]
    have hpre : ∑ a ∈ Finset.range r,
        ((Nat.choose k r : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - r) *
          ((3 / 4 : ℝ) : ℂ) ^ r * ((Nat.choose a r : ℝ) : ℂ) *
          ((-1 / 2 : ℝ) : ℂ) ^ (a - r) * (t ^ a / (a.factorial : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 ha)]
      simp
    rw [hpre, sub_zero, mul_comm (exp (-t / 2))]
    refine (hexp.mul_left (((Nat.choose k r : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - r) *
      (((3 / 4 : ℂ) * t) ^ r / (r.factorial : ℂ)))).congr_fun fun n => ?_
    have hch : (Nat.choose (n + r) r : ℂ) * (r.factorial : ℂ) * (n.factorial : ℂ) =
        ((n + r).factorial : ℂ) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r n)
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this
    have hrne : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    have hnne : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hnrne : ((n + r).factorial : ℂ) ≠ 0 := by exact_mod_cast (n + r).factorial_ne_zero
    rw [Nat.add_sub_cancel, pow_add, mul_pow,
      show (-t / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) * t by push_cast; ring, mul_pow]
    push_cast
    rw [show (Nat.choose (n + r) r : ℂ) = ((n + r).factorial : ℂ) / ((r.factorial : ℂ) * (n.factorial : ℂ)) by
      rw [eq_div_iff (mul_ne_zero hrne hnne)]
      linear_combination hch]
    field_simp [hrne, hnne, hnrne]
  have hsum := hasSum_sum (s := Finset.range (k + 1)) fun r _ => hterm r
  rw [← Finset.mul_sum] at hsum
  refine hsum.congr_fun fun a => ?_
  rw [ell_eq_sum_choose k a]
  push_cast
  rw [Finset.sum_mul]

/-! ## Cauchy contour bound for `ell k a` -/

/-- Pointwise bound `|(z + 1/2) / (1 + z/2)| ≤ 1 + 3 / (k + 1)` on `|z| = 1 + 1 / (k + 2)`. -/
private lemma norm_mobius_le_on_circle (k : ℕ) {z : ℂ}
    (hz : ‖z‖ = 1 + 1 / ((k : ℝ) + 2)) :
    ‖(z + 1 / 2) / (1 + z / 2)‖ ≤ 1 + 3 / ((k : ℝ) + 1) ∧
      ‖(1 + z / 2)⁻¹‖ ≤ 4 := by
  set r : ℝ := 1 + 1 / ((k : ℝ) + 2) with hr
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr1 : 1 < r := by rw [hr]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hr2 : r ≤ 3 / 2 := by
    rw [hr]
    have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hre_ge : -r ≤ z.re := by
    have := Complex.abs_re_le_norm z
    rw [hz] at this
    exact (abs_le.1 this).1
  have hden_pos : 0 < 1 - r / 2 := by linarith
  have hden_ge : 1 / 4 ≤ ‖1 + z / 2‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-(z / 2))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_div, hz, show ‖(2 : ℂ)‖ = 2 by norm_num] at h1
    linarith
  have hinv : ‖(1 + z / 2)⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    calc ‖1 + z / 2‖⁻¹ ≤ (1 / 4)⁻¹ := inv_anti₀ (by norm_num) hden_ge
      _ = 4 := by norm_num
  refine ⟨?_, hinv⟩
  have hns1 : ‖z + 1 / 2‖ ^ 2 = r ^ 2 + 1 / 4 + z.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hnsz : z.re * z.re + z.im * z.im = r ^ 2 := by
      have := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, hz] at this
      linarith
    simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, zero_div, add_zero]
    linarith
  have hns2 : ‖1 + z / 2‖ ^ 2 = 1 + r ^ 2 / 4 + z.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hnsz : z.re * z.re + z.im * z.im = r ^ 2 := by
      have := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, hz] at this
      linarith
    simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, zero_add]
    linarith
  have hden2_pos : 0 < ‖1 + z / 2‖ ^ 2 := by positivity
  have hrat : (r - 1 / 2) / (1 - r / 2) = 1 + 3 / ((k : ℝ) + 1) := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    rw [div_eq_iff hden_pos.ne', hr]
    field_simp [hk1, hk2]
    ring
  rw [← hrat, norm_div]
  have hnum_nn : 0 ≤ (r - 1 / 2) / (1 - r / 2) := div_nonneg (by linarith) hden_pos.le
  rw [← sq_le_sq₀ (by positivity) hnum_nn, div_pow, div_pow, hns1, hns2,
    div_le_div_iff₀ (by linarith) (by positivity)]
  have hdiff : (r ^ 2 + 1 / 4 + z.re) * (1 - r / 2) ^ 2 -
      (r - 1 / 2) ^ 2 * (1 + r ^ 2 / 4 + z.re) =
      -(3 / 4) * (r ^ 2 - 1) * (z.re + r) := by ring
  nlinarith [sq_nonneg (r - 1), hdiff]

/-- Pointwise Cauchy estimate: `|ell k a| ≤ 4 e³ · (1 + 1 / (k + 2))^{-a}`. -/
lemma abs_ell_le_cauchy (k a : ℕ) :
    |ell k a| ≤ 4 * Real.exp 3 * ((1 + 1 / ((k : ℝ) + 2))⁻¹) ^ a := by
  set r : ℝ := 1 + 1 / ((k : ℝ) + 2) with hr
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hr_lt2 : r < 2 := by
    rw [hr]
    have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  let f : ℂ → ℂ := fun z => (z + 1 / 2) ^ k / (1 + z / 2) ^ (k + 1)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 2) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hne : (1 + z / 2 : ℂ) ≠ 0 := by
      intro h0
      have : z = -2 := by linear_combination 2 * h0
      rw [this, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at hz
      linarith
    exact (((differentiableAt_id (𝕜 := ℂ).add (differentiableAt_const _)).pow k).div
      (((differentiableAt_const _).add (differentiableAt_id (𝕜 := ℂ).div_const _)).pow (k + 1))
      (pow_ne_zero _ hne)).differentiableWithinAt
  have hcl : DiffContOnCl ℂ f (Metric.ball 0 r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (0 : ℂ) hr_pos.ne']
    exact hf_diff.mono (Metric.closedBall_subset_ball hr_lt2)
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ 4 * Real.exp 3 := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    obtain ⟨h1, h2⟩ := norm_mobius_le_on_circle k hz
    have hne : (1 + z / 2 : ℂ) ≠ 0 := by
      intro h0
      have : z = -2 := by linear_combination 2 * h0
      rw [this, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at hz
      linarith
    have hf_eq : f z = ((z + 1 / 2) / (1 + z / 2)) ^ k * (1 + z / 2)⁻¹ := by
      simp only [f, div_pow, pow_succ]
      field_simp [hne]
    rw [hf_eq, norm_mul, norm_pow]
    have hpow : ‖(z + 1 / 2) / (1 + z / 2)‖ ^ k ≤ Real.exp 3 := by
      calc ‖(z + 1 / 2) / (1 + z / 2)‖ ^ k
          ≤ (1 + 3 / ((k : ℝ) + 1)) ^ k := pow_le_pow_left₀ (norm_nonneg _) h1 k
        _ ≤ (Real.exp (3 / ((k : ℝ) + 1))) ^ k := by
            refine pow_le_pow_left₀ (by positivity) ?_ k
            linarith [Real.add_one_le_exp (3 / ((k : ℝ) + 1))]
        _ = Real.exp ((k : ℝ) * (3 / ((k : ℝ) + 1))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 3 := by
            refine Real.exp_le_exp.2 ?_
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            linarith
    calc ‖(z + 1 / 2) / (1 + z / 2)‖ ^ k * ‖(1 + z / 2)⁻¹‖
        ≤ Real.exp 3 * 4 := mul_le_mul hpow h2 (norm_nonneg _) (Real.exp_pos 3).le
      _ = 4 * Real.exp 3 := by ring
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le a hr_pos hcl hbound
  have hps := hasFPowerSeriesOnBall_of_hasSum_two (f := f) (fun hz => ell_generating_hasSum_proof k hz)
  have hid : iteratedDeriv a f 0 = (a.factorial : ℂ) * (ell k a : ℂ) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have hfs := hps.factorial_smul (1 : ℂ) a
    rw [← hfs]
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
      one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]
  rw [hid, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hcauchy
  have hfac : (0 : ℝ) < (a.factorial : ℝ) := by positivity
  rw [div_eq_mul_inv, ← inv_pow] at hcauchy
  have hres := le_of_mul_le_mul_left (by
    calc (a.factorial : ℝ) * |ell k a|
        ≤ (a.factorial : ℝ) * (4 * Real.exp 3) * (r⁻¹) ^ a := by
          simpa [mul_assoc] using hcauchy
      _ = (a.factorial : ℝ) * (4 * Real.exp 3 * (r⁻¹) ^ a) := by ring) hfac
  exact hres

/-- Cauchy contour estimate from Theorem 3:
`∑_{a ≥ 0} (a + 1) |ell k a| ≤ 4 e³ (k + 3)²`. -/
theorem cauchy_ell_sum_bound_proof (k : ℕ) :
    Summable (fun a : ℕ => ((a : ℝ) + 1) * |ell k a|) ∧
      ∑' a : ℕ, ((a : ℝ) + 1) * |ell k a| ≤ 4 * Real.exp 3 * ((k : ℝ) + 3) ^ 2 := by
  set r : ℝ := 1 + 1 / ((k : ℝ) + 2) with hr
  set q : ℝ := r⁻¹ with hq
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr1 : 1 < r := by rw [hr]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hr1
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have h1q : 1 - q = 1 / ((k : ℝ) + 3) := by
    rw [hq, hr]
    field_simp
    ring
  -- ∑_{a ≥ 0} (a + 1) q^a = (1 - q)^{-2} = (k + 3)^2
  have hgeom : HasSum (fun a : ℕ => ((a : ℝ) + 1) * q ^ a) (((k : ℝ) + 3) ^ 2) := by
    have hnb := hasSum_negBinom 1 (w := (q : ℂ)) (by simpa [Complex.norm_real] using hq_norm)
    have hsum : HasSum (fun a : ℕ => (((a : ℝ) + 1) * q ^ a : ℝ)) (((1 - q) ^ 2)⁻¹) := by
      have hre := Complex.reCLM.hasSum hnb
      refine hre.congr_fun (fun a => ?_) |>.trans_eq ?_
      · simp only [Complex.reCLM_apply]
        have hch : Nat.choose (1 + a) 1 = a + 1 := by rw [Nat.choose_one_right]; omega
        rw [hch]
        norm_cast
      · simp only [Complex.reCLM_apply]
        norm_cast
    rw [h1q, one_div, inv_pow, inv_inv] at hsum
    exact hsum
  have hmaj : HasSum (fun a : ℕ => 4 * Real.exp 3 * (((a : ℝ) + 1) * q ^ a))
      (4 * Real.exp 3 * ((k : ℝ) + 3) ^ 2) :=
    hgeom.mul_left (4 * Real.exp 3)
  have hle : ∀ a : ℕ, ((a : ℝ) + 1) * |ell k a| ≤ 4 * Real.exp 3 * (((a : ℝ) + 1) * q ^ a) := by
    intro a
    calc ((a : ℝ) + 1) * |ell k a|
        ≤ ((a : ℝ) + 1) * (4 * Real.exp 3 * q ^ a) :=
          mul_le_mul_of_nonneg_left (abs_ell_le_cauchy k a) (by positivity)
      _ = 4 * Real.exp 3 * (((a : ℝ) + 1) * q ^ a) := by ring
  have hs : Summable fun a : ℕ => ((a : ℝ) + 1) * |ell k a| :=
    Summable.of_nonneg_of_le (fun a => by positivity) hle hmaj.summable
  refine ⟨hs, ?_⟩
  rw [← hmaj.tsum_eq]
  exact hs.tsum_le_tsum hle hmaj.summable

end SeidelTang
