-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SeidelTangDefs
public import SeidelTang.EllCauchy
public import SeidelTang.PlanarSwap
public import SeidelTang.SurfaceBridge
public import SeidelTang.ChartSwap

@[expose] public section

/-!
# Proof of Lemma 4 (`lem:swap`)

Completes Lemma 4 from the building blocks in `SeidelTang.ChartSwap`:
* `planarChart_rot_ratio`: compares the rotation phases `c.rot` and `c'.rot` of any two
  `PlanarChart`s around the same point `o` via approximate-isometry rigidity and the
  gauge-invariant Bargmann 3-point phase.
* `swapP`, `swapG`, `swapM`: the explicit surface operators `P_p`, `G_k = ∑ P_p^* P_p`, and
  `M_k = ∑ (P_p ⊗ I)^* S_{23} (P_p ⊗ I)`.
* `swapG_norm_sub_one_le`: Schur-test bound `‖G_k - 1‖ ≤ ε` from `IsKer.sup2` + `planarG_eq_planarV`.
* `lemma_4_swap_at_pf` & `lemma_4_swap_proof`: full Lemma 4 (`lem:swap`).
-/

open scoped Manifold Topology ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Set Complex Finset Filter

noncomputable section

namespace SeidelTang

/-! ## Part C3: Comparing `rot` between any two `PlanarChart`s around the same centre -/

/-- Minimal `U`-line chart reference needed by `planarChart_rot_ratio` (no `V`-line fields). -/
structure RotRef (T : LaughlinGap.JetSystem) (d : T.X → T.X → ℝ) (κ R' η' : ℝ) (o : T.X) where
  χ : ℂ → T.X
  gauge : ℂ → ℂ
  rot : ℂ → ℂ
  center : χ 0 = o
  sup : ∀ y, d o y ≤ R' / κ → ∃ w ∈ Metric.ball (0 : ℂ) R', χ w = y
  gauge_norm : ∀ w, ‖gauge w‖ = 1
  rot_norm : ∀ w, ‖rot w‖ = 1
  kerU : ∀ j ≤ 1, ∀ z z' : ℂ, ‖z‖ < R' → ‖z'‖ < R' →
    ‖⟪T.u 0 (χ z), T.u j (χ z')⟫_ℂ -
      conj (gauge z) * gauge z' * rot z' ^ j * LaughlinGap.planarU j z z'‖ ≤ η'

set_option maxHeartbeats 800000 in
/-- Comparing a `PlanarChart` and a `RotRef` around the same point `o`: their rotation functions
agree up to a single constant unit complex number `ω` (`‖ω‖ = 1`) on `‖z‖ < R₀`. -/
theorem planarChart_rot_ratio {R₀ ε : ℝ} (hR₀ : 1 ≤ R₀) (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ {T : LaughlinGap.JetSystem} {d : T.X → T.X → ℝ} {κ : ℝ} (_ : 1 ≤ κ)
        {N : ℕ} (_ : 1 ≤ N)
        {R R' η η' : ℝ} (_ : R₀ + 2 ≤ R) (_ : κ * κ * (1 + R₀ + 2) + 1 ≤ R')
        (_ : η ≤ η₀) (_ : η' ≤ η₀) {o : T.X}
        (c : LaughlinGap.PlanarChart T d κ N R η o)
        (c' : RotRef T d κ R' η' o),
        ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < R₀ →
          ∃ w : ℂ, ‖w‖ < R' ∧ c'.χ w = c.χ z ∧ ‖c.rot z - ω * c'.rot w‖ ≤ ε := by
  set m₀ : ℝ := Real.exp (-2 * (R₀ + 1) ^ 2) with hm₀_def
  have hm₀_pos : 0 < m₀ := Real.exp_pos _
  -- δ_d = (4 / m₀) * (η + η') ≤ (8 / m₀) * η₀
  set K_rot : ℝ := Real.exp 1 * (8 + 320 * (R₀ + 2) / m₀ + 100 / m₀) with hK_def
  have hK_pos : 0 < K_rot := by positivity
  set η₀ : ℝ := min (min (m₀ / 64) (1 / 1000)) (min (ε / K_rot) (m₀ / (1000 * (R₀ + 2)))) with hη₀_def
  have hη₀_pos : 0 < η₀ := by positivity
  refine ⟨η₀, hη₀_pos, fun {T d κ} hκ {N} hN {R R' η η'} hR hR' hη hη' {o} c c' => ?_⟩
  have hκ0 : 0 < κ := by linarith
  have hR'pos : 0 < R' := by nlinarith [mul_pos hκ0 hκ0]
  have hη_nn : 0 ≤ η := (norm_nonneg _).trans (c.kerU 0 (Nat.zero_le _) 0 0 (by simp; linarith) (by simp; linarith))
  have hη'_nn : 0 ≤ η' := (norm_nonneg _).trans (c'.kerU 0 (Nat.zero_le _) 0 0 (by simp; linarith) (by simp; linarith))
  -- 1. Choose w : ℂ → ℂ with w 0 = 0 and c'.χ (w z) = c.χ z for ‖z‖ < R₀ + 2
  have hex_w : ∀ z : ℂ, ∃ w : ℂ, (‖z‖ < R₀ + 2 → ‖w‖ < R' ∧ c'.χ w = c.χ z) ∧ (z = 0 → w = 0) := by
    intro z
    by_cases hz0 : z = 0
    · refine ⟨0, fun _ => ⟨by simp [hR'pos], ?_⟩, fun _ => rfl⟩
      rw [hz0, c.center, c'.center]
    · by_cases hz : ‖z‖ < R₀ + 2
      · have hdist : d o (c.χ z) ≤ R' / κ := by
          have h1 := c.sub z (by linarith)
          rw [le_div_iff₀ hκ0]
          have h1' : d o (c.χ z) * κ ≤ κ * (1 + ‖z‖) * κ := mul_le_mul_of_nonneg_right h1 hκ0.le
          have h2 : κ * (1 + ‖z‖) * κ ≤ κ * κ * (1 + R₀ + 2) := by
            have : κ * (1 + ‖z‖) * κ = κ * κ * (1 + ‖z‖) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hκ0.le hκ0.le)
          linarith
        obtain ⟨w, hw_mem, hw_eq⟩ := c'.sup (c.χ z) hdist
        exact ⟨w, fun _ => ⟨mem_ball_zero_iff.1 hw_mem, hw_eq⟩, fun h => absurd h hz0⟩
      · exact ⟨0, fun h => absurd h hz, fun h => absurd h hz0⟩
  choose w hw_prop hw0 using hex_w
  have hw_zero : w 0 = 0 := hw0 0 rfl
  -- 2. Distance preservation on ‖z‖, ‖z'‖ ≤ R₀ + 1
  set δd : ℝ := (4 / m₀) * (η + η') with hδd_def
  have hδd_nn : 0 ≤ δd := by positivity
  have hδd_small : δd ≤ 1 / 8 := by
    have h1 : η + η' ≤ m₀ / 32 := by
      have : η₀ ≤ m₀ / 64 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    calc δd = (4 / m₀) * (η + η') := rfl
      _ ≤ (4 / m₀) * (m₀ / 32) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 8 := by field_simp [hm₀_pos.ne']; ring
  have hdist_pres : ∀ z z' : ℂ, ‖z‖ ≤ R₀ + 1 → ‖z'‖ ≤ R₀ + 1 →
      |‖w z - w z'‖ ^ 2 - ‖z - z'‖ ^ 2| ≤ δd := by
    intro z z' hz hz'
    have hzR : ‖z‖ < R := by linarith
    have hz'R : ‖z'‖ < R := by linarith
    have hwz := hw_prop z (by linarith)
    have hwz' := hw_prop z' (by linarith)
    have k1 := c.kerU 0 (Nat.zero_le _) z z' hzR hz'R
    have k2 := c'.kerU 0 (Nat.zero_le _) (w z) (w z') hwz.1 hwz'.1
    rw [hwz.2, hwz'.2] at k2
    have n1 : ‖conj (c.gauge z) * c.gauge z' * c.rot z' ^ 0 * LaughlinGap.planarU 0 z z'‖ =
        Real.exp (-‖z - z'‖ ^ 2 / 2) := by
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, c.gauge_norm, c.gauge_norm,
        LaughlinGap.norm_planarU]; simp
    have n2 : ‖conj (c'.gauge (w z)) * c'.gauge (w z') * c'.rot (w z') ^ 0 *
        LaughlinGap.planarU 0 (w z) (w z')‖ = Real.exp (-‖w z - w z'‖ ^ 2 / 2) := by
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, c'.gauge_norm, c'.gauge_norm,
        LaughlinGap.norm_planarU]; simp
    have hexp_diff : |Real.exp (-‖w z - w z'‖ ^ 2 / 2) - Real.exp (-‖z - z'‖ ^ 2 / 2)| ≤ η + η' := by
      have a1 := abs_norm_sub_norm_le ⟪T.u 0 (c.χ z), T.u 0 (c.χ z')⟫_ℂ
        (conj (c.gauge z) * c.gauge z' * c.rot z' ^ 0 * LaughlinGap.planarU 0 z z')
      have a2 := abs_norm_sub_norm_le ⟪T.u 0 (c.χ z), T.u 0 (c.χ z')⟫_ℂ
        (conj (c'.gauge (w z)) * c'.gauge (w z') * c'.rot (w z') ^ 0 *
          LaughlinGap.planarU 0 (w z) (w z'))
      rw [n1] at a1; rw [n2] at a2
      have h1 := a1.trans k1
      have h2 := a2.trans k2
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    have hm1 : m₀ ≤ Real.exp (-‖z - z'‖ ^ 2 / 2) := by
      rw [hm₀_def]
      refine Real.exp_le_exp.2 ?_
      have hzz : ‖z - z'‖ ≤ 2 * (R₀ + 1) := by
        calc ‖z - z'‖ ≤ ‖z‖ + ‖z'‖ := norm_sub_le _ _
          _ ≤ 2 * (R₀ + 1) := by linarith
      have hsq : ‖z - z'‖ ^ 2 ≤ (2 * (R₀ + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzz 2
      linarith
    have hm2 : m₀ / 2 ≤ Real.exp (-‖w z - w z'‖ ^ 2 / 2) := by
      have hη_le : η + η' ≤ m₀ / 2 := by
        have : η₀ ≤ m₀ / 64 := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      linarith [(abs_le.1 hexp_diff).1]
    -- Elementary inequality: |x - y| ≤ |e^x - e^y| / min(e^x, e^y)
    have hlog_bound : ∀ a b : ℝ, m₀ / 2 ≤ Real.exp a → m₀ / 2 ≤ Real.exp b →
        |a - b| ≤ (2 / m₀) * |Real.exp a - Real.exp b| := by
      intro a b ha hb
      rcases le_total a b with hab | hba
      · rw [abs_of_nonpos (sub_nonpos.2 hab), abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 hab)),
          neg_sub, neg_sub]
        have h1 : b - a ≤ Real.exp (b - a) - 1 := by linarith [Real.add_one_le_exp (b - a)]
        have h2 : (b - a) * Real.exp a ≤ Real.exp b - Real.exp a := by
          have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos a).le
          have hrhs : (Real.exp (b - a) - 1) * Real.exp a = Real.exp b - Real.exp a := by
            rw [sub_mul, one_mul, ← Real.exp_add, sub_add_cancel]
          linarith
        have h3 : (b - a) * (m₀ / 2) ≤ Real.exp b - Real.exp a :=
          (mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hab)).trans h2
        rw [div_mul_eq_mul_div, le_div_iff₀ hm₀_pos]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.2 hba), abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hba))]
        have h1 : a - b ≤ Real.exp (a - b) - 1 := by linarith [Real.add_one_le_exp (a - b)]
        have h2 : (a - b) * Real.exp b ≤ Real.exp a - Real.exp b := by
          have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos b).le
          have hrhs : (Real.exp (a - b) - 1) * Real.exp b = Real.exp a - Real.exp b := by
            rw [sub_mul, one_mul, ← Real.exp_add, sub_add_cancel]
          linarith
        have h3 : (a - b) * (m₀ / 2) ≤ Real.exp a - Real.exp b :=
          (mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hba)).trans h2
        rw [div_mul_eq_mul_div, le_div_iff₀ hm₀_pos]
        linarith
    have hlb := hlog_bound (-‖w z - w z'‖ ^ 2 / 2) (-‖z - z'‖ ^ 2 / 2) hm2 (by linarith)
    have hsub_eq : |-‖w z - w z'‖ ^ 2 / 2 - -‖z - z'‖ ^ 2 / 2| =
        |‖w z - w z'‖ ^ 2 - ‖z - z'‖ ^ 2| / 2 := by
      rw [show -‖w z - w z'‖ ^ 2 / 2 - -‖z - z'‖ ^ 2 / 2 = -(‖w z - w z'‖ ^ 2 - ‖z - z'‖ ^ 2) / 2 by ring,
        neg_div, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    rw [hsub_eq] at hlb
    have hmul := mul_le_mul_of_nonneg_left hexp_diff (by positivity : (0 : ℝ) ≤ 2 / m₀)
    have hfinal := hlb.trans hmul
    rw [hδd_def]
    have h24 : 2 * (2 / m₀ * (η + η')) = 4 / m₀ * (η + η') := by ring
    linarith
  -- 3. Polarization and orientation via Bargmann 3-point product on (0, 1, I)
  have hpol : ∀ z z' : ℂ, ‖z‖ ≤ R₀ + 1 → ‖z'‖ ≤ R₀ + 1 →
      |(w z * conj (w z')).re - (z * conj z').re| ≤ 3 / 2 * δd := by
    intro z z' hz hz'
    have h1 := hdist_pres z 0 hz (by simp; linarith)
    have h2 := hdist_pres z' 0 hz' (by simp; linarith)
    have h3 := hdist_pres z z' hz hz'
    rw [hw_zero, sub_zero, sub_zero] at h1 h2
    have hre : ∀ a b : ℂ, 2 * (a * conj b).re = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 := fun a b => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub]
      ring
    have hd : 2 * ((w z * conj (w z')).re - (z * conj z').re) =
        (‖w z‖ ^ 2 - ‖z‖ ^ 2) + (‖w z'‖ ^ 2 - ‖z'‖ ^ 2) - (‖w z - w z'‖ ^ 2 - ‖z - z'‖ ^ 2) := by
      rw [mul_sub, hre, hre]; ring
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  set u₁ : ℂ := w 1 with hu₁_def
  set u₂ : ℂ := w I with hu₂_def
  have h1_le : ‖(1 : ℂ)‖ ≤ R₀ + 1 := by simp; linarith
  have hI_le : ‖(I : ℂ)‖ ≤ R₀ + 1 := by simp; linarith
  have hu₁_sq : |‖u₁‖ ^ 2 - 1| ≤ δd := by
    have h := hdist_pres 1 0 h1_le (by simp; linarith)
    simpa [hw_zero, hu₁_def] using h
  have hu₂_sq : |‖u₂‖ ^ 2 - 1| ≤ δd := by
    have h := hdist_pres I 0 hI_le (by simp; linarith)
    simpa [hw_zero, hu₂_def] using h
  have hu12_re : |(u₁ * conj u₂).re| ≤ 3 / 2 * δd := by
    have h := hpol 1 I h1_le hI_le
    simpa [hu₁_def, hu₂_def] using h
  -- Prove (u₁ * conj u₂).im ≤ 0 via Bargmann 3-point product!
  have hu12_im_neg : (u₁ * conj u₂).im ≤ 0 := by
    by_contra hpos
    push Not at hpos
    -- 0 < (u₁ * conj u₂).im < 3/2 < π, so sin ((u₁ * conj u₂).im) > 0!
    have him_lt : (u₁ * conj u₂).im < Real.pi := by
      have h1 : (u₁ * conj u₂).im ≤ ‖u₁ * conj u₂‖ := (Complex.abs_im_le_norm _).trans' (le_abs_self _)
      have h2 : ‖u₁‖ ^ 2 ≤ 2 := by linarith [(abs_le.1 hu₁_sq).2]
      have h3 : ‖u₂‖ ^ 2 ≤ 2 := by linarith [(abs_le.1 hu₂_sq).2]
      have h4 : ‖u₁ * conj u₂‖ ^ 2 ≤ 4 := by
        rw [norm_mul, RCLike.norm_conj, mul_pow]; nlinarith [sq_nonneg ‖u₁‖, sq_nonneg ‖u₂‖]
      have h5 : ‖u₁ * conj u₂‖ ≤ 2 := by nlinarith [norm_nonneg (u₁ * conj u₂)]
      linarith [Real.pi_gt_three]
    have hsin_pos : 0 < Real.sin (u₁ * conj u₂).im := Real.sin_pos_of_pos_of_lt_pi hpos him_lt
    -- Compute Bargmann 3-point product in c and c'!
    have h0R : ‖(0 : ℂ)‖ < R := by simp; linarith
    have h1R : ‖(1 : ℂ)‖ < R := by simp; linarith
    have hIR : ‖(I : ℂ)‖ < R := by simp; linarith
    have hw0' := hw_prop 0 (by simp; linarith)
    have hw1' := hw_prop 1 (by simp; linarith)
    have hwI' := hw_prop I (by simp; linarith)
    have hc_prod : ‖⟪T.u 0 (c.χ 0), T.u 0 (c.χ 1)⟫_ℂ * ⟪T.u 0 (c.χ 1), T.u 0 (c.χ I)⟫_ℂ *
        ⟪T.u 0 (c.χ I), T.u 0 (c.χ 0)⟫_ℂ -
        LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0‖ ≤ 6 * η := by
      have k01 := c.kerU 0 (Nat.zero_le _) 0 1 h0R h1R
      have k1I := c.kerU 0 (Nat.zero_le _) 1 I h1R hIR
      have kI0 := c.kerU 0 (Nat.zero_le _) I 0 hIR h0R
      set a₁ := ⟪T.u 0 (c.χ 0), T.u 0 (c.χ 1)⟫_ℂ
      set a₂ := ⟪T.u 0 (c.χ 1), T.u 0 (c.χ I)⟫_ℂ
      set a₃ := ⟪T.u 0 (c.χ I), T.u 0 (c.χ 0)⟫_ℂ
      set b₁ := conj (c.gauge 0) * c.gauge 1 * c.rot 1 ^ 0 * LaughlinGap.planarU 0 0 1
      set b₂ := conj (c.gauge 1) * c.gauge I * c.rot I ^ 0 * LaughlinGap.planarU 0 1 I
      set b₃ := conj (c.gauge I) * c.gauge 0 * c.rot 0 ^ 0 * LaughlinGap.planarU 0 I 0
      have hb_eq : b₁ * b₂ * b₃ =
          LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0 := by
        have g0 : conj (c.gauge 0) * c.gauge 0 = 1 := by rw [Complex.conj_mul', c.gauge_norm]; simp
        have g1 : conj (c.gauge 1) * c.gauge 1 = 1 := by rw [Complex.conj_mul', c.gauge_norm]; simp
        have gI : conj (c.gauge I) * c.gauge I = 1 := by rw [Complex.conj_mul', c.gauge_norm]; simp
        simp only [b₁, b₂, b₃, pow_zero, mul_one]
        calc conj (c.gauge 0) * c.gauge 1 * LaughlinGap.planarU 0 0 1 *
              (conj (c.gauge 1) * c.gauge I * LaughlinGap.planarU 0 1 I) *
              (conj (c.gauge I) * c.gauge 0 * LaughlinGap.planarU 0 I 0)
            = (conj (c.gauge 0) * c.gauge 0) * (conj (c.gauge 1) * c.gauge 1) *
              (conj (c.gauge I) * c.gauge I) *
              (LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0) := by ring
          _ = _ := by rw [g0, g1, gI]; ring
      have hb_le : ∀ x y : ℂ, ‖LaughlinGap.planarU 0 x y‖ ≤ 1 := fun x y => by
        rw [LaughlinGap.norm_planarU]; simp only [pow_zero, mul_one, Nat.factorial_zero,
          Nat.cast_one, Real.sqrt_one, div_one, Real.exp_le_one_iff]
        nlinarith [sq_nonneg ‖x - y‖]
      have nb1 : ‖b₁‖ ≤ 1 := by
        simp only [b₁, norm_mul, RCLike.norm_conj, c.gauge_norm, pow_zero, mul_one, one_mul]
        exact hb_le 0 1
      have nb2 : ‖b₂‖ ≤ 1 := by
        simp only [b₂, norm_mul, RCLike.norm_conj, c.gauge_norm, pow_zero, mul_one, one_mul]
        exact hb_le 1 I
      have nb3 : ‖b₃‖ ≤ 1 := by
        simp only [b₃, norm_mul, RCLike.norm_conj, c.gauge_norm, pow_zero, mul_one, one_mul]
        exact hb_le I 0
      have na1 : ‖a₁‖ ≤ 1 + η := by
        have := norm_sub_norm_le a₁ b₁; linarith
      have na2 : ‖a₂‖ ≤ 1 + η := by
        have := norm_sub_norm_le a₂ b₂; linarith
      have hη_le1 : η ≤ 1 / 4 := by
        have : η₀ ≤ 1 / 1000 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      rw [← hb_eq]
      have e : a₁ * a₂ * a₃ - b₁ * b₂ * b₃ =
          (a₁ - b₁) * b₂ * b₃ + a₁ * (a₂ - b₂) * b₃ + a₁ * a₂ * (a₃ - b₃) := by ring
      rw [e]
      have hsq_η : (1 + η) * (1 + η) ≤ 2 := by nlinarith
      calc _ ≤ ‖(a₁ - b₁) * b₂ * b₃‖ + ‖a₁ * (a₂ - b₂) * b₃‖ + ‖a₁ * a₂ * (a₃ - b₃)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ η * 1 * 1 + (1 + η) * η * 1 + (1 + η) * (1 + η) * η := by
            simp only [norm_mul]
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul (mul_le_mul k01 nb2 (norm_nonneg _) hη_nn) nb3 (norm_nonneg _) (by positivity)
            · exact mul_le_mul (mul_le_mul na1 k1I (norm_nonneg _) (by positivity)) nb3 (norm_nonneg _) (by positivity)
            · exact mul_le_mul (mul_le_mul na1 na2 (norm_nonneg _) (by positivity)) kI0 (norm_nonneg _) (by positivity)
        _ ≤ 6 * η := by nlinarith
    have hc'_prod : ‖⟪T.u 0 (c.χ 0), T.u 0 (c.χ 1)⟫_ℂ * ⟪T.u 0 (c.χ 1), T.u 0 (c.χ I)⟫_ℂ *
        ⟪T.u 0 (c.χ I), T.u 0 (c.χ 0)⟫_ℂ -
        LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ * LaughlinGap.planarU 0 u₂ 0‖ ≤ 6 * η' := by
      have hχ0 : c'.χ 0 = c.χ 0 := by simpa [hw_zero] using hw0'.2
      have k01 := c'.kerU 0 (Nat.zero_le _) 0 u₁ (hw_zero ▸ hw0'.1) hw1'.1
      have k1I := c'.kerU 0 (Nat.zero_le _) u₁ u₂ hw1'.1 hwI'.1
      have kI0 := c'.kerU 0 (Nat.zero_le _) u₂ 0 hwI'.1 (hw_zero ▸ hw0'.1)
      rw [hχ0, hw1'.2] at k01
      rw [hw1'.2, hwI'.2] at k1I
      rw [hwI'.2, hχ0] at kI0
      set a₁ := ⟪T.u 0 (c.χ 0), T.u 0 (c.χ 1)⟫_ℂ
      set a₂ := ⟪T.u 0 (c.χ 1), T.u 0 (c.χ I)⟫_ℂ
      set a₃ := ⟪T.u 0 (c.χ I), T.u 0 (c.χ 0)⟫_ℂ
      set b₁ := conj (c'.gauge 0) * c'.gauge u₁ * c'.rot u₁ ^ 0 * LaughlinGap.planarU 0 0 u₁
      set b₂ := conj (c'.gauge u₁) * c'.gauge u₂ * c'.rot u₂ ^ 0 * LaughlinGap.planarU 0 u₁ u₂
      set b₃ := conj (c'.gauge u₂) * c'.gauge 0 * c'.rot 0 ^ 0 * LaughlinGap.planarU 0 u₂ 0
      have hb_eq : b₁ * b₂ * b₃ =
          LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ * LaughlinGap.planarU 0 u₂ 0 := by
        have g0 : conj (c'.gauge 0) * c'.gauge 0 = 1 := by rw [Complex.conj_mul', c'.gauge_norm]; simp
        have g1 : conj (c'.gauge u₁) * c'.gauge u₁ = 1 := by rw [Complex.conj_mul', c'.gauge_norm]; simp
        have g2 : conj (c'.gauge u₂) * c'.gauge u₂ = 1 := by rw [Complex.conj_mul', c'.gauge_norm]; simp
        simp only [b₁, b₂, b₃, pow_zero, mul_one]
        calc conj (c'.gauge 0) * c'.gauge u₁ * LaughlinGap.planarU 0 0 u₁ *
              (conj (c'.gauge u₁) * c'.gauge u₂ * LaughlinGap.planarU 0 u₁ u₂) *
              (conj (c'.gauge u₂) * c'.gauge 0 * LaughlinGap.planarU 0 u₂ 0)
            = (conj (c'.gauge 0) * c'.gauge 0) * (conj (c'.gauge u₁) * c'.gauge u₁) *
              (conj (c'.gauge u₂) * c'.gauge u₂) *
              (LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ * LaughlinGap.planarU 0 u₂ 0) := by ring
          _ = _ := by rw [g0, g1, g2]; ring
      have hb_le : ∀ x y : ℂ, ‖LaughlinGap.planarU 0 x y‖ ≤ 1 := fun x y => by
        rw [LaughlinGap.norm_planarU]; simp only [pow_zero, mul_one, Nat.factorial_zero,
          Nat.cast_one, Real.sqrt_one, div_one, Real.exp_le_one_iff]
        nlinarith [sq_nonneg ‖x - y‖]
      have nb1 : ‖b₁‖ ≤ 1 := by
        simp only [b₁, norm_mul, RCLike.norm_conj, c'.gauge_norm, pow_zero, mul_one, one_mul]
        exact hb_le 0 u₁
      have nb2 : ‖b₂‖ ≤ 1 := by
        simp only [b₂, norm_mul, RCLike.norm_conj, c'.gauge_norm, pow_zero, mul_one, one_mul]
        exact hb_le u₁ u₂
      have nb3 : ‖b₃‖ ≤ 1 := by
        simp only [b₃, norm_mul, RCLike.norm_conj, c'.gauge_norm, pow_zero, mul_one, one_mul]
        exact hb_le u₂ 0
      have na1 : ‖a₁‖ ≤ 1 + η' := by
        have := norm_sub_norm_le a₁ b₁; linarith
      have na2 : ‖a₂‖ ≤ 1 + η' := by
        have := norm_sub_norm_le a₂ b₂; linarith
      have hη'_le1 : η' ≤ 1 / 4 := by
        have : η₀ ≤ 1 / 1000 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      rw [← hb_eq]
      have e : a₁ * a₂ * a₃ - b₁ * b₂ * b₃ =
          (a₁ - b₁) * b₂ * b₃ + a₁ * (a₂ - b₂) * b₃ + a₁ * a₂ * (a₃ - b₃) := by ring
      rw [e]
      have hsq_η' : (1 + η') * (1 + η') ≤ 2 := by nlinarith
      calc _ ≤ ‖(a₁ - b₁) * b₂ * b₃‖ + ‖a₁ * (a₂ - b₂) * b₃‖ + ‖a₁ * a₂ * (a₃ - b₃)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ η' * 1 * 1 + (1 + η') * η' * 1 + (1 + η') * (1 + η') * η' := by
            simp only [norm_mul]
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul (mul_le_mul k01 nb2 (norm_nonneg _) hη'_nn) nb3 (norm_nonneg _) (by positivity)
            · exact mul_le_mul (mul_le_mul na1 k1I (norm_nonneg _) (by positivity)) nb3 (norm_nonneg _) (by positivity)
            · exact mul_le_mul (mul_le_mul na1 na2 (norm_nonneg _) (by positivity)) kI0 (norm_nonneg _) (by positivity)
        _ ≤ 6 * η' := by nlinarith
    -- Evaluate the imaginary parts of the two planar 3-point products!
    have him_c : (LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0).im =
        -Real.exp (-2) * Real.sin 1 := by
      have heq : LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0 =
          exp ((-2 : ℂ) - I) := by
        simp only [LaughlinGap.planarU, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
          Real.sqrt_one, Complex.ofReal_one, div_one, ← Complex.exp_add]
        congr 1
        simp only [norm_zero, norm_one, Complex.norm_I, Complex.conj_I, map_zero, zero_mul,
          mul_zero, Complex.ofReal_zero, Complex.ofReal_one]
        ring
      rw [heq, Complex.exp_im]
      simp [Real.sin_neg]
    have him_c' : 0 < (LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ *
        LaughlinGap.planarU 0 u₂ 0).im := by
      have heq : LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ * LaughlinGap.planarU 0 u₂ 0 =
          exp (u₁ * conj u₂ - ((‖u₁‖ : ℂ) ^ 2 + (‖u₂‖ : ℂ) ^ 2)) := by
        simp only [LaughlinGap.planarU, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
          Real.sqrt_one, Complex.ofReal_one, div_one, ← Complex.exp_add]
        congr 1
        simp only [norm_zero, map_zero, zero_mul, mul_zero, Complex.ofReal_zero]
        ring
      rw [heq, Complex.exp_im]
      have him_eq : (u₁ * conj u₂ - ((‖u₁‖ : ℂ) ^ 2 + (‖u₂‖ : ℂ) ^ 2)).im = (u₁ * conj u₂).im := by
        simp [← Complex.ofReal_pow]
      rw [him_eq]
      exact mul_pos (Real.exp_pos _) hsin_pos
    have hdiff_im : |(LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ *
          LaughlinGap.planarU 0 u₂ 0).im -
        (LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0).im| ≤
        6 * (η + η') := by
      have hsub := norm_sub_le
        (⟪T.u 0 (c.χ 0), T.u 0 (c.χ 1)⟫_ℂ * ⟪T.u 0 (c.χ 1), T.u 0 (c.χ I)⟫_ℂ *
          ⟪T.u 0 (c.χ I), T.u 0 (c.χ 0)⟫_ℂ -
          LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0)
        (⟪T.u 0 (c.χ 0), T.u 0 (c.χ 1)⟫_ℂ * ⟪T.u 0 (c.χ 1), T.u 0 (c.χ I)⟫_ℂ *
          ⟪T.u 0 (c.χ I), T.u 0 (c.χ 0)⟫_ℂ -
          LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ * LaughlinGap.planarU 0 u₂ 0)
      have hnorm : ‖LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ * LaughlinGap.planarU 0 u₂ 0 -
          LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0‖ ≤
          6 * (η + η') := by
        have e : LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ * LaughlinGap.planarU 0 u₂ 0 -
            LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0 =
            (⟪T.u 0 (c.χ 0), T.u 0 (c.χ 1)⟫_ℂ * ⟪T.u 0 (c.χ 1), T.u 0 (c.χ I)⟫_ℂ *
              ⟪T.u 0 (c.χ I), T.u 0 (c.χ 0)⟫_ℂ -
              LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0) -
            (⟪T.u 0 (c.χ 0), T.u 0 (c.χ 1)⟫_ℂ * ⟪T.u 0 (c.χ 1), T.u 0 (c.χ I)⟫_ℂ *
              ⟪T.u 0 (c.χ I), T.u 0 (c.χ 0)⟫_ℂ -
              LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ * LaughlinGap.planarU 0 u₂ 0) := by ring
        rw [e]; linarith
      have him_le : |(LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ *
            LaughlinGap.planarU 0 u₂ 0).im -
          (LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0).im| ≤
          ‖LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ * LaughlinGap.planarU 0 u₂ 0 -
            LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm
          (LaughlinGap.planarU 0 0 u₁ * LaughlinGap.planarU 0 u₁ u₂ * LaughlinGap.planarU 0 u₂ 0 -
            LaughlinGap.planarU 0 0 1 * LaughlinGap.planarU 0 1 I * LaughlinGap.planarU 0 I 0)
      exact him_le.trans hnorm
    -- Lower bound Real.exp (-2) * Real.sin 1 ≥ 1 / 20
    have hsin1 : 1 / 2 ≤ Real.sin 1 := by
      have h1 : Real.pi / 6 ≤ 1 := by linarith [Real.pi_lt_four]
      have h2 : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h1
    have hexp2 : 1 / 10 ≤ Real.exp (-2) := by
      rw [Real.exp_neg, ← one_div, one_div_le_one_div (by norm_num) (Real.exp_pos 2)]
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, h2, Real.exp_pos 1]
    have hsmall : 6 * (η + η') < 1 / 20 := by
      have : η₀ ≤ 1 / 1000 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    rw [him_c] at hdiff_im
    have hle_im := (abs_le.1 hdiff_im).2
    nlinarith only [him_c', hsin1, hexp2, hsmall, hle_im]
  -- Now deduce ‖u₂ - I * u₁‖ ≤ 6 * δd and ‖w z - v₁ * z‖ ≤ 12 * (R₀ + 2) * δd
  have hu1_pos : 1 / 2 ≤ ‖u₁‖ := by
    have a1 := (abs_le.1 hu₁_sq).1
    nlinarith only [a1, hδd_small, norm_nonneg u₁]
  have hu1_le : ‖u₁‖ ≤ 2 := by
    have a2 := (abs_le.1 hu₁_sq).2
    nlinarith only [a2, hδd_small, norm_nonneg u₁]
  have hu2_le : ‖u₂‖ ≤ 2 := by
    have a2 := (abs_le.1 hu₂_sq).2
    nlinarith only [a2, hδd_small, norm_nonneg u₂]
  have hu12_im_close : |(u₁ * conj u₂).im + 1| ≤ 3 * δd := by
    have hsq : (u₁ * conj u₂).re ^ 2 + (u₁ * conj u₂).im ^ 2 = ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 := by
      have h1 := Complex.normSq_eq_norm_sq (u₁ * conj u₂)
      rw [Complex.normSq_apply, norm_mul, RCLike.norm_conj, mul_pow] at h1
      linarith
    have hre_sq : (u₁ * conj u₂).re ^ 2 ≤ 9 / 4 * δd ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hu12_re 2
      rw [sq_abs] at h1
      linarith
    have hprod_lo : 1 - 2 * δd ≤ ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 := by
      have a1 := (abs_le.1 hu₁_sq).1
      have a2 := (abs_le.1 hu₂_sq).1
      nlinarith only [a1, a2, hδd_nn, hδd_small]
    have hprod_hi : ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 ≤ 1 + 3 * δd := by
      have a1 := (abs_le.1 hu₁_sq).2
      have a2 := (abs_le.1 hu₂_sq).2
      nlinarith only [a1, a2, hδd_nn, hδd_small]
    have him_sq_lo : 1 - 3 * δd ≤ (u₁ * conj u₂).im ^ 2 := by
      nlinarith only [hsq, hre_sq, hprod_lo, hδd_nn, hδd_small]
    have him_sq_hi : (u₁ * conj u₂).im ^ 2 ≤ 1 + 3 * δd := by
      nlinarith only [hsq, hprod_hi, sq_nonneg (u₁ * conj u₂).re]
    rw [abs_le]
    constructor <;> nlinarith only [him_sq_lo, him_sq_hi, hu12_im_neg, hδd_nn, hδd_small]
  have hu12_close : ‖u₁ * conj u₂ + I‖ ≤ 5 * δd := by
    have h1 : ‖u₁ * conj u₂ + I‖ ≤ |(u₁ * conj u₂ + I).re| + |(u₁ * conj u₂ + I).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im] at h1
    linarith
  have hu2_close : ‖u₂ - I * u₁‖ ≤ 12 * δd := by
    have h1 : u₁ * conj (u₂ - I * u₁) = (u₁ * conj u₂ + I) + ((‖u₁‖ ^ 2 - 1 : ℝ) : ℂ) * I := by
      simp only [map_sub, map_mul, Complex.conj_I]
      have hsq : u₁ * conj u₁ = ((‖u₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast at hsq ⊢
      linear_combination I * hsq
    have h2 : ‖u₁‖ * ‖u₂ - I * u₁‖ ≤ 6 * δd := by
      rw [← RCLike.norm_conj (u₂ - I * u₁), ← norm_mul, h1]
      calc _ ≤ ‖u₁ * conj u₂ + I‖ + ‖((‖u₁‖ ^ 2 - 1 : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ ≤ 5 * δd + δd := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add hu12_close hu₁_sq
        _ = 6 * δd := by ring
    nlinarith only [h2, hu1_pos, norm_nonneg (u₂ - I * u₁)]
  set v₁ : ℂ := u₁ / (‖u₁‖ : ℂ) with hv₁_def
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [hv₁_def, norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]
  have hu1_v1 : ‖u₁ - v₁‖ ≤ δd := by
    have e : u₁ - v₁ = ((‖u₁‖ - 1 : ℝ) : ℂ) * v₁ := by
      have hne : ((‖u₁‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show ‖u₁‖ ≠ 0 by linarith)
      rw [hv₁_def]; push_cast; field_simp [hne]
    rw [e, norm_mul, hv₁_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_le.1 hu₁_sq
    rw [abs_le]
    constructor <;> nlinarith only [h1.1, h1.2, hu1_pos, hδd_nn]
  have hw_approx : ∀ z : ℂ, ‖z‖ ≤ R₀ + 1 → ‖w z - v₁ * z‖ ≤ 20 * (R₀ + 2) * δd := by
    intro z hz
    have hwz_norm : ‖w z‖ ≤ R₀ + 2 := by
      have h1 := hdist_pres z 0 hz (by simp; linarith)
      rw [hw_zero, sub_zero, sub_zero] at h1
      have h2 := (abs_le.1 h1).2
      have h3 : ‖z‖ ^ 2 ≤ (R₀ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      nlinarith only [h2, h3, hδd_small, hR₀, norm_nonneg (w z)]
    have hre1 : |(w z * conj u₁).re - z.re| ≤ 3 / 2 * δd := by
      have h := hpol z 1 hz h1_le
      simpa [hu₁_def] using h
    have him1 : |(w z * conj u₁).im - z.im| ≤ (3 / 2 + 12 * (R₀ + 2)) * δd := by
      have h := hpol z I hz hI_le
      have hzI : (z * conj I).re = z.im := by simp [Complex.conj_I]
      rw [hzI, ← hu₂_def] at h
      have him_eq : (w z * conj (I * u₁)).re = (w z * conj u₁).im := by
        simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.neg_re, Complex.I_re,
          Complex.neg_im, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.mul_im]
        ring
      have hdiff : |(w z * conj u₂).re - (w z * conj (I * u₁)).re| ≤ 12 * (R₀ + 2) * δd := by
        rw [← Complex.sub_re, ← mul_sub, ← map_sub]
        calc _ ≤ ‖w z * conj (u₂ - I * u₁)‖ := Complex.abs_re_le_norm _
          _ = ‖w z‖ * ‖u₂ - I * u₁‖ := by rw [norm_mul, RCLike.norm_conj]
          _ ≤ (R₀ + 2) * (12 * δd) := mul_le_mul hwz_norm hu2_close (norm_nonneg _) (by linarith)
          _ = 12 * (R₀ + 2) * δd := by ring
      rw [him_eq] at hdiff
      rw [abs_le] at h hdiff ⊢
      constructor <;> linarith only [h.1, h.2, hdiff.1, hdiff.2]
    have hmul_u1 : ‖w z * conj u₁ - z‖ ≤ (3 + 12 * (R₀ + 2)) * δd := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (w z * conj u₁ - z)
      simp only [Complex.sub_re, Complex.sub_im] at h1
      linarith only [h1, hre1, him1]
    have hmul_v1 : ‖w z * conj v₁ - z‖ ≤ 20 * (R₀ + 2) * δd := by
      have e : w z * conj v₁ - z = (w z * conj u₁ - z) + w z * conj (v₁ - u₁) := by
        simp only [map_sub]; ring
      rw [e]
      calc _ ≤ ‖w z * conj u₁ - z‖ + ‖w z * conj (v₁ - u₁)‖ := norm_add_le _ _
        _ ≤ (3 + 12 * (R₀ + 2)) * δd + (R₀ + 2) * δd := by
            rw [norm_mul, RCLike.norm_conj, norm_sub_rev v₁ u₁]
            exact add_le_add hmul_u1 (mul_le_mul hwz_norm hu1_v1 (norm_nonneg _) (by linarith))
        _ ≤ 20 * (R₀ + 2) * δd := by nlinarith only [hR₀, hδd_nn]
    have hvv : v₁ * conj v₁ = 1 := by rw [mul_comm, Complex.conj_mul', hv₁_norm]; simp
    have e2 : w z - v₁ * z = v₁ * (w z * conj v₁ - z) := by linear_combination (w z) * hvv.symm
    rw [e2, norm_mul, hv₁_norm, one_mul]
    exact hmul_v1
  -- 4. Compare c.rot z and v₁ * c'.rot (w z) via Q = ⟪u 0 (χ (z+1)), u 1 (χ z)⟫ * conj ⟪u 0 (χ (z+1)), u 0 (χ z)⟫!
  refine ⟨v₁, hv₁_norm, fun z hz => ?_⟩
  have hwz := hw_prop z (by linarith)
  have hwz1 := hw_prop (z + 1) (by
    have := norm_add_le z 1; rw [norm_one] at this; linarith)
  refine ⟨w z, hwz.1, hwz.2, ?_⟩
  have hzR : ‖z‖ < R := by linarith
  have hz1_le : ‖z + 1‖ ≤ R₀ + 1 := by have := norm_add_le z 1; rw [norm_one] at this; linarith
  have hz1R : ‖z + 1‖ < R := by linarith
  set A₁ := ⟪T.u 0 (c.χ (z + 1)), T.u 1 (c.χ z)⟫_ℂ
  set A₀ := ⟪T.u 0 (c.χ (z + 1)), T.u 0 (c.χ z)⟫_ℂ
  -- In chart c: A₁ * conj A₀ ≈ exp (-1) * c.rot z
  have hQ_c : ‖A₁ * conj A₀ - (Real.exp (-1) : ℂ) * c.rot z‖ ≤ 4 * η := by
    have k1 := c.kerU 1 hN (z + 1) z hz1R hzR
    have k0 := c.kerU 0 (Nat.zero_le _) (z + 1) z hz1R hzR
    set B₁ := conj (c.gauge (z + 1)) * c.gauge z * c.rot z ^ 1 * LaughlinGap.planarU 1 (z + 1) z
    set B₀ := conj (c.gauge (z + 1)) * c.gauge z * c.rot z ^ 0 * LaughlinGap.planarU 0 (z + 1) z
    have hB : B₁ * conj B₀ = (Real.exp (-1) : ℂ) * c.rot z := by
      have g1 : conj (c.gauge (z + 1)) * c.gauge (z + 1) = 1 := by rw [Complex.conj_mul', c.gauge_norm]; simp
      have g2 : conj (c.gauge z) * c.gauge z = 1 := by rw [Complex.conj_mul', c.gauge_norm]; simp
      have hU : LaughlinGap.planarU 1 (z + 1) z * conj (LaughlinGap.planarU 0 (z + 1) z) =
          (Real.exp (-1) : ℂ) := by
        rw [LaughlinGap.Planar.planarU_one, mul_comm (LaughlinGap.planarU 0 _ _), mul_assoc,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, LaughlinGap.norm_planarU]
        simp only [add_sub_cancel_left, norm_one, one_pow, pow_zero, mul_one, Nat.factorial_zero,
          Nat.cast_one, Real.sqrt_one, div_one, ← Real.exp_nat_mul]
        norm_num
      simp only [B₁, B₀, pow_one, pow_zero, mul_one, map_mul, Complex.conj_conj]
      calc conj (c.gauge (z + 1)) * c.gauge z * c.rot z * LaughlinGap.planarU 1 (z + 1) z *
            (c.gauge (z + 1) * conj (c.gauge z) * conj (LaughlinGap.planarU 0 (z + 1) z))
          = (conj (c.gauge (z + 1)) * c.gauge (z + 1)) * (conj (c.gauge z) * c.gauge z) *
            (LaughlinGap.planarU 1 (z + 1) z * conj (LaughlinGap.planarU 0 (z + 1) z)) * c.rot z := by ring
        _ = _ := by rw [g1, g2, hU]; ring
    have nB1 : ‖B₁‖ ≤ 1 := by
      simp only [B₁, norm_mul, RCLike.norm_conj, c.gauge_norm, c.rot_norm, pow_one, mul_one, one_mul,
        LaughlinGap.norm_planarU, add_sub_cancel_left, norm_one, one_pow, Nat.factorial_one,
        Nat.cast_one, Real.sqrt_one, div_one, Real.exp_le_one_iff]
      norm_num
    have nB0 : ‖B₀‖ ≤ 1 := by
      simp only [B₀, norm_mul, RCLike.norm_conj, c.gauge_norm, pow_zero, norm_one, mul_one, one_mul,
        LaughlinGap.norm_planarU, add_sub_cancel_left, norm_one, one_pow, Nat.factorial_zero,
        Nat.cast_one, Real.sqrt_one, div_one, Real.exp_le_one_iff]
      norm_num
    have nA1 : ‖A₁‖ ≤ 1 + η := by have := norm_sub_norm_le A₁ B₁; linarith
    have hη1 : η ≤ 1 / 4 := by
      have : η₀ ≤ 1 / 1000 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    rw [← hB]
    have e : A₁ * conj A₀ - B₁ * conj B₀ = (A₁ - B₁) * conj B₀ + A₁ * conj (A₀ - B₀) := by
      simp only [map_sub]; ring
    rw [e]
    calc _ ≤ ‖(A₁ - B₁) * conj B₀‖ + ‖A₁ * conj (A₀ - B₀)‖ := norm_add_le _ _
      _ ≤ η * 1 + (1 + η) * η := by
          rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
          exact add_le_add
            (mul_le_mul k1 nB0 (norm_nonneg _) hη_nn)
            (mul_le_mul nA1 k0 (norm_nonneg _) (by positivity))
      _ ≤ 4 * η := by nlinarith only [hη_nn, hη1]
  -- In chart c': A₁ * conj A₀ ≈ exp (-‖w(z+1) - w z‖^2) * (w(z+1) - w z) * c'.rot (w z)
  have hQ_c' : ‖A₁ * conj A₀ - (Real.exp (-1) : ℂ) * (v₁ * c'.rot (w z))‖ ≤
      4 * η' + (40 * (R₀ + 2) + 4) * δd := by
    have k1 := c'.kerU 1 le_rfl (w (z + 1)) (w z) hwz1.1 hwz.1
    have k0 := c'.kerU 0 (Nat.zero_le _) (w (z + 1)) (w z) hwz1.1 hwz.1
    rw [hwz1.2, hwz.2] at k1 k0
    set d_w : ℂ := w (z + 1) - w z with hdw_def
    set B₁ := conj (c'.gauge (w (z + 1))) * c'.gauge (w z) * c'.rot (w z) ^ 1 *
      LaughlinGap.planarU 1 (w (z + 1)) (w z)
    set B₀ := conj (c'.gauge (w (z + 1))) * c'.gauge (w z) * c'.rot (w z) ^ 0 *
      LaughlinGap.planarU 0 (w (z + 1)) (w z)
    have hB : B₁ * conj B₀ = (Real.exp (-‖d_w‖ ^ 2) : ℂ) * (d_w * c'.rot (w z)) := by
      have g1 : conj (c'.gauge (w (z + 1))) * c'.gauge (w (z + 1)) = 1 := by
        rw [Complex.conj_mul', c'.gauge_norm]; simp
      have g2 : conj (c'.gauge (w z)) * c'.gauge (w z) = 1 := by
        rw [Complex.conj_mul', c'.gauge_norm]; simp
      have hU : LaughlinGap.planarU 1 (w (z + 1)) (w z) *
          conj (LaughlinGap.planarU 0 (w (z + 1)) (w z)) = (Real.exp (-‖d_w‖ ^ 2) : ℂ) * d_w := by
        rw [LaughlinGap.Planar.planarU_one, mul_comm (LaughlinGap.planarU 0 _ _), mul_assoc,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, LaughlinGap.norm_planarU]
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one,
          ← Real.exp_nat_mul]
        rw [show (2 : ℕ) * (-‖w (z + 1) - w z‖ ^ 2 / 2) = -‖d_w‖ ^ 2 by push_cast; ring]
        ring
      simp only [B₁, B₀, pow_one, pow_zero, mul_one, map_mul, Complex.conj_conj]
      calc conj (c'.gauge (w (z + 1))) * c'.gauge (w z) * c'.rot (w z) *
              LaughlinGap.planarU 1 (w (z + 1)) (w z) *
            (c'.gauge (w (z + 1)) * conj (c'.gauge (w z)) *
              conj (LaughlinGap.planarU 0 (w (z + 1)) (w z)))
          = (conj (c'.gauge (w (z + 1))) * c'.gauge (w (z + 1))) *
            (conj (c'.gauge (w z)) * c'.gauge (w z)) *
            (LaughlinGap.planarU 1 (w (z + 1)) (w z) *
              conj (LaughlinGap.planarU 0 (w (z + 1)) (w z))) * c'.rot (w z) := by ring
        _ = _ := by rw [g1, g2, hU]; ring
    have hdw_sq : |‖d_w‖ ^ 2 - 1| ≤ δd := by
      have h := hdist_pres (z + 1) z hz1_le (by linarith)
      simpa [hdw_def] using h
    have hdw_le2 : ‖d_w‖ ≤ 2 := by
      have a2 := (abs_le.1 hdw_sq).2
      nlinarith only [a2, hδd_small, norm_nonneg d_w]
    have hdw_v1 : ‖d_w - v₁‖ ≤ 40 * (R₀ + 2) * δd := by
      have e : d_w - v₁ = (w (z + 1) - v₁ * (z + 1)) - (w z - v₁ * z) := by rw [hdw_def]; ring
      rw [e]
      calc _ ≤ ‖w (z + 1) - v₁ * (z + 1)‖ + ‖w z - v₁ * z‖ := norm_sub_le _ _
        _ ≤ 20 * (R₀ + 2) * δd + 20 * (R₀ + 2) * δd :=
            add_le_add (hw_approx (z + 1) hz1_le) (hw_approx z (by linarith))
        _ = 40 * (R₀ + 2) * δd := by ring
    have nB1 : ‖B₁‖ ≤ 2 := by
      simp only [B₁, norm_mul, RCLike.norm_conj, c'.gauge_norm, c'.rot_norm, pow_one, mul_one,
        one_mul, LaughlinGap.norm_planarU, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, div_one]
      have hexp1 : Real.exp (-‖d_w‖ ^ 2 / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith only [sq_nonneg ‖d_w‖]
      calc Real.exp (-‖d_w‖ ^ 2 / 2) * ‖d_w‖ ≤ 1 * 2 := mul_le_mul hexp1 hdw_le2 (norm_nonneg _) zero_le_one
        _ = 2 := one_mul 2
    have nB0 : ‖B₀‖ ≤ 1 := by
      simp only [B₀, norm_mul, RCLike.norm_conj, c'.gauge_norm, pow_zero, norm_one, mul_one,
        one_mul, LaughlinGap.norm_planarU, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one,
        Real.exp_le_one_iff]
      nlinarith only [sq_nonneg ‖d_w‖]
    have nA1 : ‖A₁‖ ≤ 2 + η' := by have := norm_sub_norm_le A₁ B₁; linarith only [this, k1, nB1]
    have hη'1 : η' ≤ 1 / 4 := by
      have : η₀ ≤ 1 / 1000 := (min_le_left _ _).trans (min_le_right _ _)
      linarith only [hη', this]
    have hstep1 : ‖A₁ * conj A₀ - B₁ * conj B₀‖ ≤ 4 * η' := by
      have e : A₁ * conj A₀ - B₁ * conj B₀ = (A₁ - B₁) * conj B₀ + A₁ * conj (A₀ - B₀) := by
        simp only [map_sub]; ring
      rw [e]
      calc _ ≤ ‖(A₁ - B₁) * conj B₀‖ + ‖A₁ * conj (A₀ - B₀)‖ := norm_add_le _ _
        _ ≤ η' * 1 + (2 + η') * η' := by
            rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
            exact add_le_add
              (mul_le_mul k1 nB0 (norm_nonneg _) hη'_nn)
              (mul_le_mul nA1 k0 (norm_nonneg _) (by positivity))
        _ ≤ 4 * η' := by nlinarith only [hη'_nn, hη'1]
    have hexp_diff : |Real.exp (-‖d_w‖ ^ 2) - Real.exp (-1)| ≤ 2 * δd := by
      -- For x, y ≤ 0, |e^x - e^y| ≤ |x - y|!
      have h1 : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 → |Real.exp a - Real.exp b| ≤ |a - b| := by
        intro a b ha hb
        rcases le_total a b with hab | hba
        · rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 hab)), abs_of_nonpos (sub_nonpos.2 hab),
            neg_sub, neg_sub]
          have h := Real.add_one_le_exp (a - b)
          have h2 : Real.exp b * (a - b + 1) ≤ Real.exp a := by
            have := mul_le_mul_of_nonneg_left h (Real.exp_pos b).le
            rwa [← Real.exp_add, add_sub_cancel] at this
          have hb1 : Real.exp b ≤ 1 := Real.exp_le_one_iff.2 hb
          nlinarith only [h2, hb1, hab]
        · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hba)), abs_of_nonneg (sub_nonneg.2 hba)]
          have h := Real.add_one_le_exp (b - a)
          have h2 : Real.exp a * (b - a + 1) ≤ Real.exp b := by
            have := mul_le_mul_of_nonneg_left h (Real.exp_pos a).le
            rwa [← Real.exp_add, add_sub_cancel] at this
          have ha1 : Real.exp a ≤ 1 := Real.exp_le_one_iff.2 ha
          nlinarith only [h2, ha1, hba]
      have h2 := h1 (-‖d_w‖ ^ 2) (-1) (by nlinarith only [sq_nonneg ‖d_w‖]) (by norm_num)
      rw [show -‖d_w‖ ^ 2 - -1 = -(‖d_w‖ ^ 2 - 1) by ring, abs_neg] at h2
      linarith only [h2, hdw_sq, hδd_nn]
    have hstep2 : ‖B₁ * conj B₀ - (Real.exp (-1) : ℂ) * (v₁ * c'.rot (w z))‖ ≤
        (40 * (R₀ + 2) + 4) * δd := by
      rw [hB]
      have e : (Real.exp (-‖d_w‖ ^ 2) : ℂ) * (d_w * c'.rot (w z)) -
          (Real.exp (-1) : ℂ) * (v₁ * c'.rot (w z)) =
          (((Real.exp (-‖d_w‖ ^ 2) - Real.exp (-1) : ℝ) : ℂ) * d_w +
            (Real.exp (-1) : ℂ) * (d_w - v₁)) * c'.rot (w z) := by
        push_cast; ring
      rw [e, norm_mul, c'.rot_norm, mul_one]
      have hexp1 : ‖(Real.exp (-1) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        norm_num
      calc _ ≤ ‖((Real.exp (-‖d_w‖ ^ 2) - Real.exp (-1) : ℝ) : ℂ) * d_w‖ +
              ‖(Real.exp (-1) : ℂ) * (d_w - v₁)‖ := norm_add_le _ _
        _ ≤ 2 * δd * 2 + 1 * (40 * (R₀ + 2) * δd) := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add
              (mul_le_mul hexp_diff hdw_le2 (norm_nonneg _) (by positivity))
              (mul_le_mul hexp1 hdw_v1 (norm_nonneg _) zero_le_one)
        _ = (40 * (R₀ + 2) + 4) * δd := by ring
    calc ‖A₁ * conj A₀ - (Real.exp (-1) : ℂ) * (v₁ * c'.rot (w z))‖
        = ‖(A₁ * conj A₀ - B₁ * conj B₀) +
            (B₁ * conj B₀ - (Real.exp (-1) : ℂ) * (v₁ * c'.rot (w z)))‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hstep1 hstep2)
  -- Combine hQ_c and hQ_c' and multiply by exp 1!
  have hcomb : ‖(Real.exp (-1) : ℂ) * (c.rot z - v₁ * c'.rot (w z))‖ ≤
      4 * (η + η') + (40 * (R₀ + 2) + 4) * δd := by
    have e : (Real.exp (-1) : ℂ) * (c.rot z - v₁ * c'.rot (w z)) =
        (A₁ * conj A₀ - (Real.exp (-1) : ℂ) * (v₁ * c'.rot (w z))) -
          (A₁ * conj A₀ - (Real.exp (-1) : ℂ) * c.rot z) := by ring
    rw [e]
    calc _ ≤ ‖A₁ * conj A₀ - (Real.exp (-1) : ℂ) * (v₁ * c'.rot (w z))‖ +
            ‖A₁ * conj A₀ - (Real.exp (-1) : ℂ) * c.rot z‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hcomb
  have hfinal := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos 1).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hfinal
  refine hfinal.trans ?_
  have hη_bound : η + η' ≤ 2 * η₀ := by linarith
  have hδd_bound : δd ≤ (8 / m₀) * η₀ := by
    rw [hδd_def]
    calc (4 / m₀) * (η + η') ≤ (4 / m₀) * (2 * η₀) := mul_le_mul_of_nonneg_left hη_bound (by positivity)
      _ = (8 / m₀) * η₀ := by ring
  have hη₀_eps : η₀ ≤ ε / K_rot := (min_le_right _ _).trans (min_le_left _ _)
  have hbound : 4 * (η + η') + (40 * (R₀ + 2) + 4) * δd ≤
      (8 + 320 * (R₀ + 2) / m₀ + 100 / m₀) * η₀ := by
    have h1 : (40 * (R₀ + 2) + 4) * δd ≤ (40 * (R₀ + 2) + 4) * ((8 / m₀) * η₀) :=
      mul_le_mul_of_nonneg_left hδd_bound (by positivity)
    have h2 : (40 * (R₀ + 2) + 4) * ((8 / m₀) * η₀) =
        (320 * (R₀ + 2) / m₀ + 32 / m₀) * η₀ := by ring
    have h3 : 32 / m₀ * η₀ ≤ 100 / m₀ * η₀ := by
      have : 0 ≤ η₀ / m₀ := by positivity
      calc 32 / m₀ * η₀ = 32 * (η₀ / m₀) := by ring
        _ ≤ 100 * (η₀ / m₀) := by linarith only [this]
        _ = 100 / m₀ * η₀ := by ring
    have h4 : (320 * (R₀ + 2) / m₀ + 32 / m₀) * η₀ ≤ (320 * (R₀ + 2) / m₀ + 100 / m₀) * η₀ := by
      linarith only [h3]
    linarith only [hη_bound, h1, h2, h4]
  have hK_mul : Real.exp 1 * ((8 + 320 * (R₀ + 2) / m₀ + 100 / m₀) * η₀) = K_rot * η₀ := by
    rw [hK_def]; ring
  calc Real.exp 1 * (4 * (η + η') + (40 * (R₀ + 2) + 4) * δd)
      ≤ Real.exp 1 * ((8 + 320 * (R₀ + 2) / m₀ + 100 / m₀) * η₀) :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos 1).le
    _ = K_rot * η₀ := hK_mul
    _ ≤ K_rot * (ε / K_rot) := mul_le_mul_of_nonneg_left hη₀_eps hK_pos.le
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-! ## Part D: Explicit `P_p`, `G_k`, `M_k`, Schur Test, and Lemma 4 (`lem:swap`) -/

section SwapOperators

variable {A : ℝ}

/-- The local relative-level-`k` pair vector `ϕ_k(x) ∈ U ⊗ U`. -/
def phiVec (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (D : LaughlinSurface.JetData S R δ)
    (hR : 1 < R) (k : ℕ) (x : S.X) : TensorUU S.U :=
  ∑ i ∈ range (k + 1), (swapCoeff k i : ℂ) • tensorUU (D.u hR.le i x) (D.u hR.le (k - i) x)

lemma inner_phiVec (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (D : LaughlinSurface.JetData S R δ)
    (hR : 1 < R) (k : ℕ) (x y : S.X) :
    ⟪phiVec S D hR k x, phiVec S D hR k y⟫_ℂ =
      ∑ i ∈ range (k + 1), ∑ i' ∈ range (k + 1),
        ((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
          ⟪D.u hR.le i x, D.u hR.le i' y⟫_ℂ *
          ⟪D.u hR.le (k - i) x, D.u hR.le (k - i') y⟫_ℂ := by
  unfold phiVec
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_tensorUU]
  push_cast; ring

lemma phiVec_bddSM (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (D : LaughlinSurface.JetData S R δ)
    (hR : 1 < R) (k : ℕ) : LaughlinGap.BddSM (phiVec S D hR k) := by
  unfold phiVec
  refine LaughlinGap.BddSM.sum _ fun i _ => LaughlinGap.BddSM.const_smul ?_ _
  -- tensorUU (D.u i x) (D.u (k - i) x) is BddSM
  set u := stdOrthonormalBasis ℂ S.U
  have hcoord : ∀ ij : Fin (Module.finrank ℂ S.U) × Fin (Module.finrank ℂ S.U),
      LaughlinGap.BddSM fun x => ⟪u ij.1, D.u hR.le i x⟫_ℂ * ⟪u ij.2, D.u hR.le (k - i) x⟫_ℂ :=
    fun ij =>
      ((LaughlinGap.BddSM.const (u ij.1)).inner ⟨D.u_meas hR.le i, D.u_bdd hR i⟩).mul
        ((LaughlinGap.BddSM.const (u ij.2)).inner ⟨D.u_meas hR.le (k - i), D.u_bdd hR (k - i)⟩)
  have heq : (fun x => tensorUU (D.u hR.le i x) (D.u hR.le (k - i) x)) =
      fun x => ∑ ij : Fin (Module.finrank ℂ S.U) × Fin (Module.finrank ℂ S.U),
        (⟪u ij.1, D.u hR.le i x⟫_ℂ * ⟪u ij.2, D.u hR.le (k - i) x⟫_ℂ) •
          EuclideanSpace.single ij (1 : ℂ) := by
    funext x
    ext ij
    simp [tensorUU, EuclideanSpace.single, Pi.single_apply, u]
  rw [heq]
  exact LaughlinGap.BddSM.sum Finset.univ fun ij _ =>
    (hcoord ij).map₂ (LaughlinGap.BddSM.const _) continuous_smul norm_smul_le

/-- The chart-localized operator `P_p : S.V →L[ℂ] TensorUU S.U` for a cover point `p ∈ cov.pts`. -/
def swapP (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (D : LaughlinSurface.JetData S R δ)
    (hR : 1 < R) (hδ : δ ≤ 1 / 2) {N Cχ : ℝ} (cov : UniformCover S N Cχ)
    (k : ℕ) (p : S.X) : S.V →L[ℂ] TensorUU S.U :=
  let μ : Measure S.X := ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area
  haveI : IsFiniteMeasure μ := LaughlinSurface.JetData.isFiniteMeasure_area S _
  LinearMap.toContinuousLinearMap
    { toFun := fun w =>
        (2 : ℂ) • ∫ x,
          ((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
            ⟪D.v hR.le hδ 0 x, w⟫_ℂ) • phiVec S D hR k x ∂μ
      map_add' := fun w₁ w₂ => by
        have hv : LaughlinGap.BddSM (D.v hR.le hδ 0) := ⟨D.v_meas hR.le hδ 0, D.v_bdd hR hδ 0⟩
        have hχ : LaughlinGap.BddSM fun x => (cov.χ p x : ℂ) :=
          ⟨(Complex.continuous_ofReal.measurable.comp (cov.χ_meas p)).stronglyMeasurable, 1, fun x => by
            rw [Complex.norm_real, Real.norm_of_nonneg (cov.χ_nonneg p x)]; exact cov.χ_le_one p x⟩
        have hθ : LaughlinGap.BddSM fun x => rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) := by
          have hrot_m : Measurable (rotPow k) := by
            unfold rotPow; split_ifs
            · exact Complex.continuous_conj.measurable
            · exact (continuous_pow (k - 1)).measurable
          exact ⟨(hrot_m.comp (measurable_chartDir S hR.le D (S.geom.ch_hol (cov.k p)))).stronglyMeasurable,
            1, fun x => (norm_rotPow k (norm_chartDir S D _ x)).le⟩
        have hi : ∀ w : S.V, Integrable (fun x =>
            ((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
              ⟪D.v hR.le hδ 0 x, w⟫_ℂ) • phiVec S D hR k x) μ := fun w =>
          (((hχ.mul hθ).mul (hv.inner (LaughlinGap.BddSM.const w))).map₂
            (phiVec_bddSM S D hR k) continuous_smul norm_smul_le).integrable μ
        simp_rw [inner_add_right, mul_add, add_smul]
        rw [integral_add (hi w₁) (hi w₂), smul_add]
      map_smul' := fun c w => by
        simp only [RingHom.id_apply, inner_smul_right]
        have h1 : ∀ x, ((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
            (c * ⟪D.v hR.le hδ 0 x, w⟫_ℂ)) • phiVec S D hR k x =
            c • (((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
              ⟪D.v hR.le hδ 0 x, w⟫_ℂ) • phiVec S D hR k x) := fun x => by
          rw [smul_smul]; congr 1; ring
        simp_rw [h1, integral_smul, smul_comm (2 : ℂ) c] }

/-- The operator `G_k = ∑_{p ∈ cov.pts} P_p^* P_p` on `S.V`. -/
def swapG (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (D : LaughlinSurface.JetData S R δ)
    (hR : 1 < R) (hδ : δ ≤ 1 / 2) {N Cχ : ℝ} (cov : UniformCover S N Cχ) (k : ℕ) :
    S.V →L[ℂ] S.V :=
  ∑ p ∈ cov.pts, (ContinuousLinearMap.adjoint (swapP S D hR hδ cov k p)).comp
    (swapP S D hR hδ cov k p)

/-- The operator `M_k = ∑_{p ∈ cov.pts} (P_p ⊗ I)^* S_{23} (P_p ⊗ I)` on `TensorVU S.V S.U`. -/
def swapM (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (D : LaughlinSurface.JetData S R δ)
    (hR : 1 < R) (hδ : δ ≤ 1 / 2) {N Cχ : ℝ} (cov : UniformCover S N Cχ) (k : ℕ) :
    TensorVU S.V S.U →L[ℂ] TensorVU S.V S.U :=
  ∑ p ∈ cov.pts, singleSwapOp (swapP S D hR hδ cov k p)

/-- **Positivity of `E2 (swapG) - E3 (swapM)`:** direct sum of `single_swap_car_positivity`. -/
theorem swap_positivity (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2)
    {N Cχ : ℝ} (cov : UniformCover S N Cχ) (k : ℕ) (ψ : S.F) :
    0 ≤ (⟪ψ, S.E2 (swapG S D hR hδ cov k) ψ⟫_ℂ).re -
      (⟪ψ, S.E3 (swapM S D hR hδ cov k) ψ⟫_ℂ).re := by
  have hE2_sum : S.E2 (swapG S D hR hδ cov k) =
      ∑ p ∈ cov.pts, S.E2 ((ContinuousLinearMap.adjoint (swapP S D hR hδ cov k p)).comp
        (swapP S D hR hδ cov k p)) := by
    unfold swapG LaughlinSurface.SurfaceModel.E2 liftE2
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Finset.sum_smul]
    trans ∑ a, ∑ p ∈ cov.pts, ∑ b,
        ⟪stdOrthonormalBasis ℂ S.V a,
          ((ContinuousLinearMap.adjoint (swapP S D hR hδ cov k p)).comp
            (swapP S D hR hδ cov k p)) (stdOrthonormalBasis ℂ S.V b)⟫_ℂ •
          (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (stdOrthonormalBasis ℂ S.V a)) *
            LaughlinGap.pairAnn S.car S.T (stdOrthonormalBasis ℂ S.V b))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · exact Finset.sum_comm
  have hE3_sum' : (⟪ψ, S.E3 (swapM S D hR hδ cov k) ψ⟫_ℂ).re =
      ∑ p ∈ cov.pts, (⟪ψ, S.E3 (singleSwapOp (swapP S D hR hδ cov k p)) ψ⟫_ℂ).re := by
    unfold swapM LaughlinSurface.SurfaceModel.E3 liftE3
    simp only [FunLike.coe_sum, ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply,
      inner_sum, inner_smul_right, Complex.re_sum, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
    simp_rw [Finset.sum_mul, Complex.re_sum]
    -- pull ∑ p ∈ cov.pts out through 4 finite sums
    trans ∑ a, ∑ r, ∑ b, ∑ p ∈ cov.pts, ∑ s,
        (⟪basisVU (V := S.V) (U := S.U) a r,
          singleSwapOp (swapP S D hR hδ cov k p) (basisVU (V := S.V) (U := S.U) b s)⟫_ℂ *
          ⟪S.car.a (stdOrthonormalBasis ℂ S.U r) (LaughlinGap.pairAnn S.car S.T (stdOrthonormalBasis ℂ S.V a) ψ),
            S.car.a (stdOrthonormalBasis ℂ S.U s) (LaughlinGap.pairAnn S.car S.T (stdOrthonormalBasis ℂ S.V b) ψ)⟫_ℂ).re
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    · trans ∑ a, ∑ r, ∑ p ∈ cov.pts, ∑ b, ∑ s,
          (⟪basisVU (V := S.V) (U := S.U) a r,
            singleSwapOp (swapP S D hR hδ cov k p) (basisVU (V := S.V) (U := S.U) b s)⟫_ℂ *
            ⟪S.car.a (stdOrthonormalBasis ℂ S.U r) (LaughlinGap.pairAnn S.car S.T (stdOrthonormalBasis ℂ S.V a) ψ),
              S.car.a (stdOrthonormalBasis ℂ S.U s) (LaughlinGap.pairAnn S.car S.T (stdOrthonormalBasis ℂ S.V b) ψ)⟫_ℂ).re
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
      · trans ∑ a, ∑ p ∈ cov.pts, ∑ r, ∑ b, ∑ s,
            (⟪basisVU (V := S.V) (U := S.U) a r,
              singleSwapOp (swapP S D hR hδ cov k p) (basisVU (V := S.V) (U := S.U) b s)⟫_ℂ *
              ⟪S.car.a (stdOrthonormalBasis ℂ S.U r) (LaughlinGap.pairAnn S.car S.T (stdOrthonormalBasis ℂ S.V a) ψ),
                S.car.a (stdOrthonormalBasis ℂ S.U s) (LaughlinGap.pairAnn S.car S.T (stdOrthonormalBasis ℂ S.V b) ψ)⟫_ℂ).re
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · exact Finset.sum_comm
  rw [hE2_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum, hE3_sum',
    ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun p _ => single_swap_car_positivity S.car S.T (swapP S D hR hδ cov k p) ψ

/-- Surface Gram kernel of `swapG`:
`K_G(x, y) = phiKer x y * ∑_{i, i' ≤ k} swapCoeff k i * swapCoeff k i' * KU i i' x y * KU (k-i) (k-i') x y`. -/
def swapGKer (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (D : LaughlinSurface.JetData S R δ)
    (hR : 1 < R) {N Cχ : ℝ} (cov : UniformCover S N Cχ) (k : ℕ) (x y : S.X) : ℂ :=
  phiKer S D cov k x y * ⟪phiVec S D hR k x, phiVec S D hR k y⟫_ℂ

/-- Exact integral formula for `⟪w, (swapG - 1) w'⟫_ℂ` in coherent pair vectors. -/
lemma inner_swapG_sub_one (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2)
    {N Cχ : ℝ} (cov : UniformCover S N Cχ) (k : ℕ) (w w' : S.V) :
    ⟪w, (swapG S D hR hδ cov k - 1) w'⟫_ℂ =
      4 * ∫ x, ∫ y, ⟪w, D.v hR.le hδ 0 x⟫_ℂ *
        (swapGKer S D hR cov k x y - ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ) *
        ⟪D.v hR.le hδ 0 y, w'⟫_ℂ
        ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area)
        ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) := by
  set μ : Measure S.X := ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area
  haveI : IsFiniteMeasure μ := LaughlinSurface.JetData.isFiniteMeasure_area S _
  have hv_bm : LaughlinGap.BddSM (D.v hR.le hδ 0) := ⟨D.v_meas hR.le hδ 0, D.v_bdd hR hδ 0⟩
  have h1 : ⟪w, w'⟫_ℂ = 4 * ∫ x, ∫ y, ⟪w, D.v hR.le hδ 0 x⟫_ℂ *
      ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ * ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ ∂μ := by
    have hy : ∀ x : S.X, 2 * ∫ y, ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ *
        ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ = ⟪D.v hR.le hδ 0 x, w'⟫_ℂ := fun x =>
      D.resV hR.le hδ (D.v hR.le hδ 0 x) w'
    have hx : ∫ x, ⟪w, D.v hR.le hδ 0 x⟫_ℂ *
        (2 * ∫ y, ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ * ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ) ∂μ =
        ∫ x, ⟪w, D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, w'⟫_ℂ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hy x])
    have hmul : ∀ x, ∫ y, ⟪w, D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ *
        ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ =
        ⟪w, D.v hR.le hδ 0 x⟫_ℂ * ∫ y, ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ *
          ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ := fun x => by
      simp_rw [mul_assoc]; exact integral_const_mul _ _
    simp_rw [hmul]
    have hres := D.resV hR.le hδ w w'
    have h2 : 4 * ∫ x, ⟪w, D.v hR.le hδ 0 x⟫_ℂ *
        ∫ y, ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ * ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ ∂μ =
        2 * ∫ x, ⟪w, D.v hR.le hδ 0 x⟫_ℂ *
          (2 * ∫ y, ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ * ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ) ∂μ := by
      have heq : ∀ x, ⟪w, D.v hR.le hδ 0 x⟫_ℂ *
          (2 * ∫ y, ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ * ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ) =
          2 * (⟪w, D.v hR.le hδ 0 x⟫_ℂ *
            ∫ y, ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ * ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ) := fun x => by ring
      simp_rw [heq, integral_const_mul]; ring
    rw [h2, hx, hres]
  have h2 : ⟪w, swapG S D hR hδ cov k w'⟫_ℂ =
      4 * ∫ x, ∫ y, ⟪w, D.v hR.le hδ 0 x⟫_ℂ * swapGKer S D hR cov k x y *
        ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ ∂μ := by
    have hterm : ∀ p ∈ cov.pts,
        ⟪swapP S D hR hδ cov k p w, swapP S D hR hδ cov k p w'⟫_ℂ =
        4 * ∫ x, ∫ y,
          ⟪w, D.v hR.le hδ 0 x⟫_ℂ *
            (((cov.χ p x * cov.χ p y : ℝ) : ℂ) *
              conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) x)) *
              rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
              ⟪phiVec S D hR k x, phiVec S D hR k y⟫_ℂ) *
            ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ ∂μ := fun p _ => by
      have hχ : LaughlinGap.BddSM fun x => (cov.χ p x : ℂ) :=
        ⟨(Complex.continuous_ofReal.measurable.comp (cov.χ_meas p)).stronglyMeasurable, 1, fun x => by
          rw [Complex.norm_real, Real.norm_of_nonneg (cov.χ_nonneg p x)]; exact cov.χ_le_one p x⟩
      have hθ : LaughlinGap.BddSM fun x => rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) := by
        have hrot_m : Measurable (rotPow k) := by
          unfold rotPow; split_ifs
          · exact Complex.continuous_conj.measurable
          · exact (continuous_pow (k - 1)).measurable
        exact ⟨(hrot_m.comp (measurable_chartDir S hR.le D (S.geom.ch_hol (cov.k p)))).stronglyMeasurable,
          1, fun x => (norm_rotPow k (norm_chartDir S D _ x)).le⟩
      have hf : ∀ v : S.V, LaughlinGap.BddSM fun x =>
          ((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
            ⟪D.v hR.le hδ 0 x, v⟫_ℂ) • phiVec S D hR k x := fun v =>
        ((hχ.mul hθ).mul (hv_bm.inner (LaughlinGap.BddSM.const v))).map₂
          (phiVec_bddSM S D hR k) continuous_smul norm_smul_le
      unfold swapP
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_smul_left, inner_smul_right, show conj (2 : ℂ) = 2 by rw [← Complex.ofReal_ofNat, Complex.conj_ofReal],
        LaughlinGap.inner_integral_left ((hf w).integrable μ), ← mul_assoc,
        show (2 : ℂ) * (2 : ℂ) = 4 by norm_num]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      change ⟪_, ∫ y, _ ∂μ⟫_ℂ = _
      rw [← integral_inner ((hf w').integrable μ)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [inner_smul_left, inner_smul_right]
      simp only [map_mul, Complex.conj_ofReal, inner_conj_symm]
      push_cast; ring
    have hG_sum : ⟪w, swapG S D hR hδ cov k w'⟫_ℂ =
        ∑ p ∈ cov.pts, ⟪swapP S D hR hδ cov k p w, swapP S D hR hδ cov k p w'⟫_ℂ := by
      unfold swapG
      simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
    rw [hG_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    -- Pull finite sum over p ∈ cov.pts inside ∫ x, ∫ y
    have hbm_p : ∀ p ∈ cov.pts, LaughlinGap.BddSM fun q : S.X × S.X =>
        ⟪w, D.v hR.le hδ 0 q.1⟫_ℂ *
          (((cov.χ p q.1 * cov.χ p q.2 : ℝ) : ℂ) *
            conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) q.1)) *
            rotPow k (chartDir S D (S.geom.ch (cov.k p)) q.2) *
            ⟪phiVec S D hR k q.1, phiVec S D hR k q.2⟫_ℂ) *
          ⟪D.v hR.le hδ 0 q.2, w'⟫_ℂ := fun p _ => by
      have hχ : LaughlinGap.BddSM fun x => (cov.χ p x : ℂ) :=
        ⟨(Complex.continuous_ofReal.measurable.comp (cov.χ_meas p)).stronglyMeasurable, 1, fun x => by
          rw [Complex.norm_real, Real.norm_of_nonneg (cov.χ_nonneg p x)]; exact cov.χ_le_one p x⟩
      have hθ : LaughlinGap.BddSM fun x => rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) := by
        have hrot_m : Measurable (rotPow k) := by
          unfold rotPow; split_ifs
          · exact Complex.continuous_conj.measurable
          · exact (continuous_pow (k - 1)).measurable
        exact ⟨(hrot_m.comp (measurable_chartDir S hR.le D (S.geom.ch_hol (cov.k p)))).stronglyMeasurable,
          1, fun x => (norm_rotPow k (norm_chartDir S D _ x)).le⟩
      have hθc : LaughlinGap.BddSM fun x => conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) x)) :=
        hθ.map Complex.continuous_conj fun C => ⟨C, fun e he => by rwa [RCLike.norm_conj]⟩
      have hker : LaughlinGap.BddSM fun q : S.X × S.X =>
          ((cov.χ p q.1 * cov.χ p q.2 : ℝ) : ℂ) *
            conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) q.1)) *
            rotPow k (chartDir S D (S.geom.ch (cov.k p)) q.2) *
            ⟪phiVec S D hR k q.1, phiVec S D hR k q.2⟫_ℂ := by
        have hχp : LaughlinGap.BddSM fun q : S.X × S.X => ((cov.χ p q.1 * cov.χ p q.2 : ℝ) : ℂ) := by
          have := (hχ.comp measurable_fst).mul (hχ.comp measurable_snd)
          exact this.1 |> fun hm => ⟨by convert hm using 1; funext q; push_cast; rfl,
            this.2.imp fun C hC q => by convert hC q using 1; push_cast; rfl⟩
        exact ((hχp.mul (hθc.comp measurable_fst)).mul (hθ.comp measurable_snd)).mul
          (((phiVec_bddSM S D hR k).comp measurable_fst).inner ((phiVec_bddSM S D hR k).comp measurable_snd))
      exact (((LaughlinGap.BddSM.const w).inner (hv_bm.comp measurable_fst)).mul hker).mul
        ((hv_bm.comp measurable_snd).inner (LaughlinGap.BddSM.const w'))
    rw [← integral_finsetSum _ fun p hp => ((hbm_p p hp).integrable (μ.prod μ)).integral_prod_left]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_finsetSum _ fun p hp =>
      ((hbm_p p hp).comp (g := fun y => (x, y)) measurable_prodMk_left).integrable μ]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    unfold swapGKer phiKer
    simp only [Finset.sum_mul, Finset.mul_sum]
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right, h2, h1, ← mul_sub]
  congr 1
  have hbm_G : LaughlinGap.BddSM fun q : S.X × S.X =>
      ⟪w, D.v hR.le hδ 0 q.1⟫_ℂ * swapGKer S D hR cov k q.1 q.2 * ⟪D.v hR.le hδ 0 q.2, w'⟫_ℂ := by
    have hphi : LaughlinGap.BddSM fun q : S.X × S.X => phiKer S D cov k q.1 q.2 := by
      have hm : Measurable fun q : S.X × S.X => phiKer S D cov k q.1 q.2 := by
        have h3 : Measurable fun q : S.X × S.X => (![q.1, q.2] : Fin 2 → S.X) := by
          refine measurable_pi_iff.2 fun a => ?_
          fin_cases a
          · exact measurable_fst
          · exact measurable_snd
        exact (measurable_phiKer S hR.le D cov k).comp h3
      exact ⟨hm.stronglyMeasurable, 1, fun q => norm_phiKer_le_one S D cov k q.1 q.2⟩
    have hker : LaughlinGap.BddSM fun q : S.X × S.X => swapGKer S D hR cov k q.1 q.2 :=
      hphi.mul (((phiVec_bddSM S D hR k).comp measurable_fst).inner ((phiVec_bddSM S D hR k).comp measurable_snd))
    exact (((LaughlinGap.BddSM.const w).inner (hv_bm.comp measurable_fst)).mul hker).mul
      ((hv_bm.comp measurable_snd).inner (LaughlinGap.BddSM.const w'))
  have hbm_1 : LaughlinGap.BddSM fun q : S.X × S.X =>
      ⟪w, D.v hR.le hδ 0 q.1⟫_ℂ * ⟪D.v hR.le hδ 0 q.1, D.v hR.le hδ 0 q.2⟫_ℂ *
        ⟪D.v hR.le hδ 0 q.2, w'⟫_ℂ :=
    (((LaughlinGap.BddSM.const w).inner (hv_bm.comp measurable_fst)).mul
      ((hv_bm.comp measurable_fst).inner (hv_bm.comp measurable_snd))).mul
      ((hv_bm.comp measurable_snd).inner (LaughlinGap.BddSM.const w'))
  rw [← integral_sub ((hbm_G.integrable (μ.prod μ)).integral_prod_left)
      ((hbm_1.integrable (μ.prod μ)).integral_prod_left)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_sub
      ((hbm_G.comp (g := fun y => (x, y)) measurable_prodMk_left).integrable μ)
      ((hbm_1.comp (g := fun y => (x, y)) measurable_prodMk_left).integrable μ)]
  refine integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- **Schur test for `‖swapG - 1‖`:** if both absolute marginals of `swapGKer - ⟪v_0, v_0⟫` are
at most `ε / 2`, then `‖swapG - 1‖ ≤ ε`. -/
theorem swapG_norm_sub_one_le (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2)
    {N Cχ : ℝ} (cov : UniformCover S N Cχ) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ∀ x : S.X, ∫⁻ y, ‖swapGKer S D hR cov k x y - ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ‖ₑ
        ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) ≤ ENNReal.ofReal (ε / 2))
    (h2 : ∀ y : S.X, ∫⁻ x, ‖swapGKer S D hR cov k x y - ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ‖ₑ
        ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) ≤ ENNReal.ofReal (ε / 2)) :
    ‖swapG S D hR hδ cov k - 1‖ ≤ ε := by
  set μ : Measure S.X := ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area
  haveI : IsFiniteMeasure μ := LaughlinSurface.JetData.isFiniteMeasure_area S _
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun w' => ?_
  refine LaughlinSurface.KerLimit.norm_le_of_inner (mul_nonneg hε (norm_nonneg w')) fun w => ?_
  rw [← RCLike.norm_conj, inner_conj_symm]
  -- Wait: norm_le_of_inner wants ∀ s, ‖⟪p, s⟫‖ ≤ B * ‖s‖, here p = (swapG - 1) w', so ⟪s, p⟫ has same norm!
  rw [inner_swapG_sub_one S D hR hδ cov k w w']
  have hv_bm : LaughlinGap.BddSM (D.v hR.le hδ 0) := ⟨D.v_meas hR.le hδ 0, D.v_bdd hR hδ 0⟩
  have hnorm_v : ∀ v : S.V, ∫⁻ x, ‖⟪v, D.v hR.le hδ 0 x⟫_ℂ‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (‖v‖ ^ 2 / 2) := fun v => by
    have hres := D.resV hR.le hδ v v
    have hre : 2 * ∫ x, ‖⟪v, D.v hR.le hδ 0 x⟫_ℂ‖ ^ 2 ∂μ = ‖v‖ ^ 2 := by
      have h1 : ∀ x, ⟪v, D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, v⟫_ℂ =
          ((‖⟪v, D.v hR.le hδ 0 x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun x => by
        rw [← inner_conj_symm v, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          RCLike.norm_conj]
      simp_rw [h1, integral_complex_ofReal] at hres
      rw [inner_self_eq_norm_sq_to_K] at hres
      exact Complex.ofReal_injective (by push_cast; exact hres)
    have hint : Integrable (fun x => ‖⟪v, D.v hR.le hδ 0 x⟫_ℂ‖ ^ 2) μ :=
      ((LaughlinGap.BddSM.const v).inner hv_bm).norm_sq.integrable μ
    rw [show ‖v‖ ^ 2 / 2 = ∫ x, ‖⟪v, D.v hR.le hδ 0 x⟫_ℂ‖ ^ 2 ∂μ by linarith,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  -- Standard AM-GM Schur bound on the product integral (with t > 0 optimized, or unit-norm scaling!)
  by_cases hw0 : w = 0
  · simp [hw0]
  by_cases hw'0 : w' = 0
  · simp [hw'0]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hw'n : 0 < ‖w'‖ := norm_pos_iff.2 hw'0
  set u := (‖w‖⁻¹ : ℝ) • w
  set u' := (‖w'‖⁻¹ : ℝ) • w'
  have hun : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hwn.ne']
  have hu'n : ‖u'‖ = 1 := by simp [u', norm_smul, inv_mul_cancel₀ hw'n.ne']
  have hscale : 4 * ∫ x, ∫ y, ⟪w, D.v hR.le hδ 0 x⟫_ℂ *
      (swapGKer S D hR cov k x y - ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ) *
      ⟪D.v hR.le hδ 0 y, w'⟫_ℂ ∂μ ∂μ =
      ((‖w‖ * ‖w'‖ : ℝ) : ℂ) * (4 * ∫ x, ∫ y, ⟪u, D.v hR.le hδ 0 x⟫_ℂ *
        (swapGKer S D hR cov k x y - ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ) *
        ⟪D.v hR.le hδ 0 y, u'⟫_ℂ ∂μ ∂μ) := by
    have hu_eq : ∀ x, ⟪w, D.v hR.le hδ 0 x⟫_ℂ = (‖w‖ : ℂ) * ⟪u, D.v hR.le hδ 0 x⟫_ℂ := fun x => by
      simp only [u, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
      have hne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwn.ne'
      push_cast; field_simp [hne]
    have hu'_eq : ∀ y, ⟪D.v hR.le hδ 0 y, w'⟫_ℂ = (‖w'‖ : ℂ) * ⟪D.v hR.le hδ 0 y, u'⟫_ℂ := fun y => by
      simp only [u', ← Complex.coe_smul, inner_smul_right]
      have hne : (‖w'‖ : ℂ) ≠ 0 := by exact_mod_cast hw'n.ne'
      push_cast; field_simp [hne]
    simp_rw [hu_eq, hu'_eq]
    have hmul : ∀ x, ∫ y, (‖w‖ : ℂ) * ⟪u, D.v hR.le hδ 0 x⟫_ℂ *
        (swapGKer S D hR cov k x y - ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ) *
        ((‖w'‖ : ℂ) * ⟪D.v hR.le hδ 0 y, u'⟫_ℂ) ∂μ =
        ((‖w‖ * ‖w'‖ : ℝ) : ℂ) * ∫ y, ⟪u, D.v hR.le hδ 0 x⟫_ℂ *
          (swapGKer S D hR cov k x y - ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ) *
          ⟪D.v hR.le hδ 0 y, u'⟫_ℂ ∂μ := fun x => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => by push_cast; ring)
    simp_rw [hmul, integral_const_mul]
    ring
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hwn.le hw'n.le),
    mul_comm ‖w‖ ‖w'‖, mul_comm ε ‖w'‖, mul_assoc]
  suffices hunit : ‖4 * ∫ x, ∫ y, ⟪u, D.v hR.le hδ 0 x⟫_ℂ *
      (swapGKer S D hR cov k x y - ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ) *
      ⟪D.v hR.le hδ 0 y, u'⟫_ℂ ∂μ ∂μ‖ ≤ ε by
    calc ‖w'‖ * (‖w‖ * _) = ‖w'‖ * ‖w‖ * _ := by ring
      _ ≤ ‖w'‖ * ‖w‖ * ε := mul_le_mul_of_nonneg_left hunit (mul_nonneg hw'n.le hwn.le)
      _ = ‖w'‖ * ε * ‖w‖ := by ring
  -- Bound the unit-vector integral via ENNReal AM-GM (2 ab ≤ a^2 + b^2)!
  rw [← ENNReal.ofReal_le_ofReal_iff hε, ofReal_norm]
  set K : S.X → S.X → ℂ := fun x y => swapGKer S D hR cov k x y - ⟪D.v hR.le hδ 0 x, D.v hR.le hδ 0 y⟫_ℂ
  have hKm : Measurable fun q : S.X × S.X => ‖K q.1 q.2‖ₑ := by
    have hphi : Measurable fun q : S.X × S.X => phiKer S D cov k q.1 q.2 := by
      have h3 : Measurable fun q : S.X × S.X => (![q.1, q.2] : Fin 2 → S.X) := by
        refine measurable_pi_iff.2 fun a => ?_
        fin_cases a
        · exact measurable_fst
        · exact measurable_snd
      exact (measurable_phiKer S hR.le D cov k).comp h3
    have hK_meas : Measurable fun q : S.X × S.X => K q.1 q.2 :=
      (hphi.mul (((phiVec_bddSM S D hR k).comp measurable_fst).1.inner
        ((phiVec_bddSM S D hR k).comp measurable_snd).1).measurable).sub
        (((hv_bm.comp measurable_fst).1.inner (hv_bm.comp measurable_snd).1).measurable)
    exact hK_meas.enorm
  have hm_u : Measurable fun x => ‖⟪u, D.v hR.le hδ 0 x⟫_ℂ‖ₑ :=
    ((LaughlinGap.BddSM.const u).inner hv_bm).1.enorm
  have hm_u' : Measurable fun y => ‖⟪D.v hR.le hδ 0 y, u'⟫_ℂ‖ₑ :=
    (hv_bm.inner (LaughlinGap.BddSM.const u')).1.enorm
  have h2ab : ∀ a b : ENNReal, 2 * (a * b) ≤ a ^ 2 + b ^ 2 := fun a b => by
    cases a with
    | top => cases b with | top => simp | coe b => by_cases hb : b = 0 <;> simp [hb]
    | coe a => cases b with
      | top => by_cases ha : a = 0 <;> simp [ha]
      | coe b =>
        norm_cast
        rw [← NNReal.coe_le_coe]
        push_cast
        nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
  calc ‖4 * ∫ x, ∫ y, ⟪u, D.v hR.le hδ 0 x⟫_ℂ * K x y * ⟪D.v hR.le hδ 0 y, u'⟫_ℂ ∂μ ∂μ‖ₑ
      = 4 * ‖∫ x, ∫ y, ⟪u, D.v hR.le hδ 0 x⟫_ℂ * K x y * ⟪D.v hR.le hδ 0 y, u'⟫_ℂ ∂μ ∂μ‖ₑ := by
        rw [enorm_mul, show ‖(4 : ℂ)‖ₑ = 4 by rw [← ofReal_norm]; norm_num]
    _ ≤ 4 * ∫⁻ x, ∫⁻ y, ‖⟪u, D.v hR.le hδ 0 x⟫_ℂ * K x y * ⟪D.v hR.le hδ 0 y, u'⟫_ℂ‖ₑ ∂μ ∂μ := by
        refine mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x =>
          enorm_integral_le_lintegral_enorm _))
    _ = 2 * ∫⁻ x, ∫⁻ y, (2 * (‖⟪u, D.v hR.le hδ 0 x⟫_ℂ‖ₑ * ‖⟪D.v hR.le hδ 0 y, u'⟫_ℂ‖ₑ)) * ‖K x y‖ₑ ∂μ ∂μ := by
        have h42 : (4 : ENNReal) = 2 * 2 := by norm_num
        rw [h42, mul_assoc, ← lintegral_const_mul' 2 _ (by simp)]
        congr 1
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul' 2 _ (by simp)]
        refine lintegral_congr fun y => ?_
        simp only [enorm_mul]; ring
    _ ≤ 2 * ∫⁻ x, ∫⁻ y, (‖⟪u, D.v hR.le hδ 0 x⟫_ℂ‖ₑ ^ 2 * ‖K x y‖ₑ +
          ‖⟪D.v hR.le hδ 0 y, u'⟫_ℂ‖ₑ ^ 2 * ‖K x y‖ₑ) ∂μ ∂μ := by
        refine mul_le_mul' le_rfl (lintegral_mono fun x => lintegral_mono fun y => ?_)
        rw [← add_mul]
        exact mul_le_mul' (h2ab _ _) le_rfl
    _ = 2 * ((∫⁻ x, ‖⟪u, D.v hR.le hδ 0 x⟫_ℂ‖ₑ ^ 2 * ∫⁻ y, ‖K x y‖ₑ ∂μ ∂μ) +
          (∫⁻ y, ‖⟪D.v hR.le hδ 0 y, u'⟫_ℂ‖ₑ ^ 2 * ∫⁻ x, ‖K x y‖ₑ ∂μ ∂μ)) := by
        congr 1
        have m1 : Measurable fun p : S.X × S.X => ‖⟪u, D.v hR.le hδ 0 p.1⟫_ℂ‖ₑ ^ 2 * ‖K p.1 p.2‖ₑ :=
          ((hm_u.comp measurable_fst).pow_const 2).mul hKm
        have m2 : Measurable fun p : S.X × S.X => ‖⟪D.v hR.le hδ 0 p.2, u'⟫_ℂ‖ₑ ^ 2 * ‖K p.1 p.2‖ₑ :=
          ((hm_u'.comp measurable_snd).pow_const 2).mul hKm
        have hadd : ∀ x, ∫⁻ y, (‖⟪u, D.v hR.le hδ 0 x⟫_ℂ‖ₑ ^ 2 * ‖K x y‖ₑ +
            ‖⟪D.v hR.le hδ 0 y, u'⟫_ℂ‖ₑ ^ 2 * ‖K x y‖ₑ) ∂μ =
            (∫⁻ y, ‖⟪u, D.v hR.le hδ 0 x⟫_ℂ‖ₑ ^ 2 * ‖K x y‖ₑ ∂μ) +
            (∫⁻ y, ‖⟪D.v hR.le hδ 0 y, u'⟫_ℂ‖ₑ ^ 2 * ‖K x y‖ₑ ∂μ) := fun x =>
          lintegral_add_left (m1.comp measurable_prodMk_left) _
        simp_rw [hadd]
        rw [lintegral_add_left m1.lintegral_prod_right']
        congr 1
        · refine lintegral_congr fun x => by
            dsimp only
            exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)
        · rw [lintegral_lintegral_swap m2.aemeasurable]
          refine lintegral_congr fun y =>
            lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)
    _ ≤ 2 * ((∫⁻ x, ‖⟪u, D.v hR.le hδ 0 x⟫_ℂ‖ₑ ^ 2 * ENNReal.ofReal (ε / 2) ∂μ) +
          (∫⁻ y, ‖⟪D.v hR.le hδ 0 y, u'⟫_ℂ‖ₑ ^ 2 * ENNReal.ofReal (ε / 2) ∂μ)) := by
        refine mul_le_mul' le_rfl (add_le_add
          (lintegral_mono fun x => mul_le_mul' le_rfl (h1 x))
          (lintegral_mono fun y => mul_le_mul' le_rfl (h2 y)))
    _ = ENNReal.ofReal ε := by
        have hsymm : ∀ y, ‖⟪D.v hR.le hδ 0 y, u'⟫_ℂ‖ₑ = ‖⟪u', D.v hR.le hδ 0 y⟫_ℂ‖ₑ := fun y => by
          rw [← inner_conj_symm u', ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
        simp_rw [hsymm]
        rw [lintegral_mul_const _ (hm_u.pow_const 2), lintegral_mul_const _
          (((LaughlinGap.BddSM.const u').inner hv_bm).1.enorm.pow_const 2),
          hnorm_v u, hnorm_v u', hun, hu'n, one_pow]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
          show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-- Surface three-body kernel of `swapM`:
`4 * phiKer x y * ∑_{i, i' ≤ k} swapCoeff k i * swapCoeff k i' * term3 T i i' (k - i) (k - i') (x, s) (y, s')`. -/
def swapMKer (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (D : LaughlinSurface.JetData S R δ)
    (hR : 1 < R) (hδ : δ ≤ 1 / 2) {N Cχ : ℝ} (cov : UniformCover S N Cχ) (k : ℕ)
    (y₁ y₂ : S.X × S.X) : ℂ :=
  4 * phiKer S D cov k y₁.1 y₂.1 *
    ∑ i ∈ range (k + 1), ∑ i' ∈ range (k + 1),
      ((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
        LaughlinGap.term3 (D.system hR hδ) i i' (k - i) (k - i') y₁ y₂

set_option maxHeartbeats 800000 in
/-- Exact Qform representation of `⟪ψ, S.E3 (swapM) ψ⟫_ℂ`. -/
theorem inner_E3_swapM_eq_Qform (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2)
    {N Cχ : ℝ} (cov : UniformCover S N Cχ) (k : ℕ) (ψ : S.F) :
    ⟪ψ, S.E3 (swapM S D hR hδ cov k) ψ⟫_ℂ =
      LaughlinGap.Qform ((D.system hR hδ).μ.prod (D.system hR hδ).μ)
        (swapMKer S D hR hδ cov k) ((D.system hR hδ).field3 ψ) := by
  set μ : Measure S.X := ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area
  haveI : IsFiniteMeasure μ := LaughlinSurface.JetData.isFiniteMeasure_area S _
  set e := stdOrthonormalBasis ℂ S.V
  set u := stdOrthonormalBasis ℂ S.U
  -- Step 1: Compute ⟪ψ, S.E3 (singleSwapOp (swapP p)) ψ⟫_ℂ for a single cover point p!
  have hsingle : ∀ p ∈ cov.pts,
      ⟪ψ, S.E3 (singleSwapOp (swapP S D hR hδ cov k p)) ψ⟫_ℂ =
      4 * ∫ x, ∫ y,
        ((cov.χ p x * cov.χ p y : ℝ) : ℂ) *
          conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) x)) *
          rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
          (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
            ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
              ⟪D.u hR.le a x, D.u hR.le b y⟫_ℂ *
              ⟪S.car.a (D.u hR.le (k - b) y) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ),
                S.car.a (D.u hR.le (k - a) x) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ)⟫_ℂ)
        ∂μ ∂μ := by
    intro p _
    have hP_coord : ∀ (q : Fin (Module.finrank ℂ S.V)) (i j : Fin (Module.finrank ℂ S.U)),
        (swapP S D hR hδ cov k p (e q)).ofLp (i, j) =
        2 * ∫ x, ((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
          ⟪D.v hR.le hδ 0 x, e q⟫_ℂ) *
          (∑ a ∈ range (k + 1), (swapCoeff k a : ℂ) *
            ⟪u i, D.u hR.le a x⟫_ℂ * ⟪u j, D.u hR.le (k - a) x⟫_ℂ) ∂μ := by
      intro q i j
      -- Apply the continuous linear functional (fun v => v.ofLp (i, j)) to the Bochner integral in swapP!
      let eval_ij : TensorUU S.U →L[ℂ] ℂ :=
        (EuclideanSpace.proj (i, j) : TensorUU S.U →L[ℂ] ℂ)
      have hv_bm : LaughlinGap.BddSM (D.v hR.le hδ 0) := ⟨D.v_meas hR.le hδ 0, D.v_bdd hR hδ 0⟩
      have hχ : LaughlinGap.BddSM fun x => (cov.χ p x : ℂ) :=
        ⟨(Complex.continuous_ofReal.measurable.comp (cov.χ_meas p)).stronglyMeasurable, 1, fun x => by
          rw [Complex.norm_real, Real.norm_of_nonneg (cov.χ_nonneg p x)]; exact cov.χ_le_one p x⟩
      have hθ : LaughlinGap.BddSM fun x => rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) := by
        have hrot_m : Measurable (rotPow k) := by
          unfold rotPow; split_ifs
          · exact Complex.continuous_conj.measurable
          · exact (continuous_pow (k - 1)).measurable
        exact ⟨(hrot_m.comp (measurable_chartDir S hR.le D (S.geom.ch_hol (cov.k p)))).stronglyMeasurable,
          1, fun x => (norm_rotPow k (norm_chartDir S D _ x)).le⟩
      have hint : Integrable (fun x =>
          ((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
            ⟪D.v hR.le hδ 0 x, e q⟫_ℂ) • phiVec S D hR k x) μ :=
        (((hχ.mul hθ).mul (hv_bm.inner (LaughlinGap.BddSM.const (e q)))).map₂
          (phiVec_bddSM S D hR k) continuous_smul norm_smul_le).integrable μ
      change eval_ij ((2 : ℂ) • ∫ x, _ ∂μ) = _
      rw [map_smul, ← ContinuousLinearMap.integral_comp_comm eval_ij hint, smul_eq_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [eval_ij, map_smul, smul_eq_mul]
      congr 1
      unfold phiVec
      simp only [map_sum, map_smul, smul_eq_mul]
      have hpr : ∀ v : TensorUU S.U, eval_ij v = v.ofLp (i, j) := fun _ => rfl
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hpr]
      simp only [tensorUU, WithLp.ofLp_toLp]
      dsimp only [u]
      ring
    -- Expand E3 (singleSwapOp (swapP p)) and collapse orthonormal basis sums over q_V, q'_V, r, s, i!
    unfold LaughlinSurface.SurfaceModel.E3 liftE3
    simp only [FunLike.coe_sum, ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply,
      inner_sum, inner_smul_right, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
      inner_singleSwapOp]
    -- Use sum_inner_smul for pairAnn and S.car.a, and Parseval for u i!
    have hb_sum : ∀ x, LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ =
        ∑ q, ⟪D.v hR.le hδ 0 x, e q⟫_ℂ • LaughlinGap.pairAnn S.car S.T (e q) ψ := fun x => by
      have h1 := LaughlinGap.PairAux.sum_inner_smul e (LaughlinGap.pairAnnL S.car S.T) (D.v hR.le hδ 0 x)
      have h2 := congrArg (fun op : S.F →L[ℂ] S.F => op ψ) h1
      simp only [FunLike.coe_sum, ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply] at h2
      exact h2.symm
    have ha_sum : ∀ (w : S.U) (φ : S.F), S.car.a w φ = ∑ r, ⟪w, u r⟫_ℂ • S.car.a (u r) φ := fun w φ => by
      have h1 := LaughlinGap.PairAux.sum_inner_smul u S.car.a w
      have h2 := congrArg (fun op : S.F →L[ℂ] S.F => op φ) h1
      simp only [FunLike.coe_sum, ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply] at h2
      exact h2.symm
    have hu_sum : ∀ (w₁ w₂ : S.U), ∑ i, ⟪w₁, u i⟫_ℂ * ⟪u i, w₂⟫_ℂ = ⟪w₁, w₂⟫_ℂ := fun w₁ w₂ => by
      conv_rhs => rw [← u.sum_repr' w₂]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, mul_comm]
    -- Now rewrite RHS by expanding inner products in orthonormal bases e, u and pulling finite sums out of ∫ x, ∫ y!
    symm
    have hrhs_pt : ∀ x y : S.X,
        ((cov.χ p x * cov.χ p y : ℝ) : ℂ) *
          conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) x)) *
          rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
          (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
            ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
              ⟪D.u hR.le a x, D.u hR.le b y⟫_ℂ *
              ⟪S.car.a (D.u hR.le (k - b) y) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ),
                S.car.a (D.u hR.le (k - a) x) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ)⟫_ℂ) =
        ∑ q₁, ∑ r, ∑ q₂, ∑ s, ∑ i,
          (conj (((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
              ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ) *
            (∑ a ∈ range (k + 1), (swapCoeff k a : ℂ) *
              ⟪u i, D.u hR.le a x⟫_ℂ * ⟪u s, D.u hR.le (k - a) x⟫_ℂ)) *
          (((cov.χ p y : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
              ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ) *
            (∑ b ∈ range (k + 1), (swapCoeff k b : ℂ) *
              ⟪u i, D.u hR.le b y⟫_ℂ * ⟪u r, D.u hR.le (k - b) y⟫_ℂ))) *
          ⟪S.car.a (u r) (LaughlinGap.pairAnn S.car S.T (e q₁) ψ),
            S.car.a (u s) (LaughlinGap.pairAnn S.car S.T (e q₂) ψ)⟫_ℂ := by
      intro x y
      have hcb_inner : ∀ a b,
          ⟪S.car.a (D.u hR.le (k - b) y) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ),
            S.car.a (D.u hR.le (k - a) x) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ)⟫_ℂ =
          ∑ q₁, ∑ r, ∑ q₂, ∑ s,
            (conj ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ * ⟪u r, D.u hR.le (k - b) y⟫_ℂ *
              ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ * conj ⟪u s, D.u hR.le (k - a) x⟫_ℂ) *
            ⟪S.car.a (u r) (LaughlinGap.pairAnn S.car S.T (e q₁) ψ),
              S.car.a (u s) (LaughlinGap.pairAnn S.car S.T (e q₂) ψ)⟫_ℂ := fun a b => by
        rw [ha_sum (D.u hR.le (k - b) y), ha_sum (D.u hR.le (k - a) x), hb_sum x, hb_sum y]
        simp only [map_sum, map_smul]
        rw [sum_inner]
        have hstep : ∀ r, ⟪⟪D.u hR.le (k - b) y, u r⟫_ℂ •
            ∑ q₁, ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ • S.car.a (u r) (LaughlinGap.pairAnn S.car S.T (e q₁) ψ),
            ∑ s, ⟪D.u hR.le (k - a) x, u s⟫_ℂ •
              ∑ q₂, ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ • S.car.a (u s) (LaughlinGap.pairAnn S.car S.T (e q₂) ψ)⟫_ℂ =
            ∑ q₁, ∑ q₂, ∑ s,
              (conj ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ * ⟪u r, D.u hR.le (k - b) y⟫_ℂ *
                ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ * conj ⟪u s, D.u hR.le (k - a) x⟫_ℂ) *
              ⟪S.car.a (u r) (LaughlinGap.pairAnn S.car S.T (e q₁) ψ),
                S.car.a (u s) (LaughlinGap.pairAnn S.car S.T (e q₂) ψ)⟫_ℂ := fun r => by
          rw [inner_smul_left, sum_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [inner_smul_left, inner_sum, Finset.mul_sum, Finset.mul_sum]
          trans ∑ s, ∑ q₂,
              (conj ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ * ⟪u r, D.u hR.le (k - b) y⟫_ℂ *
                ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ * conj ⟪u s, D.u hR.le (k - a) x⟫_ℂ) *
              ⟪S.car.a (u r) (LaughlinGap.pairAnn S.car S.T (e q₁) ψ),
                S.car.a (u s) (LaughlinGap.pairAnn S.car S.T (e q₂) ψ)⟫_ℂ
          · refine Finset.sum_congr rfl fun s _ => ?_
            rw [inner_smul_right, inner_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            rw [inner_smul_right, inner_conj_symm (u r), inner_conj_symm (D.u hR.le (k - a) x)]
            ring
          · exact Finset.sum_comm
        simp_rw [hstep]
        exact Finset.sum_comm
      simp_rw [hcb_inner, ← hu_sum (D.u hR.le _ x) (D.u hR.le _ y)]
      -- Pull ∑ a, ∑ b inside ∑ q₁, ∑ r, ∑ q₂, ∑ s, ∑ i!
      have hexp_ab : ∀ q₁ r q₂ s i,
          (conj (((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
              ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ) *
            (∑ a ∈ range (k + 1), (swapCoeff k a : ℂ) *
              ⟪u i, D.u hR.le a x⟫_ℂ * ⟪u s, D.u hR.le (k - a) x⟫_ℂ)) *
          (((cov.χ p y : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
              ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ) *
            (∑ b ∈ range (k + 1), (swapCoeff k b : ℂ) *
              ⟪u i, D.u hR.le b y⟫_ℂ * ⟪u r, D.u hR.le (k - b) y⟫_ℂ))) =
          ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
            ((cov.χ p x * cov.χ p y : ℝ) : ℂ) *
              conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) x)) *
              rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
              (((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
                (⟪D.u hR.le a x, u i⟫_ℂ * ⟪u i, D.u hR.le b y⟫_ℂ) *
                (conj ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ * ⟪u r, D.u hR.le (k - b) y⟫_ℂ *
                  ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ * conj ⟪u s, D.u hR.le (k - a) x⟫_ℂ)) := fun q₁ r q₂ s i => by
        simp only [map_mul, map_sum, Complex.conj_ofReal, inner_conj_symm, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by push_cast; ring
      simp_rw [hexp_ab, Finset.sum_mul]
      -- Swap (a, b) with (q₁, r, q₂, s, i)
      simp only [Finset.mul_sum]
      simp only [Finset.sum_mul]
      have hcomm_ab : ∀ (g : ℕ → ℕ → Fin (Module.finrank ℂ S.V) → Fin (Module.finrank ℂ S.U) →
          Fin (Module.finrank ℂ S.V) → Fin (Module.finrank ℂ S.U) → Fin (Module.finrank ℂ S.U) → ℂ),
          (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), ∑ q₁, ∑ r, ∑ q₂, ∑ s, ∑ i, g a b q₁ r q₂ s i) =
          ∑ q₁, ∑ r, ∑ q₂, ∑ s, ∑ i, ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), g a b q₁ r q₂ s i := by
        intro g
        have h1 : ∀ {α : Type} [Fintype α] (f : ℕ → ℕ → α → ℂ),
            (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), ∑ z : α, f a b z) =
            ∑ z : α, ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), f a b z := fun f => by
          trans ∑ a ∈ range (k + 1), ∑ z, ∑ b ∈ range (k + 1), f a b z
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · exact Finset.sum_comm
        refine (h1 fun a b q₁ => ∑ r, ∑ q₂, ∑ s, ∑ i, g a b q₁ r q₂ s i).trans ?_
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        refine (h1 fun a b r => ∑ q₂, ∑ s, ∑ i, g a b q₁ r q₂ s i).trans ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        refine (h1 fun a b q₂ => ∑ s, ∑ i, g a b q₁ r q₂ s i).trans ?_
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        refine (h1 fun a b s => ∑ i, g a b q₁ r q₂ s i).trans ?_
        refine Finset.sum_congr rfl fun s _ => ?_
        exact h1 fun a b i => g a b q₁ r q₂ s i
      -- Align the LHS sum order to (a, b, q₁, r, q₂, s, i)
      trans ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), ∑ q₁, ∑ r, ∑ q₂, ∑ s, ∑ i,
          (((cov.χ p x * cov.χ p y : ℝ) : ℂ) *
            conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) x)) *
            rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
            (((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
              (⟪D.u hR.le a x, u i⟫_ℂ * ⟪u i, D.u hR.le b y⟫_ℂ) *
              (conj ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ * ⟪u r, D.u hR.le (k - b) y⟫_ℂ *
                ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ * conj ⟪u s, D.u hR.le (k - a) x⟫_ℂ))) *
          ⟪S.car.a (u r) (LaughlinGap.pairAnn S.car S.T (e q₁) ψ),
            S.car.a (u s) (LaughlinGap.pairAnn S.car S.T (e q₂) ψ)⟫_ℂ
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      · exact hcomm_ab _
    simp_rw [hrhs_pt]
    -- Factor out ∫ x and ∫ y into products of 1D integrals matching hP_coord!
    have hfx : ∀ (q : Fin (Module.finrank ℂ S.V)) (i j : Fin (Module.finrank ℂ S.U)),
        LaughlinGap.BddSM fun x : S.X =>
          ((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
            ⟪D.v hR.le hδ 0 x, e q⟫_ℂ) *
          (∑ a ∈ range (k + 1), (swapCoeff k a : ℂ) *
            ⟪u i, D.u hR.le a x⟫_ℂ * ⟪u j, D.u hR.le (k - a) x⟫_ℂ) := fun q i j => by
      have hv_bm : LaughlinGap.BddSM (D.v hR.le hδ 0) := ⟨D.v_meas hR.le hδ 0, D.v_bdd hR hδ 0⟩
      have hχ : LaughlinGap.BddSM fun x => (cov.χ p x : ℂ) :=
        ⟨(Complex.continuous_ofReal.measurable.comp (cov.χ_meas p)).stronglyMeasurable, 1, fun x => by
          rw [Complex.norm_real, Real.norm_of_nonneg (cov.χ_nonneg p x)]; exact cov.χ_le_one p x⟩
      have hθ : LaughlinGap.BddSM fun x => rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) := by
        have hrot_m : Measurable (rotPow k) := by
          unfold rotPow; split_ifs
          · exact Complex.continuous_conj.measurable
          · exact (continuous_pow (k - 1)).measurable
        exact ⟨(hrot_m.comp (measurable_chartDir S hR.le D (S.geom.ch_hol (cov.k p)))).stronglyMeasurable,
          1, fun x => (norm_rotPow k (norm_chartDir S D _ x)).le⟩
      have hsum : LaughlinGap.BddSM fun x => ∑ a ∈ range (k + 1), (swapCoeff k a : ℂ) *
          ⟪u i, D.u hR.le a x⟫_ℂ * ⟪u j, D.u hR.le (k - a) x⟫_ℂ :=
        LaughlinGap.BddSM.sum _ fun a _ =>
          (((LaughlinGap.BddSM.const _).mul
            ((LaughlinGap.BddSM.const (u i)).inner ⟨D.u_meas hR.le a, D.u_bdd hR a⟩)).mul
            ((LaughlinGap.BddSM.const (u j)).inner ⟨D.u_meas hR.le (k - a), D.u_bdd hR (k - a)⟩))
      exact ((hχ.mul hθ).mul (hv_bm.inner (LaughlinGap.BddSM.const (e q)))).mul hsum
    have hpull_y : ∀ x, ∫ y, ∑ q₁, ∑ r, ∑ q₂, ∑ s, ∑ i,
        (conj (((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
            ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ) *
          (∑ a ∈ range (k + 1), (swapCoeff k a : ℂ) *
            ⟪u i, D.u hR.le a x⟫_ℂ * ⟪u s, D.u hR.le (k - a) x⟫_ℂ)) *
        (((cov.χ p y : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
            ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ) *
          (∑ b ∈ range (k + 1), (swapCoeff k b : ℂ) *
            ⟪u i, D.u hR.le b y⟫_ℂ * ⟪u r, D.u hR.le (k - b) y⟫_ℂ))) *
        ⟪S.car.a (u r) (LaughlinGap.pairAnn S.car S.T (e q₁) ψ),
          S.car.a (u s) (LaughlinGap.pairAnn S.car S.T (e q₂) ψ)⟫_ℂ ∂μ =
      ∑ q₁, ∑ r, ∑ q₂, ∑ s, ∑ i,
        conj (((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
            ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ) *
          (∑ a ∈ range (k + 1), (swapCoeff k a : ℂ) *
            ⟪u i, D.u hR.le a x⟫_ℂ * ⟪u s, D.u hR.le (k - a) x⟫_ℂ)) *
        (∫ y, ((cov.χ p y : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
            ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ) *
          (∑ b ∈ range (k + 1), (swapCoeff k b : ℂ) *
            ⟪u i, D.u hR.le b y⟫_ℂ * ⟪u r, D.u hR.le (k - b) y⟫_ℂ) ∂μ) *
        ⟪S.car.a (u r) (LaughlinGap.pairAnn S.car S.T (e q₁) ψ),
          S.car.a (u s) (LaughlinGap.pairAnn S.car S.T (e q₂) ψ)⟫_ℂ := by
      intro x
      have hi : ∀ q₁ r q₂ s i, Integrable (fun y =>
          (conj (((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
              ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ) *
            (∑ a ∈ range (k + 1), (swapCoeff k a : ℂ) *
              ⟪u i, D.u hR.le a x⟫_ℂ * ⟪u s, D.u hR.le (k - a) x⟫_ℂ)) *
          (((cov.χ p y : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
              ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ) *
            (∑ b ∈ range (k + 1), (swapCoeff k b : ℂ) *
              ⟪u i, D.u hR.le b y⟫_ℂ * ⟪u r, D.u hR.le (k - b) y⟫_ℂ))) *
          ⟪S.car.a (u r) (LaughlinGap.pairAnn S.car S.T (e q₁) ψ),
            S.car.a (u s) (LaughlinGap.pairAnn S.car S.T (e q₂) ψ)⟫_ℂ) μ := fun q₁ r q₂ s i =>
        (((hfx q₂ i r).integrable μ).const_mul _).mul_const _
      rw [integral_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun r _ =>
        integrable_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun s _ =>
          integrable_finsetSum _ fun i _ => hi q₁ r q₂ s i]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun q₂ _ =>
        integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ => hi q₁ r q₂ s i]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun s _ =>
        integrable_finsetSum _ fun i _ => hi q₁ r q₂ s i]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ => hi q₁ r q₂ s i]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_finsetSum _ fun i _ => hi q₁ r q₂ s i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_const, integral_const_mul]
    simp_rw [hpull_y]
    have hix : ∀ q₁ r q₂ s i, Integrable (fun x =>
        conj (((cov.χ p x : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) *
            ⟪D.v hR.le hδ 0 x, e q₁⟫_ℂ) *
          (∑ a ∈ range (k + 1), (swapCoeff k a : ℂ) *
            ⟪u i, D.u hR.le a x⟫_ℂ * ⟪u s, D.u hR.le (k - a) x⟫_ℂ)) *
        (∫ y, ((cov.χ p y : ℂ) * rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
            ⟪D.v hR.le hδ 0 y, e q₂⟫_ℂ) *
          (∑ b ∈ range (k + 1), (swapCoeff k b : ℂ) *
            ⟪u i, D.u hR.le b y⟫_ℂ * ⟪u r, D.u hR.le (k - b) y⟫_ℂ) ∂μ) *
        ⟪S.car.a (u r) (LaughlinGap.pairAnn S.car S.T (e q₁) ψ),
          S.car.a (u s) (LaughlinGap.pairAnn S.car S.T (e q₂) ψ)⟫_ℂ) μ := fun q₁ r q₂ s i =>
      ((((hfx q₁ i s).map Complex.continuous_conj fun C => ⟨C, fun z hz => by rwa [RCLike.norm_conj]⟩).integrable μ).mul_const _).mul_const _
    rw [integral_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun s _ =>
        integrable_finsetSum _ fun i _ => hix q₁ r q₂ s i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun q₂ _ =>
      integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ => hix q₁ r q₂ s i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun s _ =>
      integrable_finsetSum _ fun i _ => hix q₁ r q₂ s i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ => hix q₁ r q₂ s i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun i _ => hix q₁ r q₂ s i, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_mul_const, integral_conj, hP_coord q₁ i s, hP_coord q₂ i r]
    simp only [map_mul, map_ofNat]
    dsimp only [e, u]
    ring
  -- Step 2: Sum hsingle over p ∈ cov.pts and expand c (k - b) y, c (k - a) x via term3_expand!
  have hM_sum : ⟪ψ, S.E3 (swapM S D hR hδ cov k) ψ⟫_ℂ =
      ∑ p ∈ cov.pts, ⟪ψ, S.E3 (singleSwapOp (swapP S D hR hδ cov k p)) ψ⟫_ℂ := by
    unfold swapM LaughlinSurface.SurfaceModel.E3 liftE3
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      inner_sum, inner_smul_right, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
    simp_rw [Finset.sum_mul]
    have hpull : ∀ (g : Fin (Module.finrank ℂ S.V) → Fin (Module.finrank ℂ S.U) →
        Fin (Module.finrank ℂ S.V) → Fin (Module.finrank ℂ S.U) → S.X → ℂ),
        (∑ a, ∑ r, ∑ b, ∑ s, ∑ p ∈ cov.pts, g a r b s p) =
        ∑ p ∈ cov.pts, ∑ a, ∑ r, ∑ b, ∑ s, g a r b s p := fun g => by
      have h1 : ∀ {α : Type} [Fintype α] (f : α → S.X → ℂ),
          (∑ z : α, ∑ p ∈ cov.pts, f z p) = ∑ p ∈ cov.pts, ∑ z : α, f z p :=
        fun _ => Finset.sum_comm
      trans ∑ a, ∑ r, ∑ b, ∑ p ∈ cov.pts, ∑ s, g a r b s p
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun b _ => h1 _
      · trans ∑ a, ∑ r, ∑ p ∈ cov.pts, ∑ b, ∑ s, g a r b s p
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => h1 _
        · trans ∑ a, ∑ p ∈ cov.pts, ∑ r, ∑ b, ∑ s, g a r b s p
          · exact Finset.sum_congr rfl fun a _ => h1 _
          · exact h1 _
    exact hpull _
  rw [hM_sum, Finset.sum_congr rfl hsingle, ← Finset.mul_sum]
  -- Pull ∑ p ∈ cov.pts inside ∫ x, ∫ y, then apply term3_expand + integral_shuffle!
  have hT3_step : ∀ x y : S.X,
      ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
        ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
          ⟪D.u hR.le a x, D.u hR.le b y⟫_ℂ *
          ⟪S.car.a (D.u hR.le (k - b) y) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ),
            S.car.a (D.u hR.le (k - a) x) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ)⟫_ℂ =
      ∫ q : S.X × S.X,
        (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
          ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
            LaughlinGap.term3 (D.system hR hδ) a b (k - a) (k - b) (x, q.1) (y, q.2)) *
          ⟪(D.system hR hδ).field3 ψ (x, q.1), (D.system hR hδ).field3 ψ (y, q.2)⟫_ℂ
        ∂(μ.prod μ) := by
    intro x y
    have hte : ∀ a b,
        ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
          ⟪D.u hR.le a x, D.u hR.le b y⟫_ℂ *
          ⟪S.car.a (D.u hR.le (k - b) y) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ),
            S.car.a (D.u hR.le (k - a) x) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ)⟫_ℂ =
        ∫ q : S.X × S.X,
          ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
            LaughlinGap.term3 (D.system hR hδ) a b (k - a) (k - b) (x, q.1) (y, q.2) *
            ⟪(D.system hR hδ).field3 ψ (x, q.1), (D.system hR hδ).field3 ψ (y, q.2)⟫_ℂ
          ∂(μ.prod μ) := fun a b => by
      have ht := (D.system hR hδ).term3_expand a b (k - a) (k - b) x y ψ
      change ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) * (D.system hR hδ).KU a b x y *
          ⟪(D.system hR hδ).c (k - b) y ((D.system hR hδ).b 0 x ψ),
            (D.system hR hδ).c (k - a) x ((D.system hR hδ).b 0 y ψ)⟫_ℂ = _
      rw [mul_assoc, ht, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun q => by ring)
    simp_rw [hte]
    have hi : ∀ a b, Integrable (fun q : S.X × S.X =>
        ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
          LaughlinGap.term3 (D.system hR hδ) a b (k - a) (k - b) (x, q.1) (y, q.2) *
          ⟪(D.system hR hδ).field3 ψ (x, q.1), (D.system hR hδ).field3 ψ (y, q.2)⟫_ℂ) (μ.prod μ) :=
      fun a b =>
        ((LaughlinGap.bm_form (k := LaughlinGap.term3 (D.system hR hδ) a b (k - a) (k - b))
          ((D.system hR hδ).bm_term3 a b (k - a) (k - b)) ((D.system hR hδ).bm_field3 ψ)).comp
          (g := fun q : S.X × S.X => ((x, q.1), (y, q.2))) (by fun_prop)).integrable _ |>.const_mul _ |>.congr
          (Eventually.of_forall fun q => by ring)
    rw [Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun b _ => hi a b).symm,
      ← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [Finset.sum_mul]
  -- Pull ∑ p ∈ cov.pts inside ∫ x, ∫ y!
  have hbm_all : ∀ p ∈ cov.pts, LaughlinGap.BddSM fun z : S.X × S.X =>
      ((cov.χ p z.1 * cov.χ p z.2 : ℝ) : ℂ) *
        conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) z.1)) *
        rotPow k (chartDir S D (S.geom.ch (cov.k p)) z.2) *
        (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
          ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
            ⟪D.u hR.le a z.1, D.u hR.le b z.2⟫_ℂ *
            ⟪S.car.a (D.u hR.le (k - b) z.2) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 z.1) ψ),
              S.car.a (D.u hR.le (k - a) z.1) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 z.2) ψ)⟫_ℂ) := by
    intro p _
    have hχ : LaughlinGap.BddSM fun x => (cov.χ p x : ℂ) :=
      ⟨(Complex.continuous_ofReal.measurable.comp (cov.χ_meas p)).stronglyMeasurable, 1, fun x => by
        rw [Complex.norm_real, Real.norm_of_nonneg (cov.χ_nonneg p x)]; exact cov.χ_le_one p x⟩
    have hθ : LaughlinGap.BddSM fun x => rotPow k (chartDir S D (S.geom.ch (cov.k p)) x) := by
      have hrot_m : Measurable (rotPow k) := by
        unfold rotPow; split_ifs
        · exact Complex.continuous_conj.measurable
        · exact (continuous_pow (k - 1)).measurable
      exact ⟨(hrot_m.comp (measurable_chartDir S hR.le D (S.geom.ch_hol (cov.k p)))).stronglyMeasurable,
        1, fun x => (norm_rotPow k (norm_chartDir S D _ x)).le⟩
    have hθc : LaughlinGap.BddSM fun x => conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) x)) :=
      hθ.map Complex.continuous_conj fun C => ⟨C, fun z hz => by rwa [RCLike.norm_conj]⟩
    have hχp : LaughlinGap.BddSM fun q : S.X × S.X => ((cov.χ p q.1 * cov.χ p q.2 : ℝ) : ℂ) := by
      have := (hχ.comp measurable_fst).mul (hχ.comp measurable_snd)
      exact ⟨by convert this.1 using 1; funext q; push_cast; rfl,
        this.2.imp fun C hC q => by convert hC q using 1; push_cast; rfl⟩
    have hu_bm : ∀ j, LaughlinGap.BddSM (D.u hR.le j) := fun j => ⟨D.u_meas hR.le j, D.u_bdd hR j⟩
    have hb_bm : LaughlinGap.BddSM fun x => LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ :=
      (LaughlinGap.BddSM.conjLinear (LaughlinGap.pairAnnL S.car S.T)
        ⟨D.v_meas hR.le hδ 0, D.v_bdd hR hδ 0⟩).apply (LaughlinGap.BddSM.const ψ)
    have hc_bm : ∀ j, LaughlinGap.BddSM fun x => S.car.a (D.u hR.le j x) := fun j =>
      LaughlinGap.BddSM.conjLinear S.car.a (hu_bm j)
    have hsum_bm : LaughlinGap.BddSM fun z : S.X × S.X =>
        ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
          ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
            ⟪D.u hR.le a z.1, D.u hR.le b z.2⟫_ℂ *
            ⟪S.car.a (D.u hR.le (k - b) z.2) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 z.1) ψ),
              S.car.a (D.u hR.le (k - a) z.1) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 z.2) ψ)⟫_ℂ :=
      LaughlinGap.BddSM.sum _ fun a _ => LaughlinGap.BddSM.sum _ fun b _ =>
        ((LaughlinGap.BddSM.const _).mul (((hu_bm a).comp measurable_fst).inner ((hu_bm b).comp measurable_snd))).mul
          ((((hc_bm (k - b)).comp measurable_snd).apply (hb_bm.comp measurable_fst)).inner
            (((hc_bm (k - a)).comp measurable_fst).apply (hb_bm.comp measurable_snd)))
    exact ((hχp.mul (hθc.comp measurable_fst)).mul (hθ.comp measurable_snd)).mul hsum_bm
  rw [← integral_finsetSum _ fun p hp => ((hbm_all p hp).integrable (μ.prod μ)).integral_prod_left]
  have hphi_pull : ∀ x,
      ∫ y, ∑ p ∈ cov.pts,
        ((cov.χ p x * cov.χ p y : ℝ) : ℂ) *
          conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) x)) *
          rotPow k (chartDir S D (S.geom.ch (cov.k p)) y) *
          (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
            ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
              ⟪D.u hR.le a x, D.u hR.le b y⟫_ℂ *
              ⟪S.car.a (D.u hR.le (k - b) y) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ),
                S.car.a (D.u hR.le (k - a) x) (LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ)⟫_ℂ) ∂μ =
      ∫ y, phiKer S D cov k x y *
        (∫ q : S.X × S.X,
          (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
            ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
              LaughlinGap.term3 (D.system hR hδ) a b (k - a) (k - b) (x, q.1) (y, q.2)) *
            ⟪(D.system hR hδ).field3 ψ (x, q.1), (D.system hR hδ).field3 ψ (y, q.2)⟫_ℂ
          ∂(μ.prod μ)) ∂μ := fun x => by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← Finset.sum_mul, hT3_step x y]
    rfl
  have hpull_x : (∫ x, ∑ p ∈ cov.pts, ∫ y, _ ∂μ ∂μ) =
      ∫ x, ∫ y, ∑ p ∈ cov.pts, _ ∂μ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x =>
      (integral_finsetSum _ fun p hp =>
        ((hbm_all p hp).comp (g := fun y => (x, y)) measurable_prodMk_left).integrable μ).symm)
  rw [hpull_x]
  simp_rw [hphi_pull]
  -- Apply integral_shuffle to match Qform!
  have hbm_H : LaughlinGap.BM fun P : (S.X × S.X) × (S.X × S.X) =>
      swapMKer S D hR hδ cov k P.1 P.2 *
        ⟪(D.system hR hδ).field3 ψ P.1, (D.system hR hδ).field3 ψ P.2⟫_ℂ := by
    have hphi_bm : LaughlinGap.BM fun P : (S.X × S.X) × (S.X × S.X) => phiKer S D cov k P.1.1 P.2.1 := by
      have hm : Measurable fun P : (S.X × S.X) × (S.X × S.X) => (![P.1.1, P.2.1] : Fin 2 → S.X) := by
        refine measurable_pi_iff.2 fun a => ?_
        fin_cases a
        · exact measurable_fst.comp measurable_fst
        · exact measurable_fst.comp measurable_snd
      exact ⟨((measurable_phiKer S hR.le D cov k).comp hm).stronglyMeasurable, 1,
        fun P => norm_phiKer_le_one S D cov k P.1.1 P.2.1⟩
    have hk_bm : LaughlinGap.BM fun P : (S.X × S.X) × (S.X × S.X) => swapMKer S D hR hδ cov k P.1 P.2 :=
      ((LaughlinGap.BM.const 4).mul hphi_bm).mul
        (LaughlinGap.BM.sum _ fun a _ => LaughlinGap.BM.sum _ fun b _ =>
          (LaughlinGap.BM.const _).mul ((D.system hR hδ).bm_term3 a b (k - a) (k - b)))
    exact LaughlinGap.bm_form (k := swapMKer S D hR hδ cov k) hk_bm ((D.system hR hδ).bm_field3 ψ)
  rw [← integral_const_mul]
  have h4in : ∀ x, (4 : ℂ) * ∫ y, phiKer S D cov k x y *
      (∫ q : S.X × S.X,
        (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
          ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
            LaughlinGap.term3 (D.system hR hδ) a b (k - a) (k - b) (x, q.1) (y, q.2)) *
          ⟪(D.system hR hδ).field3 ψ (x, q.1), (D.system hR hδ).field3 ψ (y, q.2)⟫_ℂ
        ∂(μ.prod μ)) ∂μ =
      ∫ y, ∫ q : S.X × S.X,
        swapMKer S D hR hδ cov k (x, q.1) (y, q.2) *
          ⟪(D.system hR hδ).field3 ψ (x, q.1), (D.system hR hδ).field3 ψ (y, q.2)⟫_ℂ
        ∂(μ.prod μ) ∂μ := fun x => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    unfold swapMKer
    exact (mul_assoc _ _ _).symm
  simp_rw [h4in]
  exact LaughlinGap.integral_shuffle (μ := μ) hbm_H

end SwapOperators

/-! ## Explicit `RotRef` with `P.rot` (for `N = 1`) and `IsKer` for `phiKer`-weighted kernels -/

/-- Explicit `U`-line chart estimates (`j ≤ 1`) built from a GIVEN `PhysFrame P` with `P.rot`
as its exact `rot` function! -/
theorem explicit_rot_chart_of_physFrame (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ)
    {R₁ ε : ℝ} (hR₁ : 0 < R₁) (hε : 0 < ε) :
    ∃ (R₀ δ₁ L₀ δ₀ : ℝ), R₁ ≤ R₀ ∧ 0 < δ₁ ∧ 1 ≤ L₀ ∧ 0 < δ₀ ∧
      ∀ (S : LaughlinSurface.SurfaceModel A), L₀ ≤ S.L → S.Near δ₀ →
      ∀ (R δ : ℝ) (hR : 1 < R) (hδ : δ ≤ 1 / 2), R₀ ≤ R → δ ≤ δ₁ →
      ∀ (D : LaughlinSurface.JetData S R δ) (o : S.X)
        (P : LaughlinSurface.HolLine.PhysFrame S.w S.h S.L 1 R δ o),
        (∀ z : ℂ, ‖z‖ < R₁ → ‖P.gauge (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z))‖ = 1) ∧
        (∀ z : ℂ, ‖z‖ < R₁ → ‖P.rot (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z))‖ = 1) ∧
        ∀ z z' : ℂ, ‖z‖ < R₁ → ‖z'‖ < R₁ → ∀ j ≤ 1,
          ‖⟪D.u hR.le 0 (P.pt z), D.u hR.le j (P.pt z')⟫_ℂ -
            conj (P.gauge (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z))) *
              P.gauge (D.Q (D.κ (P.pt z'))) z' (D.ζ (P.pt z')) *
              P.rot (D.Q (D.κ (P.pt z'))) z' (D.ζ (P.pt z')) ^ j *
              LaughlinGap.planarU j z z'‖ ≤ ε := by
  obtain ⟨C, L₁, hC, hL₁, HC⟩ := LaughlinSurface.nsq_le_norm A
  obtain ⟨B₁, hB₁, HB₁⟩ := LaughlinSurface.KerLimit.jet_le_unif (m := 1) le_rfl 1
  set B : ℝ := B₁ * C with hB_def
  have hB : 0 < B := mul_pos hB₁ hC
  set η : ℝ := min 1 (ε / (2 * (2 * B + 1))) with hη_def
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hηε : η * (2 * B + η) + ε / 2 ≤ ε := by
    have h1 : η * (2 * B + 1) ≤ ε / 2 := by
      calc η * (2 * B + 1) ≤ ε / (2 * (2 * B + 1)) * (2 * B + 1) := by gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp
    have h2 : η * (2 * B + η) ≤ η * (2 * B + 1) := by gcongr; exact min_le_left _ _
    linarith
  set r : ℝ := max R₁ 1 with hr_def
  have hr : 0 < r := one_pos.trans_le (le_max_right _ _)
  obtain ⟨Rc, δc, hRc, hδc, -, Hc⟩ :=
    LaughlinSurface.HolLine.jet_compare_aux 1 (m := 1) r le_rfl (ε := η / C) (by positivity)
  obtain ⟨LU, δU, RU, hLU, hδU, hRU, HU⟩ :=
    LaughlinSurface.HolLine.jet_local F2 A (m := 1) le_rfl 1 hR₁ (half_pos hε)
  refine ⟨max (max Rc RU) (r + 2), min δc δU, max L₁ LU, min (1 / 2) δU,
    hRU.trans ((le_max_right _ _).trans (le_max_left _ _)),
    lt_min hδc hδU, hL₁.trans (le_max_left _ _), lt_min (by norm_num) hδU, ?_⟩
  intro S hL hS R δ hR hδ hR₀ hδ₁ D o P
  simp only [max_le_iff] at hL hR₀
  simp only [le_min_iff] at hδ₁
  obtain ⟨hL1, hL2⟩ := hL
  obtain ⟨⟨hR1, hR2⟩, hR4⟩ := hR₀
  obtain ⟨hd1, hd2⟩ := hδ₁
  have hS1 : S.Near (1 / 2) := LaughlinSurface.Planarity.near_weaken (min_le_left _ _) hS
  have hS2 : S.Near δU := LaughlinSurface.Planarity.near_weaken (min_le_right _ _) hS
  have hCU := (HC S hL1 hS1).1
  have hRr : R₁ ≤ r := le_max_left _ _
  have hc_mul : ∀ t : ℝ, η / C * (C * t) = η * t := fun t => by field_simp [hC.ne']
  have hph : ∀ ζ : ℂ, ‖ζ‖ < R₁ →
      ‖P.gauge (D.Q (D.κ (P.pt ζ))) ζ (D.ζ (P.pt ζ))‖ = 1 ∧
      ‖P.rot (D.Q (D.κ (P.pt ζ))) ζ (D.ζ (P.pt ζ))‖ = 1 ∧
      ∀ i ≤ 1, ∀ s : S.U,
        ‖P.jet i ζ (S.toU s).val -
          P.gauge (D.Q (D.κ (P.pt ζ))) ζ (D.ζ (P.pt ζ)) *
            P.rot (D.Q (D.κ (P.pt ζ))) ζ (D.ζ (P.pt ζ)) ^ i *
            ⟪D.u hR.le i (P.pt ζ), s⟫_ℂ‖ ≤ η * ‖s‖ := fun ζ hζ => by
    obtain ⟨hg, hrot, h1⟩ := Hc S.X S.E S.w S.h S.L R δ o (D.o (D.κ (P.pt ζ))) S.L_pos hd1 hR1
      P (D.Q (D.κ (P.pt ζ))) ζ (D.ζ (P.pt ζ)) (hζ.trans_le hRr)
      ((D.ζ_lt _).trans_le (le_max_right _ _)) (D.pt_eq _).symm
    refine ⟨hg, hrot, fun i hi s => ?_⟩
    rw [D.inner_u hR.le, ← hc_mul]
    exact h1 i hi _ (S.toU s).hol _ (by positivity) (hCU s)
  have hbU : ∀ ζ : ℂ, ‖ζ‖ < R₁ → ∀ i ≤ 1, ∀ s : S.U, ‖P.jet i ζ (S.toU s).val‖ ≤ B * ‖s‖ :=
    fun ζ hζ i hi s => by
      rw [hB_def, mul_assoc]
      exact HB₁ i hi S.X S.E S.w S.h S.L R δ o P hδ ζ (by linarith) _ (S.toU s).hol (C * ‖s‖)
        (by positivity) (hCU s)
  refine ⟨fun z hz => (hph z hz).1, fun z hz => (hph z hz).2.1, fun z z' hz hz' j hj => ?_⟩
  obtain ⟨hg_z, -, hph_z⟩ := hph z hz
  obtain ⟨hg_z', hrot_z', hph_z'⟩ := hph z' hz'
  have h1 := LaughlinSurface.KerLimit.line_limit (q := LaughlinGap.planarU j z z') (e' := ε / 2) S.toU
    (by simpa only [one_mul] using S.innerU) P (z := z) (z' := z') (by linarith) (by linarith) j
    (α := P.gauge (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z)))
    (β := P.gauge (D.Q (D.κ (P.pt z'))) z' (D.ζ (P.pt z')) *
      P.rot (D.Q (D.κ (P.pt z'))) z' (D.ζ (P.pt z')) ^ j)
    hg_z (by rw [norm_mul, norm_pow, hg_z', hrot_z', one_pow, one_mul]) hη.le hB.le
    (fun s => by simpa using hph_z 0 (Nat.zero_le 1) s) (hph_z' j hj)
    (hbU z hz 0 (Nat.zero_le 1)) (hbU z' hz' j hj)
    (fun k hk => by
      rw [← LaughlinSurface.HolLine.planarM_one]
      exact HU S.X S.h S.area S.isArea S.geom S.L S.L_pos hL2 S.E S.w hS2 o R δ hR2 hd2 P z z' hz hz'
        k (by simpa only [one_mul] using hk) j hj)
  rw [← mul_assoc] at h1
  exact h1.trans hηε

/-- Helper: `planarChart_rot_ratio` specialized to an explicit `PhysFrame P` satisfying
`explicit_rot_chart_of_physFrame`. -/
private lemma planarChart_rot_ratio_physFrame {R₀ ε : ℝ} (hR₀ : 1 ≤ R₀) (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ {A : ℝ} (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (hR : 1 < R) (hδ : δ ≤ 1 / 2)
        (D : LaughlinSurface.JetData S R δ) {κ : ℝ} (hκ : 1 ≤ κ)
        {N : ℕ} (hN : 1 ≤ N) {Rc R' η η' : ℝ}
        (hRc : R₀ + 2 ≤ Rc) (hR' : κ * κ * (1 + R₀ + 2) + 1 ≤ R')
        (hR'R : R' ≤ R) (hη : η ≤ η₀) (hη' : η' ≤ η₀) {o : S.X}
        (c : LaughlinGap.PlanarChart (D.system hR hδ) (S.geom.dist S.L) κ N Rc η o)
        (P : LaughlinSurface.HolLine.PhysFrame S.w S.h S.L 1 R δ o)
        (hsup : ∀ y, S.geom.dist S.L o y ≤ R' / κ → ∃ ζ : ℂ, ‖ζ‖ < R' ∧ P.pt ζ = y)
        (hkerU : ∀ z z' : ℂ, ‖z‖ < R' → ‖z'‖ < R' → ∀ j ≤ 1,
          ‖⟪D.u hR.le 0 (P.pt z), D.u hR.le j (P.pt z')⟫_ℂ -
            conj (P.gauge (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z))) *
              P.gauge (D.Q (D.κ (P.pt z'))) z' (D.ζ (P.pt z')) *
              P.rot (D.Q (D.κ (P.pt z'))) z' (D.ζ (P.pt z')) ^ j *
              LaughlinGap.planarU j z z'‖ ≤ η')
        (hg : ∀ z : ℂ, ‖z‖ < R' → ‖P.gauge (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z))‖ = 1)
        (hrot : ∀ z : ℂ, ‖z‖ < R' → ‖P.rot (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z))‖ = 1),
        ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < R₀ →
          ∃ w : ℂ, ‖w‖ < R' ∧ P.pt w = c.χ z ∧
            ‖c.rot z - ω * P.rot (D.Q (D.κ (P.pt w))) w (D.ζ (P.pt w))‖ ≤ ε := by
  obtain ⟨η₀, hη₀, H⟩ := planarChart_rot_ratio hR₀ hε
  refine ⟨η₀, hη₀, fun {A} S {R δ} hR hδ D {κ} hκ {N} hN {Rc R' η η'} hRc hR' hR'R hη hη'
    {o} c P hsup hkerU hg hrot => ?_⟩
  classical
  have hR'pos : 0 < R' := by nlinarith [mul_pos (zero_lt_one.trans_le hκ) (zero_lt_one.trans_le hκ)]
  let c' : RotRef (D.system hR hδ) (S.geom.dist S.L) κ R' η' o :=
    { χ := P.pt
      gauge := fun w => if ‖w‖ < R' then P.gauge (D.Q (D.κ (P.pt w))) w (D.ζ (P.pt w)) else 1
      rot := fun w => if ‖w‖ < R' then P.rot (D.Q (D.κ (P.pt w))) w (D.ζ (P.pt w)) else 1
      center := by rw [← P.chi_of_lt (by rw [norm_zero]; linarith), P.chi_zero]
      sup := fun y hy => let ⟨w, hw, heq⟩ := hsup y hy; ⟨w, mem_ball_zero_iff.2 hw, heq⟩
      gauge_norm := fun w => by split_ifs with hw; exact hg w hw; exact norm_one
      rot_norm := fun w => by split_ifs with hw; exact hrot w hw; exact norm_one
      kerU := fun j hj z z' hz hz' => by
        simp only [if_pos hz, if_pos hz']
        exact hkerU z z' hz hz' j hj }
  obtain ⟨ω, hω, Hw⟩ := H hκ hN hRc hR' hη hη' c c'
  refine ⟨ω, hω, fun z hz => ?_⟩
  obtain ⟨w, hw, heq, hclose⟩ := Hw z hz
  exact ⟨w, hw, heq, by simpa only [c', if_pos hw] using hclose⟩

/-! ## `IsKer` combinator for bounded chart-coupling kernels and `Lim` for `phiKer` -/

/-- Multiplying an `IsKer` kernel `f` by a uniformly bounded (`‖φ‖ ≤ 1`) measurable factor `φ`
whose planar limit is a unit phase `Φ` preserves `IsKer` with the same planar kernel `G`
and phase `Φ * Θ`. -/
private theorem isKer_mul_bounded {S : ℕ → LaughlinGap.JetSystem}
    {hS : LaughlinGap.AsymptoticallyPlanar S} {r : ℕ}
    {f : ∀ n, (Fin (r + 1) → (S n).X) → ℂ} {G : (Fin (r + 1) → ℂ) → ℂ}
    {Θ : (Fin (r + 1) → ℂ × ℂ) → ℂ} (h : LaughlinGap.IsKer hS f G Θ)
    {φ : ∀ n, (Fin (r + 1) → (S n).X) → ℂ} {Φ : (Fin (r + 1) → ℂ × ℂ) → ℂ}
    (hφ_m : ∀ n, Measurable (φ n))
    (hφ_le : ∀ n q, ‖φ n q‖ ≤ 1)
    (hΦ_u : ∀ t, LaughlinGap.UnitPhase t → ‖Φ t‖ = 1)
    (hφ_lim : LaughlinGap.Lim hS φ (fun _ => 1) Φ) :
    LaughlinGap.IsKer hS (fun n q => φ n q * f n q) G (fun t => Φ t * Θ t) := by
  refine ⟨⟨fun n => (hφ_m n).mul (h.loc.1 n), fun m => ?_⟩, h.locP, ?_,
    fun t ht => by rw [norm_mul, hΦ_u t ht, h.unit t ht, one_mul]⟩
  · obtain ⟨C, hC0, hC⟩ := h.loc.2 m
    refine ⟨C, hC0, fun n q a b => ?_⟩
    rw [norm_mul]
    calc ‖φ n q‖ * ‖f n q‖ ≤ 1 * ‖f n q‖ := mul_le_mul_of_nonneg_right (hφ_le n q) (norm_nonneg _)
      _ = ‖f n q‖ := one_mul _
      _ ≤ _ := hC n q a b
  · intro R₀ ε hε
    obtain ⟨D, hD0, hD⟩ := h.locP.bound LaughlinGap.plane_geo
    set η : ℝ := ε / (D + 2) with hη_def
    have hη : 0 < η := by positivity
    filter_upwards [h.lim R₀ η hη, hφ_lim R₀ η hη] with R hR1 hR2
    filter_upwards [hR1, hR2] with p hp1 hp2
    filter_upwards [hp1, hp2] with n hn1 hn2 o c z hz
    have e1 := hn1 o c z hz
    have e2 := hn2 o c z hz
    rw [mul_one] at e2
    have hGz : ‖G z‖ ≤ D := hD () z
    have hΘ : ‖Θ (c.phase z)‖ = 1 := h.unit _ (c.phase_unit z)
    have hφ1 : ‖φ n fun a => c.χ (z a)‖ ≤ 1 := hφ_le n _
    have hsplit : φ n (fun a => c.χ (z a)) * f n (fun a => c.χ (z a)) -
        Φ (c.phase z) * Θ (c.phase z) * G z =
        φ n (fun a => c.χ (z a)) * (f n (fun a => c.χ (z a)) - Θ (c.phase z) * G z) +
        (φ n (fun a => c.χ (z a)) - Φ (c.phase z)) * (Θ (c.phase z) * G z) := by ring
    rw [hsplit]
    calc _ ≤ ‖φ n (fun a => c.χ (z a)) * (f n (fun a => c.χ (z a)) - Θ (c.phase z) * G z)‖ +
            ‖(φ n (fun a => c.χ (z a)) - Φ (c.phase z)) * (Θ (c.phase z) * G z)‖ := norm_add_le _ _
      _ ≤ 1 * η + η * (1 * D) := by
          rw [norm_mul, norm_mul, norm_mul, hΘ]
          exact add_le_add
            (mul_le_mul hφ1 e1 (norm_nonneg _) zero_le_one)
            (mul_le_mul e2 (by rw [one_mul, one_mul]; exact hGz) (by positivity) hη.le)
      _ = η * (D + 1) := by ring
      _ ≤ η * (D + 2) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = ε := by rw [hη_def]; field_simp [show D + 2 ≠ 0 by linarith]

/-- `Lim` convergence of `phiKer` along any sequence extracted from a `PlanarFamily`. -/
private lemma phiKer_lim {F2 : LaughlinSurface.DbarL2Estimate} {A N Cχ : ℝ}
    (PF : PlanarFamily F2 A) (hN : 0 ≤ N) (hCχ : 0 ≤ Cχ) (k : ℕ)
    {q : ℕ → ℕ} (hqn : ∀ n, q n ≥ n)
    {S : ℕ → LaughlinSurface.SurfaceModel A}
    (hL : ∀ n, PF.L₀ (q n) ≤ (S n).L) (hS : ∀ n, (S n).Near (PF.δ₀ (q n)))
    (D : ∀ n, LaughlinSurface.JetData (S n) (PF.R (q n)) (PF.δ (q n)))
    (cov : ∀ n, UniformCover (S n) N Cχ)
    (P_up : ∀ n, LaughlinGap.PlanarUpTo PF.CU PF.CV PF.Cg PF.κ (q n)
      ((D n).system (PF.hR (q n)) (PF.hδ (q n))))
    (hPd : ∀ n, (P_up n).d = (S n).geom.dist (S n).L)
    {r : ℕ} (i₀ i₁ : Fin r) :
    LaughlinGap.Lim
      (S := fun n => (D n).system (PF.hR (q n)) (PF.hδ (q n)))
      (LaughlinGap.asymptoticallyPlanar_of_upTo PF.hκ (fun n => planarUpTo_mono (hqn n) (P_up n)))
      (fun n x => phiKer (S n) (D n) (cov n) k (x i₀) (x i₁))
      (fun _ => 1)
      (fun t => conj (rotPow k (conj (t i₀).2)) * rotPow k (conj (t i₁).2)) := by
  intro R₀ ε hε
  set R₀' : ℝ := max R₀ 1 with hR₀'_def
  have hR₀' : 1 ≤ R₀' := le_max_right _ _
  have hκ : 1 ≤ PF.κ := PF.hκ
  set R' : ℝ := PF.κ * PF.κ * (1 + R₀' + 2) + 2 with hR'_def
  have hR'_ge : PF.κ * PF.κ * (1 + R₀' + 2) + 1 ≤ R' := by linarith
  have hR'_one : 1 ≤ R' := by
    have : 1 ≤ PF.κ * PF.κ := one_le_mul_of_one_le_of_one_le hκ hκ
    nlinarith
  have hR'_pos : 0 < R' := by linarith
  set ε_rot : ℝ := ε / (8 * ((k + 1 : ℕ) : ℝ)) with hε_rot_def
  have hε_rot : 0 < ε_rot := by positivity
  obtain ⟨η₀, hη₀, Hrot⟩ := planarChart_rot_ratio_physFrame hR₀' hε_rot
  obtain ⟨R_e, δ_e, L_e, δ₀_e, hR_e, hδ_e, hL_e, hδ₀_e, Hexpl⟩ :=
    explicit_rot_chart_of_physFrame F2 A hR'_pos hη₀
  obtain ⟨L_p, δ_p, hL_p, hδ_p, Hphi⟩ :=
    physFrame_phiKer_limit A N Cχ hN hCχ k hR'_one (half_pos hε)
  filter_upwards [eventually_ge_atTop (R₀' + 2)] with R hR_big
  have hp_ev : ∀ᶠ p : ℕ in atTop, 1 ≤ p ∧ 1 / ((p : ℝ) + 1) ≤ η₀ :=
    (eventually_ge_atTop 1).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hη₀)
  filter_upwards [hp_ev] with p ⟨hp1, hpη⟩
  have hn_R : ∀ᶠ n : ℕ in atTop, max (2 * R' + 1) R_e ≤ (n : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop _
  have hn_L : ∀ᶠ n : ℕ in atTop, max L_e L_p ≤ (n : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop _
  have hn_δ : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ min (min δ_e δ_p) (min δ₀_e (1 / 4)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
      (lt_min (lt_min hδ_e hδ_p) (lt_min hδ₀_e (by norm_num)))
  filter_upwards [hn_R, hn_L, hn_δ] with n hnR hnL hnδ o c z hz
  have hqn_real : (n : ℝ) + 1 ≤ (q n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (hqn n) 1
  have hinv_le : 1 / ((q n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hqn_real
  have hR_qn : max (2 * R' + 1) R_e ≤ PF.R (q n) := hnR.trans (hqn_real.trans (PF.hR_ge (q n)))
  have hL_qn : max L_e L_p ≤ (S n).L := hnL.trans (hqn_real.trans ((PF.hL₀_ge (q n)).trans (hL n)))
  have hδ_qn : PF.δ (q n) ≤ min (min δ_e δ_p) (min δ₀_e (1 / 4)) :=
    (PF.hδ_le (q n)).trans (hinv_le.trans hnδ)
  have hδ₀_qn : PF.δ₀ (q n) ≤ δ₀_e :=
    (PF.hδ₀_le (q n)).trans (hinv_le.trans (hnδ.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hR'_le_R : R' ≤ PF.R (q n) := hR_e.trans ((le_max_right _ _).trans hR_qn)
  have h2R'_le_R : 2 * R' + 1 ≤ PF.R (q n) := (le_max_left _ _).trans hR_qn
  have hRe_le_R : R_e ≤ PF.R (q n) := (le_max_right _ _).trans hR_qn
  have hδe_le : PF.δ (q n) ≤ δ_e := hδ_qn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδp_le : PF.δ (q n) ≤ δ_p := hδ_qn.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ4_le : PF.δ (q n) ≤ 1 / 4 := hδ_qn.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSn_e : (S n).Near δ₀_e := LaughlinSurface.Planarity.near_weaken hδ₀_qn (hS n)
  obtain ⟨P, hP_sup⟩ := PF.frames_sup (q n) (S n) (hL n) (hS n) o
  obtain ⟨hg_P, hrot_P, hkerU_P⟩ := Hexpl (S n) ((le_max_left _ _).trans hL_qn) hSn_e
    (PF.R (q n)) (PF.δ (q n)) (PF.hR (q n)) (PF.hδ (q n)) hRe_le_R hδe_le (D n) o P
  -- Rewrite c's distance metric from hap.d n = (P_up n).d to (S n).geom.dist (S n).L
  have hd_eq : (LaughlinGap.asymptoticallyPlanar_of_upTo PF.hκ
      (fun m => planarUpTo_mono (hqn m) (P_up m))).d n = (S n).geom.dist (S n).L := hPd n
  have hcast : ∀ {d₁ d₂ : ((D n).system (PF.hR (q n)) (PF.hδ (q n))).X →
      ((D n).system (PF.hR (q n)) (PF.hδ (q n))).X → ℝ} (h : d₁ = d₂)
      (c' : LaughlinGap.PlanarChart ((D n).system (PF.hR (q n)) (PF.hδ (q n))) d₁ PF.κ p R (1 / ((p : ℝ) + 1)) o),
      (h ▸ c').χ = c'.χ ∧ (h ▸ c').rot = c'.rot := by
    rintro d₁ _ rfl c'; exact ⟨rfl, rfl⟩
  let c_s : LaughlinGap.PlanarChart ((D n).system (PF.hR (q n)) (PF.hδ (q n)))
      ((S n).geom.dist (S n).L) PF.κ p R (1 / ((p : ℝ) + 1)) o := hd_eq ▸ c
  have hc_χ : ∀ ζ, c_s.χ ζ = c.χ ζ := fun ζ => congrFun (hcast hd_eq c).1 ζ
  have hc_rot : ∀ ζ, c_s.rot ζ = c.rot ζ := fun ζ => congrFun (hcast hd_eq c).2 ζ
  obtain ⟨ω, hω_n, Hw⟩ := Hrot (S n) (PF.hR (q n)) (PF.hδ (q n)) (D n) hκ hp1 hR_big hR'_ge
    hR'_le_R hpη le_rfl c_s P (hP_sup R' hR'_pos hR'_le_R) hkerU_P hg_P hrot_P
  obtain ⟨w₀, hw₀, heq₀, hrot₀⟩ := Hw (z i₀) ((hz i₀).trans_le (le_max_left _ _))
  obtain ⟨w₁, hw₁, heq₁, hrot₁⟩ := Hw (z i₁) ((hz i₁).trans_le (le_max_left _ _))
  rw [hc_χ] at heq₀ heq₁
  rw [hc_rot] at hrot₀ hrot₁
  set rz₀ := P.rot ((D n).Q ((D n).κ (P.pt w₀))) w₀ ((D n).ζ (P.pt w₀))
  set rz₁ := P.rot ((D n).Q ((D n).κ (P.pt w₁))) w₁ ((D n).ζ (P.pt w₁))
  have hphi_P : ‖phiKer (S n) (D n) (cov n) k (c.χ (z i₀)) (c.χ (z i₁)) -
      conj (rotPow k (conj rz₀)) * rotPow k (conj rz₁)‖ ≤ ε / 2 := by
    rw [← heq₀, ← heq₁]
    exact Hphi (S n) ((le_max_right _ _).trans hL_qn) (PF.R (q n)) (PF.δ (q n))
      (PF.hR (q n)).le hδ4_le h2R'_le_R hδp_le (D n) (cov n) o P w₀ w₁ hw₀ hw₁
  have hrz₀_n : ‖rz₀‖ = 1 := hrot_P w₀ hw₀
  have hrz₁_n : ‖rz₁‖ = 1 := hrot_P w₁ hw₁
  -- Cancel the constant rotation ω in conj (rotPow k (conj (ω * rz₀))) * rotPow k (conj (ω * rz₁))
  have hω_cancel : conj (rotPow k (conj (ω * rz₀))) * rotPow k (conj (ω * rz₁)) =
      conj (rotPow k (conj rz₀)) * rotPow k (conj rz₁) := by
    simp only [map_mul, rotPow_mul]
    have hω1 : conj (rotPow k (conj ω)) * rotPow k (conj ω) = 1 := by
      rw [Complex.conj_mul', norm_rotPow k (by rw [RCLike.norm_conj, hω_n])]; simp
    linear_combination (conj (rotPow k (conj rz₀)) * rotPow k (conj rz₁)) * hω1
  have hphase_diff : ‖conj (rotPow k (conj (c.rot (z i₀)))) * rotPow k (conj (c.rot (z i₁))) -
      conj (rotPow k (conj rz₀)) * rotPow k (conj rz₁)‖ ≤ ε / 2 := by
    rw [← hω_cancel]
    set a₁ := conj (rotPow k (conj (c.rot (z i₀))))
    set a₂ := conj (rotPow k (conj (ω * rz₀)))
    set b₁ := rotPow k (conj (c.rot (z i₁)))
    set b₂ := rotPow k (conj (ω * rz₁))
    have ha1 : ‖a₁‖ = 1 := by rw [RCLike.norm_conj, norm_rotPow k (by rw [RCLike.norm_conj, c.rot_norm])]
    have hb2 : ‖b₂‖ = 1 := norm_rotPow k (by rw [RCLike.norm_conj, norm_mul, hω_n, hrz₁_n, mul_one])
    have e : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
    rw [e]
    have ha_le : ‖a₁ - a₂‖ ≤ ((k + 1 : ℕ) : ℝ) * ε_rot := by
      rw [← map_sub, RCLike.norm_conj]
      refine (norm_rotPow_sub_le k (by rw [RCLike.norm_conj, c.rot_norm])
        (by rw [RCLike.norm_conj, norm_mul, hω_n, hrz₀_n, mul_one])).trans ?_
      rw [← map_sub, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left hrot₀ (Nat.cast_nonneg _)
    have hb_le : ‖b₁ - b₂‖ ≤ ((k + 1 : ℕ) : ℝ) * ε_rot := by
      refine (norm_rotPow_sub_le k (by rw [RCLike.norm_conj, c.rot_norm])
        (by rw [RCLike.norm_conj, norm_mul, hω_n, hrz₁_n, mul_one])).trans ?_
      rw [← map_sub, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left hrot₁ (Nat.cast_nonneg _)
    have hcalc : 2 * ((k + 1 : ℕ) : ℝ) * ε_rot = ε / 4 := by
      rw [hε_rot_def]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk1]; ring
    calc ‖a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂‖
        ≤ ‖a₁ * (b₁ - b₂)‖ + ‖(a₁ - a₂) * b₂‖ := norm_add_le _ _
      _ = ‖b₁ - b₂‖ + ‖a₁ - a₂‖ := by rw [norm_mul, norm_mul, ha1, hb2, one_mul, mul_one]
      _ ≤ ((k + 1 : ℕ) : ℝ) * ε_rot + ((k + 1 : ℕ) : ℝ) * ε_rot := add_le_add hb_le ha_le
      _ = ε / 4 := by linarith
      _ ≤ ε / 2 := by linarith
  rw [mul_one]
  change ‖phiKer (S n) (D n) (cov n) k (c.χ (z i₀)) (c.χ (z i₁)) -
    conj (rotPow k (conj (c.rot (z i₀)))) * rotPow k (conj (c.rot (z i₁)))‖ ≤ ε
  have htri : phiKer (S n) (D n) (cov n) k (c.χ (z i₀)) (c.χ (z i₁)) -
      conj (rotPow k (conj (c.rot (z i₀)))) * rotPow k (conj (c.rot (z i₁))) =
      (phiKer (S n) (D n) (cov n) k (c.χ (z i₀)) (c.χ (z i₁)) -
        conj (rotPow k (conj rz₀)) * rotPow k (conj rz₁)) -
      (conj (rotPow k (conj (c.rot (z i₀)))) * rotPow k (conj (c.rot (z i₁))) -
        conj (rotPow k (conj rz₀)) * rotPow k (conj rz₁)) := by ring
  rw [htri]
  exact (norm_sub_le _ _).trans (by linarith)

/-! ## `IsKer` for `swapGKer - ⟪v_0, v_0⟫` and `swapMKer - ∑_{a ≤ m} ell k a * 12 * gram3` -/

private lemma swapGKer_sub_V_isKer {F2 : LaughlinSurface.DbarL2Estimate} {A N Cχ : ℝ}
    (PF : PlanarFamily F2 A) (hN : 0 ≤ N) (hCχ : 0 ≤ Cχ) (k : ℕ)
    {q : ℕ → ℕ} (hqn : ∀ n, q n ≥ n)
    {S : ℕ → LaughlinSurface.SurfaceModel A}
    (hL : ∀ n, PF.L₀ (q n) ≤ (S n).L) (hS : ∀ n, (S n).Near (PF.δ₀ (q n)))
    (D : ∀ n, LaughlinSurface.JetData (S n) (PF.R (q n)) (PF.δ (q n)))
    (cov : ∀ n, UniformCover (S n) N Cχ)
    (P_up : ∀ n, LaughlinGap.PlanarUpTo PF.CU PF.CV PF.Cg PF.κ (q n)
      ((D n).system (PF.hR (q n)) (PF.hδ (q n))))
    (hPd : ∀ n, (P_up n).d = (S n).geom.dist (S n).L) :
    let T := fun n => (D n).system (PF.hR (q n)) (PF.hδ (q n))
    let hap := LaughlinGap.asymptoticallyPlanar_of_upTo PF.hκ (fun n => planarUpTo_mono (hqn n) (P_up n))
    LaughlinGap.IsKer (S := T) hap
      (fun n (x : Fin 2 → (T n).X) => swapGKer (S n) (D n) (PF.hR (q n)) (cov n) k (x 0) (x 1) -
        ⟪(T n).v 0 (x 0), (T n).v 0 (x 1)⟫_ℂ)
      (fun _ => 0)
      (fun t => conj ((t 0).1 ^ 2 * (t 0).2) * (t 1).1 ^ 2 * (t 1).2 ^ (0 + 1)) := by
  intro T hap
  let Θk : (Fin 2 → ℂ × ℂ) → ℂ := fun t =>
    conj ((t 0).1 ^ 2 * (t 0).2 ^ k) * ((t 1).1 ^ 2 * (t 1).2 ^ k)
  have hΘk_u : ∀ t, LaughlinGap.UnitPhase t → ‖Θk t‖ = 1 := fun t ht => by
    simp [Θk, (ht 0).1, (ht 0).2, (ht 1).1, (ht 1).2]
  have hpair : ∀ i ∈ range (k + 1), ∀ i' ∈ range (k + 1),
      LaughlinGap.IsKer (S := T) hap
        (fun n x => ((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
          (T n).KU i i' (x 0) (x 1) * (T n).KU (k - i) (k - i') (x 0) (x 1))
        (fun z => ((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
          LaughlinGap.planarK i i' (z 0) (z 1) * LaughlinGap.planarK (k - i) (k - i') (z 0) (z 1))
        Θk := by
    intro i hi i' hi'
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hi'k : i' ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
    have hmul := ((LaughlinGap.IsKer.KU (hS := hap) i i').mul
      (LaughlinGap.IsKer.KU (hS := hap) (k - i) (k - i'))
      (id : Fin 2 → Fin 2) id (fun a => Or.inl ⟨a, rfl⟩) ⟨(0 : Fin 2), (0 : Fin 2), rfl⟩).const_mul
        ((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ)
    refine hmul.congr (fun n x => by simp only [T, id_eq]; ring)
      (fun z => by simp only [id_eq]; ring) fun t _ => ?_
    simp only [Θk, id_eq, map_mul, map_pow]
    have e1 : conj (t 0).2 ^ i * conj (t 0).2 ^ (k - i) = conj (t 0).2 ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hik]
    have e2 : (t 1).2 ^ i' * (t 1).2 ^ (k - i') = (t 1).2 ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hi'k]
    linear_combination (-(conj (t 0).1 ^ 2 * (t 1).1 ^ 2 * ((t 1).2 ^ i' * (t 1).2 ^ (k - i')))) * e1 -
      (conj (t 0).1 ^ 2 * (t 1).1 ^ 2 * conj (t 0).2 ^ k) * e2
  have hsum := LaughlinGap.IsKer.sum (range (k + 1)) hΘk_u fun i hi =>
    LaughlinGap.IsKer.sum (range (k + 1)) hΘk_u fun i' hi' => hpair i hi i' hi'
  have hphi_m : ∀ n, Measurable fun x : Fin 2 → (T n).X => phiKer (S n) (D n) (cov n) k (x 0) (x 1) :=
    fun n => measurable_phiKer (S n) (PF.hR (q n)).le (D n) (cov n) k
  have hG_ker := isKer_mul_bounded hsum hphi_m
    (fun n x => norm_phiKer_le_one (S n) (D n) (cov n) k (x 0) (x 1))
    (fun t ht => by
      rw [norm_mul, RCLike.norm_conj,
        norm_rotPow k (by rw [RCLike.norm_conj, (ht 0).2]),
        norm_rotPow k (by rw [RCLike.norm_conj, (ht 1).2]), mul_one])
    (phiKer_lim PF hN hCχ k hqn hL hS D cov P_up hPd (r := 2) 0 1)
  have hG_eq : LaughlinGap.IsKer (S := T) hap
      (fun n (x : Fin 2 → (T n).X) => swapGKer (S n) (D n) (PF.hR (q n)) (cov n) k (x 0) (x 1))
      (fun (z : Fin 2 → ℂ) => LaughlinGap.planarV 0 (z 0) (z 1))
      (fun t => conj ((t 0).1 ^ 2 * (t 0).2) * (t 1).1 ^ 2 * (t 1).2 ^ (0 + 1)) := by
    refine hG_ker.congr (fun n x => ?_) (fun z => (planarG_eq_planarV k (z 0) (z 1)).symm)
      fun t ht => ?_
    · unfold swapGKer
      exact congrArg (phiKer (S n) (D n) (cov n) k (x 0) (x 1) * ·)
        (inner_phiVec (S n) (D n) (PF.hR (q n)) k (x 0) (x 1))
    · simp only [Θk, map_mul, map_pow, zero_add, pow_one]
      have e1 := conj_rotPow_mul_conj_pow k (ht 0).2
      have e2 := rotPow_mul_pow k (ht 1).2
      linear_combination
        (-(conj (t 0).1 ^ 2 * (t 1).1 ^ 2 * (rotPow k (conj (t 1).2) * (t 1).2 ^ k))) * e1 -
        (conj (t 0).1 ^ 2 * (t 1).1 ^ 2 * conj (t 0).2) * e2
  exact (hG_eq.sub (LaughlinGap.IsKer.V (hS := hap) 0)).congr
    (fun _ _ => rfl) (fun z => by ring) fun _ _ => rfl

/-- Remainder kernel for `swapMKer - ∑_{a ≤ m} ell k a * 12 * gram3`. -/
private def swapRest (k m : ℕ) (a : Fin 4 → ℂ) : ℂ :=
  4 * ∑' b : ℕ, (ell k (b + (m + 1)) : ℂ) * LaughlinGap.planarR3 (b + (m + 1)) (a 0) (a 1) (a 2) (a 3)

private lemma swapRest_le (k m : ℕ) (a : Fin 4 → ℂ) :
    ‖swapRest k m a‖ₑ ≤
      ∑' b : ℕ, 4 * ‖(ell k (b + (m + 1)) : ℂ)‖ₑ *
        ‖LaughlinGap.planarR3 (b + (m + 1)) (a 0) (a 1) (a 2) (a 3)‖ₑ := by
  unfold swapRest
  rw [enorm_mul, ← ofReal_norm, Complex.norm_ofNat, ENNReal.ofReal_ofNat]
  refine le_trans (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  rw [enorm_mul, mul_assoc]

private lemma ell_series_ne_top (k : ℕ) (C : ℝ) (N : ℕ) :
    ∑' z : ℕ, 4 * ‖(ell k z : ℂ)‖ₑ * ENNReal.ofReal (C * ((z : ℝ) + 1) ^ N) ≠ ∞ := by
  set r : ℝ := (1 + 1 / ((k : ℝ) + 2))⁻¹ with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (inv_lt_one_iff₀.2 (Or.inr (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])))
  have hnorm_r : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hs : Summable fun z : ℕ =>
      16 * Real.exp 3 * |C| * (((z + 1 : ℕ) : ℝ) ^ N * r ^ (z + 1)) :=
    ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) N hnorm_r)).mul_left _
  -- Note r ^ (z + 1) = r * r ^ z, so multiply by r⁻¹!
  have hs' : Summable fun z : ℕ =>
      (16 * Real.exp 3 * |C| * r⁻¹) * (((z + 1 : ℕ) : ℝ) ^ N * r ^ (z + 1)) := by
    have h1 := hs.mul_left r⁻¹
    exact h1.congr fun z => by ring
  have hnn : ∀ z : ℕ, 0 ≤ (16 * Real.exp 3 * |C| * r⁻¹) * (((z + 1 : ℕ) : ℝ) ^ N * r ^ (z + 1)) :=
    fun z => by positivity
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' z : ℕ,
      (16 * Real.exp 3 * |C| * r⁻¹) * (((z + 1 : ℕ) : ℝ) ^ N * r ^ (z + 1)))) ENNReal.ofReal_ne_top ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hnn hs']
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [← ofReal_norm, show (4 : ENNReal) = ENNReal.ofReal 4 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hr_ne : r ≠ 0 := by positivity
  have hell := abs_ell_le_cauchy k z
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : 4 * |ell k z| * (C * ((z : ℝ) + 1) ^ N) ≤
      4 * (4 * Real.exp 3 * r ^ z) * (|C| * ((z : ℝ) + 1) ^ N) := by
    rcases le_or_gt 0 C with hC | hC
    · rw [abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hell (by norm_num)) (by positivity)
    · have hle0 : 4 * |ell k z| * (C * ((z : ℝ) + 1) ^ N) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg hC.le (by positivity))
      exact hle0.trans (by positivity)
  refine h1.trans (le_of_eq ?_)
  push_cast
  rw [pow_succ']
  field_simp [hr_ne]
  ring

private lemma swapMKer_sub_sum_isKer {F2 : LaughlinSurface.DbarL2Estimate} {A N Cχ : ℝ}
    (PF : PlanarFamily F2 A) (hN : 0 ≤ N) (hCχ : 0 ≤ Cχ) (k m : ℕ)
    {q : ℕ → ℕ} (hqn : ∀ n, q n ≥ n)
    {S : ℕ → LaughlinSurface.SurfaceModel A}
    (hL : ∀ n, PF.L₀ (q n) ≤ (S n).L) (hS : ∀ n, (S n).Near (PF.δ₀ (q n)))
    (D : ∀ n, LaughlinSurface.JetData (S n) (PF.R (q n)) (PF.δ (q n)))
    (cov : ∀ n, UniformCover (S n) N Cχ)
    (P_up : ∀ n, LaughlinGap.PlanarUpTo PF.CU PF.CV PF.Cg PF.κ (q n)
      ((D n).system (PF.hR (q n)) (PF.hδ (q n))))
    (hPd : ∀ n, (P_up n).d = (S n).geom.dist (S n).L) :
    let T := fun n => (D n).system (PF.hR (q n)) (PF.hδ (q n))
    let hap := LaughlinGap.asymptoticallyPlanar_of_upTo PF.hκ (fun n => planarUpTo_mono (hqn n) (P_up n))
    LaughlinGap.IsKer (S := T) hap
      (fun n x => swapMKer (S n) (D n) (PF.hR (q n)) (PF.hδ (q n)) (cov n) k (x 0, x 1) (x 2, x 3) -
        ∑ a ∈ range (m + 1), (ell k a : ℂ) * (12 * LaughlinGap.gram3 (T n) a a a (x 0, x 1) (x 2, x 3)))
      (swapRest k m) LaughlinGap.phase3 := by
  intro T hap
  let Θk : (Fin 4 → ℂ × ℂ) → ℂ := fun t =>
    conj ((t 0).1 ^ 2 * (t 0).2 ^ k * (t 1).1) * ((t 2).1 ^ 2 * (t 2).2 ^ k * (t 3).1)
  have hΘk_u : ∀ t, LaughlinGap.UnitPhase t → ‖Θk t‖ = 1 := fun t ht => by
    simp [Θk, (ht 0).1, (ht 0).2, (ht 1).1, (ht 2).1, (ht 2).2, (ht 3).1]
  have hterm : ∀ a ∈ range (k + 1), ∀ b ∈ range (k + 1),
      LaughlinGap.IsKer (S := T) hap
        (fun n x => ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
          LaughlinGap.term3 (T n) a b (k - a) (k - b) (x 0, x 1) (x 2, x 3))
        (fun z => ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ) *
          (LaughlinGap.planarK a b (z 0) (z 2) *
            LaughlinGap.planarU (k - b) (z 1) (z 2) *
            conj (LaughlinGap.planarU (k - a) (z 3) (z 0))))
        Θk := by
    intro a ha b hb
    have hak : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hbk : b ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    have h1 := ((((LaughlinGap.IsKer.KU (hS := hap) a b).mul (LaughlinGap.IsKer.U (k - b))
      (![0, 2] : Fin 2 → Fin 3) ![1, 2] (by decide) (by decide)).mul
      (LaughlinGap.IsKer.U (k - a)).cconj (![0, 1, 2] : Fin 3 → Fin 4) ![3, 0]
      (by decide) (by decide)).const_mul ((swapCoeff k a * swapCoeff k b : ℝ) : ℂ))
    refine h1.congr (fun _ _ => rfl) (fun _ => rfl) fun t _ => ?_
    change _ = conj ((t 0).1 * (t 0).2 ^ a) * ((t 2).1 * (t 2).2 ^ b) *
      (conj (t 1).1 * (t 2).1 * (t 2).2 ^ (k - b)) *
      conj (conj (t 3).1 * (t 0).1 * (t 0).2 ^ (k - a))
    have e1 : conj (t 0).2 ^ a * conj (t 0).2 ^ (k - a) = conj (t 0).2 ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hak]
    have e2 : (t 2).2 ^ b * (t 2).2 ^ (k - b) = (t 2).2 ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hbk]
    simp only [Θk, map_mul, map_pow, Complex.conj_conj]
    linear_combination
      (-(conj (t 0).1 ^ 2 * conj (t 1).1 * (t 2).1 ^ 2 * (t 3).1 * ((t 2).2 ^ b * (t 2).2 ^ (k - b)))) * e1 -
      (conj (t 0).1 ^ 2 * conj (t 1).1 * (t 2).1 ^ 2 * (t 3).1 * conj (t 0).2 ^ k) * e2
  have hsum := (LaughlinGap.IsKer.sum (range (k + 1)) hΘk_u fun a ha =>
    LaughlinGap.IsKer.sum (range (k + 1)) hΘk_u fun b hb => hterm a ha b hb).const_mul 4
  have hphi_m : ∀ n, Measurable fun x : Fin 4 → (T n).X => phiKer (S n) (D n) (cov n) k (x 0) (x 2) := fun n => by
    have hproj : Measurable fun x : Fin 4 → (T n).X => (![x 0, x 2] : Fin 2 → (S n).X) := by
      refine measurable_pi_iff.2 fun a => ?_
      fin_cases a
      · exact measurable_pi_apply 0
      · exact measurable_pi_apply 2
    exact (measurable_phiKer (S n) (PF.hR (q n)).le (D n) (cov n) k).comp hproj
  have hM_ker := isKer_mul_bounded hsum hphi_m
    (fun n x => norm_phiKer_le_one (S n) (D n) (cov n) k (x 0) (x 2))
    (fun t ht => by
      rw [norm_mul, RCLike.norm_conj,
        norm_rotPow k (by rw [RCLike.norm_conj, (ht 0).2]),
        norm_rotPow k (by rw [RCLike.norm_conj, (ht 2).2]), mul_one])
    (phiKer_lim PF hN hCχ k hqn hL hS D cov P_up hPd (r := 4) 0 2)
  have hM_eq : LaughlinGap.IsKer (S := T) hap
      (fun n x => swapMKer (S n) (D n) (PF.hR (q n)) (PF.hδ (q n)) (cov n) k (x 0, x 1) (x 2, x 3))
      (fun z => 4 * planarSwap k (z 0) (z 1) (z 2) (z 3)) LaughlinGap.phase3 := by
    refine hM_ker.congr (fun n x => by
        unfold swapMKer
        rw [← mul_assoc, mul_comm _ (4 : ℂ)]
        rfl)
      (fun z => by
        unfold planarSwap
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
      fun t ht => ?_
    simp only [LaughlinGap.phase3, Θk, map_mul, map_pow]
    have e1 := conj_rotPow_mul_conj_pow k (ht 0).2
    have e2 := rotPow_mul_pow k (ht 2).2
    linear_combination
      (-(conj (t 0).1 ^ 2 * conj (t 1).1 * (t 2).1 ^ 2 * (t 3).1 *
        (rotPow k (conj (t 2).2) * (t 2).2 ^ k))) * e1 -
      (conj (t 0).1 ^ 2 * conj (t 1).1 * (t 2).1 ^ 2 * (t 3).1 * conj (t 0).2) * e2
  have hsub := hM_eq.sub (LaughlinGap.IsKer.sum (range (m + 1)) LaughlinGap.phase3_unit fun a _ =>
    ((LaughlinGap.IsKer.gram3_diag (hS := hap) a).const_mul 12).const_mul (ell k a : ℂ))
  refine hsub.congr (fun _ _ => rfl) (fun z => ?_) fun _ _ => rfl
  -- Identify 4 * planarSwap k - ∑_{a ≤ m} ell k a * (12 * (1/3 * planarR3 a)) = swapRest k m z
  have hhs := planarSwap_hasSum k (z 0) (z 1) (z 2) (z 3)
  have hsplit := hhs.summable.sum_add_tsum_nat_add (m + 1)
  rw [hhs.tsum_eq] at hsplit
  unfold swapRest
  have hsum_eq : ∑ a ∈ range (m + 1),
      (ell k a : ℂ) * (12 * (1 / 3 * LaughlinGap.planarR3 a (z 0) (z 1) (z 2) (z 3))) =
      4 * ∑ a ∈ range (m + 1), (ell k a : ℂ) * LaughlinGap.planarR3 a (z 0) (z 1) (z 2) (z 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsum_eq, ← hsplit]
  ring

/-! ## Lemma 4 (`lem:swap`) -/

/-- The `PlanarFamily` form of Lemma 4 (`lem:swap`) for a fixed uniform cover `cov`,
establishing `‖swapG - 1‖ ≤ ε` and `|E_3(swapM) - ∑_{a ≤ m} ℓ_{k,a} r3 a| ≤ ε H`
for the `ε,m`-independent operators `swapG` and `swapM`. -/
theorem lemma_4_swap_at_pf_cov {F2 : LaughlinSurface.DbarL2Estimate} {A : ℝ}
    (PF : PlanarFamily F2 A) {N_c Cχ : ℝ} (hN_c : 0 ≤ N_c) (hCχ : 0 ≤ Cχ)
    (cov : ∀ S : LaughlinSurface.SurfaceModel A, UniformCover S N_c Cχ)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ q : ℕ in atTop,
      ∀ S : LaughlinSurface.SurfaceModel A, PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
        ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q),
          ‖swapG S D (PF.hR q) (PF.hδ q) (cov S) k - 1‖ ≤ ε ∧
          ∀ ψ : S.F,
            |(⟪ψ, S.E3 (swapM S D (PF.hR q) (PF.hδ q) (cov S) k) ψ⟫_ℂ).re -
              ∑ a ∈ Finset.range (m + 1), ell k a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ| ≤
                ε * (⟪ψ, S.H ψ⟫_ℂ).re := by
  -- 1. Uniform cutoff m₀ depending ONLY on PF.CU 0 0, k, and ε
  obtain ⟨C, N_r, hCN⟩ := LaughlinGap.planarR3_bound
  set M : ℝ := √|PF.CU 0 0| with hM_def
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  set δ₃ : ℝ := ε / (2 * (M ^ 2 + 1)) with hδ₃_def
  have hδ₃ : 0 < δ₃ := by positivity
  have ht := ENNReal.tendsto_sum_nat_add _ (ell_series_ne_top k C N_r)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1
    (ht.eventually_le_const (show (0 : ENNReal) < ENNReal.ofReal δ₃ by simpa using hδ₃))
  -- 2. Eventually in q, ‖swapG - 1‖ ≤ ε (independent of m!)
  have hq_G : ∀ᶠ q : ℕ in atTop,
      ∀ S : LaughlinSurface.SurfaceModel A, PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
        ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q),
          ‖swapG S D (PF.hR q) (PF.hδ q) (cov S) k - 1‖ ≤ ε := by
    by_contra hnot
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ q ≥ n, ∃ (S : LaughlinSurface.SurfaceModel A)
        (_ : PF.L₀ q ≤ S.L) (_ : S.Near (PF.δ₀ q))
        (D : LaughlinSurface.JetData S (PF.R q) (PF.δ q)),
        ε < ‖swapG S D (PF.hR q) (PF.hδ q) (cov S) k - 1‖ := fun n => by
      obtain ⟨q, hqn, S, hL, hS, D, hfail⟩ := hnot n
      exact ⟨q, hqn, S, hL, hS, D, hfail⟩
    choose q hqn S hL hS D hfail using hex
    let P_up := fun n => (PF.planar_dist (q n) (S n) (hL n) (hS n) (D n)).choose
    have hPd : ∀ n, (P_up n).d = (S n).geom.dist (S n).L :=
      fun n => (PF.planar_dist (q n) (S n) (hL n) (hS n) (D n)).choose_spec
    let T := fun n => (D n).system (PF.hR (q n)) (PF.hδ (q n))
    let hap := LaughlinGap.asymptoticallyPlanar_of_upTo PF.hκ (fun n => planarUpTo_mono (hqn n) (P_up n))
    have hker := swapGKer_sub_V_isKer PF hN_c hCχ k hqn hL hS D (fun n => cov (S n)) P_up hPd
    have hker_rev := hker.reindex (![1, 0] : Fin 2 → Fin 2) (by decide)
    have hsup1 := hker.sup2 (δ := 0) (by simp) (half_pos hε)
    have hsup2 := hker_rev.sup2 (δ := 0) (by simp) (half_pos hε)
    obtain ⟨n₀, hn1, hn2⟩ := (hsup1.and hsup2).exists
    have hbound : ‖swapG (S n₀) (D n₀) (PF.hR (q n₀)) (PF.hδ (q n₀)) (cov (S n₀)) k - 1‖ ≤ ε := by
      refine swapG_norm_sub_one_le (S n₀) (D n₀) (PF.hR (q n₀)) (PF.hδ (q n₀)) (cov (S n₀)) k hε.le
        (fun x => ?_) (fun y => ?_)
      · exact (le_of_eq (lintegral_congr fun _ => rfl)).trans ((hn2 x).trans_eq (zero_add _))
      · exact (le_of_eq (lintegral_congr fun _ => rfl)).trans ((hn1 y).trans_eq (zero_add _))
    exact (not_le_of_gt (hfail n₀)) hbound
  -- 3. For every m ≥ m₀, eventually in q, |E3 (swapM) - ∑_{a ≤ m} ell k a * r3 a| ≤ ε * H
  refine ⟨m₀, fun m hm => ?_⟩
  have hq_M : ∀ᶠ q : ℕ in atTop,
      ∀ S : LaughlinSurface.SurfaceModel A, PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
        ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q), ∀ ψ : S.F,
          |(⟪ψ, S.E3 (swapM S D (PF.hR q) (PF.hδ q) (cov S) k) ψ⟫_ℂ).re -
            ∑ a ∈ Finset.range (m + 1), ell k a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ| ≤
              ε * (⟪ψ, S.H ψ⟫_ℂ).re := by
    by_contra hnot
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ q ≥ n, ∃ (S : LaughlinSurface.SurfaceModel A)
        (_ : PF.L₀ q ≤ S.L) (_ : S.Near (PF.δ₀ q))
        (D : LaughlinSurface.JetData S (PF.R q) (PF.δ q)) (ψ : S.F),
        ε * (⟪ψ, S.H ψ⟫_ℂ).re <
          |(⟪ψ, S.E3 (swapM S D (PF.hR q) (PF.hδ q) (cov S) k) ψ⟫_ℂ).re -
            ∑ a ∈ Finset.range (m + 1), ell k a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ| := fun n => by
      obtain ⟨q, hqn, S, hL, hS, D, ψ, hfail⟩ := hnot n
      exact ⟨q, hqn, S, hL, hS, D, ψ, hfail⟩
    choose q hqn S hL hS D ψ hfail using hex
    let P_up := fun n => (PF.planar_dist (q n) (S n) (hL n) (hS n) (D n)).choose
    have hPd : ∀ n, (P_up n).d = (S n).geom.dist (S n).L :=
      fun n => (PF.planar_dist (q n) (S n) (hL n) (hS n) (D n)).choose_spec
    let T := fun n => (D n).system (PF.hR (q n)) (PF.hδ (q n))
    have hP : ∀ n, LaughlinGap.PlanarUpTo PF.CU PF.CV PF.Cg PF.κ n (T n) :=
      fun n => planarUpTo_mono (hqn n) (P_up n)
    let hap := LaughlinGap.asymptoticallyPlanar_of_upTo PF.hκ hP
    have hM_c : ∀ n (x : (T n).X), ‖(T n).c 0 x‖ ≤ M := fun n x => by
      refine ((T n).norm_c_le 0 x).trans (Real.le_sqrt_of_sq_le ?_)
      have hdec := (hP n).decayU 0 0 x x
      rw [(hP n).d_self x, add_zero, one_pow, div_one, inner_self_eq_norm_sq_to_K,
        norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hdec
      exact hdec.trans (le_abs_self _)
    have hR : ∀ z, Measurable fun a : Fin 4 → ℂ =>
        ‖LaughlinGap.planarR3 z (a 0) (a 1) (a 2) (a 3)‖ₑ := fun z => by
      have h1 := (((LaughlinGap.IsKer.gram3_diag (hS := hap) z).const_mul 3).locP.1 ()).enorm
      have e : (fun a : Fin 4 → ℂ => ‖LaughlinGap.planarR3 z (a 0) (a 1) (a 2) (a 3)‖ₑ) =
          fun a : Fin 4 → ℂ => ‖3 * (1 / 3 * LaughlinGap.planarR3 z (a 0) (a 1) (a 2) (a 3))‖ₑ := by
        funext a; congr 1; ring
      rw [e]; exact h1
    have sect : ∀ g : ℂ × ℂ × ℂ → Fin 4 → ℂ, Measurable g →
        (∀ z, ∫⁻ w, ‖LaughlinGap.planarR3 z (g w 0) (g w 1) (g w 2) (g w 3)‖ₑ ≤
          ENNReal.ofReal (C * (z + 1) ^ N_r)) →
        ∫⁻ w, ‖swapRest k m (g w)‖ₑ ≤ ENNReal.ofReal δ₃ := by
      intro g hg hb
      refine le_trans ?_ (hm₀ (m + 1) (by omega))
      refine (lintegral_mono fun w => swapRest_le k m (g w)).trans ?_
      have hRg : ∀ z, Measurable fun w =>
          ‖LaughlinGap.planarR3 z (g w 0) (g w 1) (g w 2) (g w 3)‖ₑ := fun z => (hR z).comp hg
      have hRg' : ∀ b : ℕ, AEMeasurable (fun w => 4 * ‖(ell k (b + (m + 1)) : ℂ)‖ₑ *
          ‖LaughlinGap.planarR3 (b + (m + 1)) (g w 0) (g w 1) (g w 2) (g w 3)‖ₑ) volume :=
        fun b => ((hRg _).const_mul _).aemeasurable
      rw [lintegral_tsum hRg']
      refine ENNReal.tsum_le_tsum fun b => ?_
      rw [lintegral_const_mul _ (hRg _)]
      gcongr
      exact hb _
    have hker := swapMKer_sub_sum_isKer PF hN_c hCχ k m hqn hL hS D (fun n => cov (S n)) P_up hPd
    have hm_meas := hker.locP.1 ()
    have g1 : Measurable fun w : ℂ × ℂ × ℂ => (![0, w.1, w.2.1, w.2.2] : Fin 4 → ℂ) := by
      refine measurable_pi_iff.2 fun a => ?_
      fin_cases a
      · exact measurable_const
      · exact measurable_fst
      · exact measurable_fst.comp measurable_snd
      · exact measurable_snd.comp measurable_snd
    have g2 : Measurable fun w : ℂ × ℂ × ℂ => (![w.1, w.2.1, 0, w.2.2] : Fin 4 → ℂ) := by
      refine measurable_pi_iff.2 fun a => ?_
      fin_cases a
      · exact measurable_fst
      · exact measurable_fst.comp measurable_snd
      · exact measurable_const
      · exact measurable_snd.comp measurable_snd
    have b1 := (LaughlinGap.lintegral_plane3_le (hm_meas.comp g1).enorm).trans (sect _ g1 fun z => (hCN z).1 0)
    have b2 := (LaughlinGap.lintegral_plane3_le (hm_meas.comp g2).enorm).trans (sect _ g2 fun z => (hCN z).2 0)
    have hfb := LaughlinGap.form4_bound
      (k := fun n y y' => swapMKer (S n) (D n) (PF.hR (q n)) (PF.hδ (q n)) (cov (S n)) k y y' -
        ∑ a ∈ range (m + 1), (ell k a : ℂ) * (12 * LaughlinGap.gram3 (T n) a a a y y'))
      hker hδ₃.le b1 b2 (fun n => (T n).bm_c 0) hM0 hM_c hδ₃
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hfb
    let ψ₀ : (T n₀).F := ψ n₀
    have hle := hn₀ n₀ le_rfl ψ₀
    have hphi_bm : LaughlinGap.BM fun P : ((T n₀).X × (T n₀).X) × ((T n₀).X × (T n₀).X) =>
        phiKer (S n₀) (D n₀) (cov (S n₀)) k P.1.1 P.2.1 := by
      have hm_p : Measurable fun P : ((T n₀).X × (T n₀).X) × ((T n₀).X × (T n₀).X) =>
          (![P.1.1, P.2.1] : Fin 2 → (S n₀).X) := by
        refine measurable_pi_iff.2 fun a => ?_
        fin_cases a
        · exact measurable_fst.comp measurable_fst
        · exact measurable_fst.comp measurable_snd
      exact ⟨((measurable_phiKer (S n₀) (PF.hR (q n₀)).le (D n₀) (cov (S n₀)) k).comp hm_p).stronglyMeasurable,
        1, fun P => norm_phiKer_le_one (S n₀) (D n₀) (cov (S n₀)) k P.1.1 P.2.1⟩
    have hM_bm : LaughlinGap.BM fun P : ((T n₀).X × (T n₀).X) × ((T n₀).X × (T n₀).X) =>
        swapMKer (S n₀) (D n₀) (PF.hR (q n₀)) (PF.hδ (q n₀)) (cov (S n₀)) k P.1 P.2 :=
      ((LaughlinGap.BM.const 4).mul hphi_bm).mul
        (LaughlinGap.BM.sum _ fun a _ => LaughlinGap.BM.sum _ fun b _ =>
          (LaughlinGap.BM.const _).mul ((T n₀).bm_term3 a b (k - a) (k - b)))
    have hk_bm : ∀ a ∈ range (m + 1), LaughlinGap.BM fun P : ((T n₀).X × (T n₀).X) × ((T n₀).X × (T n₀).X) =>
        (ell k a : ℂ) * (12 * LaughlinGap.gram3 (T n₀) a a a P.1 P.2) := fun a _ =>
      (LaughlinGap.BM.const _).mul ((LaughlinGap.BM.const 12).mul ((T n₀).bm_gram3 a a a))
    have e : (⟪ψ n₀, (S n₀).E3 (swapM (S n₀) (D n₀) (PF.hR (q n₀)) (PF.hδ (q n₀)) (cov (S n₀)) k) (ψ n₀)⟫_ℂ).re -
        ∑ a ∈ range (m + 1), ell k a * (T n₀).r3 a ψ₀ =
        (LaughlinGap.Qform ((T n₀).μ.prod (T n₀).μ)
          (fun y y' => swapMKer (S n₀) (D n₀) (PF.hR (q n₀)) (PF.hδ (q n₀)) (cov (S n₀)) k y y' -
            ∑ a ∈ range (m + 1), (ell k a : ℂ) * (12 * LaughlinGap.gram3 (T n₀) a a a y y'))
          ((T n₀).field3 ψ₀)).re := by
      rw [LaughlinGap.Qform_sub hM_bm (LaughlinGap.BM.sum _ hk_bm) ((T n₀).bm_field3 ψ₀),
        LaughlinGap.Qform_sum _ hk_bm ((T n₀).bm_field3 ψ₀), Complex.sub_re,
        ← inner_E3_swapM_eq_Qform (S n₀) (D n₀) (PF.hR (q n₀)) (PF.hδ (q n₀)) (cov (S n₀)) k (ψ n₀)]
      congr 1
      simp_rw [LaughlinGap.Qform_const_mul (ell k _ : ℂ),
        ← LaughlinGap.JetSystem.r3_form, ← Complex.ofReal_mul]
      rw [← Complex.ofReal_sum, Complex.ofReal_re]
    have hfinal : |(⟪ψ n₀, (S n₀).E3 (swapM (S n₀) (D n₀) (PF.hR (q n₀)) (PF.hδ (q n₀)) (cov (S n₀)) k) (ψ n₀)⟫_ℂ).re -
        ∑ a ∈ range (m + 1), ell k a * (T n₀).r3 a ψ₀| ≤ ε * (⟪ψ n₀, (S n₀).H (ψ n₀)⟫_ℂ).re := by
      rw [e, ← (D n₀).system_h (PF.hR (q n₀)) (PF.hδ (q n₀)) (ψ n₀)]
      refine (Complex.abs_re_le_norm _).trans (hle.trans ?_)
      have hh := (T n₀).h_nonneg ψ₀
      have hmul : (δ₃ + δ₃) * (M ^ 2 + 1) = ε := by rw [hδ₃_def]; field_simp; ring
      have hMle : (δ₃ + δ₃) * M ^ 2 ≤ ε := by
        have : 0 ≤ δ₃ + δ₃ := by positivity
        nlinarith
      nlinarith
    exact (not_le_of_gt (hfail n₀)) hfinal
  filter_upwards [hq_G, hq_M] with q hGq hMq S hL hS D
  exact ⟨hGq S hL hS D, hMq S hL hS D⟩

/-- The `PlanarFamily` form of Lemma 4 (`lem:swap`), which drives Theorem 3 / Theorem 1 / Corollary 2. -/
theorem lemma_4_swap_at_pf {F2 : LaughlinSurface.DbarL2Estimate} {A : ℝ}
    (PF : PlanarFamily F2 A) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ q : ℕ in atTop,
      ∀ S : LaughlinSurface.SurfaceModel A, PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
        ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q),
          ∃ (Gk : S.V →L[ℂ] S.V) (Mk : TensorVU S.V S.U →L[ℂ] TensorVU S.V S.U),
            (∀ ψ : S.F, 0 ≤ (⟪ψ, S.E2 Gk ψ⟫_ℂ).re - (⟪ψ, S.E3 Mk ψ⟫_ℂ).re) ∧
            ‖Gk - 1‖ ≤ ε ∧
            ∀ ψ : S.F,
              |(⟪ψ, S.E3 Mk ψ⟫_ℂ).re -
                ∑ a ∈ Finset.range (m + 1), ell k a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ| ≤
                  ε * (⟪ψ, S.H ψ⟫_ℂ).re := by
  obtain ⟨N_c, Cχ, hN_c, hCχ, Hcov⟩ := exists_uniform_cover A
  let cov : ∀ S : LaughlinSurface.SurfaceModel A, UniformCover S N_c Cχ := fun S => (Hcov S).some
  obtain ⟨m₀, hm⟩ := lemma_4_swap_at_pf_cov PF hN_c hCχ cov k hε
  refine ⟨m₀, fun m hmm => ?_⟩
  filter_upwards [hm m hmm] with q hq S hL hS D
  exact ⟨swapG S D (PF.hR q) (PF.hδ q) (cov S) k, swapM S D (PF.hR q) (PF.hδ q) (cov S) k,
    swap_positivity S D (PF.hR q) (PF.hδ q) (cov S) k, (hq S hL hS D).1, (hq S hL hS D).2⟩

/-- **Lemma 4 (`lem:swap`).** Constructs fixed `ε,m`-independent operators `Gk`, `Mk` per
`(S, D, k)` with unconditional `ℰ₂(Gk) - ℰ₃(Mk) ≥ 0`, `‖Gk - 1‖ ≤ ε`, and `ℰ₃(Mk)` within
`ε H` of `∑_{a ≤ m} ℓ_{k,a} J_a^X`. -/
theorem lemma_4_swap_proof (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ) (k : ℕ) :
    ∃ (Gk : ∀ {R δ : ℝ} (S : LaughlinSurface.SurfaceModel A)
        (D : LaughlinSurface.JetData S R δ) (_ : 1 < R) (_ : δ ≤ 1 / 2), S.V →L[ℂ] S.V)
      (Mk : ∀ {R δ : ℝ} (S : LaughlinSurface.SurfaceModel A)
        (D : LaughlinSurface.JetData S R δ) (_ : 1 < R) (_ : δ ≤ 1 / 2),
        TensorVU S.V S.U →L[ℂ] TensorVU S.V S.U),
      (∀ {R δ : ℝ} (S : LaughlinSurface.SurfaceModel A)
        (D : LaughlinSurface.JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2) (ψ : S.F),
        0 ≤ (⟪ψ, S.E2 (Gk S D hR hδ) ψ⟫_ℂ).re - (⟪ψ, S.E3 (Mk S D hR hδ) ψ⟫_ℂ).re) ∧
      (∀ {ε : ℝ}, 0 < ε →
        ∃ m₀ : ℕ, ∀ m ≥ m₀,
          ∃ (R δ L₀ δ₀ : ℝ) (hR : 1 < R) (hδ : δ ≤ 1 / 2),
            1 ≤ L₀ ∧ 0 < δ₀ ∧
            ∀ S : LaughlinSurface.SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
              Nonempty (LaughlinSurface.JetData S R δ) ∧
              ∀ D : LaughlinSurface.JetData S R δ,
                ‖Gk S D hR hδ - 1‖ ≤ ε ∧
                ∀ ψ : S.F,
                  |(⟪ψ, S.E3 (Mk S D hR hδ) ψ⟫_ℂ).re -
                    ∑ a ∈ Finset.range (m + 1), ell k a * (D.system hR hδ).r3 a ψ| ≤
                      ε * (⟪ψ, S.H ψ⟫_ℂ).re) := by
  obtain ⟨N_c, Cχ, hN_c, hCχ, Hcov⟩ := exists_uniform_cover A
  let cov : ∀ S : LaughlinSurface.SurfaceModel A, UniformCover S N_c Cχ := fun S => (Hcov S).some
  let PF := mkPlanarFamily F2 A
  refine ⟨fun S D hR hδ => swapG S D hR hδ (cov S) k,
    fun S D hR hδ => swapM S D hR hδ (cov S) k,
    fun S D hR hδ ψ => swap_positivity S D hR hδ (cov S) k ψ,
    fun {ε} hε => ?_⟩
  obtain ⟨m₀, hm⟩ := lemma_4_swap_at_pf_cov PF hN_c hCχ cov k hε
  refine ⟨m₀, fun m hmm => ?_⟩
  obtain ⟨q, hq'⟩ := (hm m hmm).exists
  exact ⟨PF.R q, PF.δ q, PF.L₀ q, PF.δ₀ q, PF.hR q, PF.hδ q, PF.hL₀ q, PF.hδ₀ q,
    fun S hL hS => ⟨PF.nonempty_jetData q S hL hS, hq' S hL hS⟩⟩

end SeidelTang


