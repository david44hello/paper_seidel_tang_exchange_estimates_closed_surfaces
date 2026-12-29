-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SeidelTangDefs
public import SeidelTang.Algebra
public import SeidelTang.SurfaceBridge
public import SeidelTang.Exchange
public import LaughlinSurface.FamilyGeom

@[expose] public section

/-!
# Lemma 5 (`lem:four`), Surface Averaging `(4.5)`, Theorem 1 (`thm:gap`), and Corollary 2 (`cor:pair`)

Proves:
* Pure-algebra completeness of the coupling coefficients `s3`, `s2`, `s4` (`coup_complete`,
  `s4_complete`, `cb_expand`, `ccb_expand`) without importing `LaughlinGap.Arith`.
* `lemma_5_four_body_P_le_D_at_pf` / `lemma_5_four_body_P_le_D_proof`: the pure curved-surface
  step `P ≤ D + o(H)` using no Seidel--Tang planar inputs.
* `lemma_5_four_pointwise` / `lemma_5_four_at_pf` / `lemma_5_four_proof`: `R_X ≤ c4 * D + o(H)`.
* `two_field_averaging_asympt`: surface averaging `(4.5)` `0 ≤ S_X = h H - ∑ σ_a r3 a + R_X + o(H)`.
* `theorem_1_general_of_swap`: Theorem 1 on any `SurfaceModel A` with `L₀ ≤ S.L` and `S.Near δ₀`,
  giving `theorem_1_magnetic_gap`, `theorem_1_gap_one_over_94`, `theorem_1_compact_family`,
  `theorem_1_eventual_gap`, and `corollary_2_pair_removal` directly.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex Finset Filter

noncomputable section

namespace SeidelTang

/-! ## Pure-algebra completeness of `coup`, `s3`, `s2`, `s4` -/

section CouplingCompleteness

open Polynomial in
private def hev (T : ℕ) (f : ℝ[X]) (α β : ℝ) : ℝ :=
  ∑ p ∈ range (T + 1), f.coeff p * (α ^ p * β ^ (T - p))

open Polynomial in
private lemma hev_mul_lin (T : ℕ) (f : ℝ[X]) (hf : f.coeff (T + 1) = 0) (a b α β : ℝ) :
    hev (T + 1) (f * (C a * X + C b)) α β = (a * α + b * β) * hev T f α β := by
  unfold hev
  have hc : ∀ p, (f * (C a * X + C b)).coeff p =
      a * (if p = 0 then 0 else f.coeff (p - 1)) + b * f.coeff p := by
    intro p
    rw [mul_add, coeff_add, coeff_mul_C, ← mul_assoc, mul_comm f (C a), mul_assoc, coeff_C_mul]
    cases p with
    | zero => simp [mul_comm]
    | succ n => simp [coeff_mul_X, mul_comm]
  simp only [hc, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, ite_true,
      mul_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [show T + 1 - (p + 1) = T - p by omega, pow_succ]; ring
  · rw [Finset.sum_range_succ, hf]
    simp only [mul_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have : p ≤ T := by simpa [Nat.lt_succ_iff] using hp
    rw [show T + 1 - p = (T - p) + 1 by omega, pow_succ]; ring

open Polynomial in
private def cp (u v : ℝ) (z n : ℕ) : ℝ[X] := (C u * X - C v) ^ z * (C v * X + C u) ^ n

open Polynomial in
private lemma cp_natDegree (u v : ℝ) (z n : ℕ) : (cp u v z n).natDegree ≤ z + n := by
  unfold cp
  refine natDegree_mul_le.trans (add_le_add ?_ ?_)
  · refine natDegree_pow_le.trans ?_
    have : (C u * X - C v).natDegree ≤ 1 := by
      rw [sub_eq_add_neg, ← C_neg]; exact natDegree_linear_le
    nlinarith
  · refine natDegree_pow_le.trans ?_
    have : (C v * X + C u).natDegree ≤ 1 := natDegree_linear_le
    nlinarith

open Polynomial in
private lemma cp_coeff_big (u v : ℝ) (z n : ℕ) : (cp u v z n).coeff (z + n + 1) = 0 :=
  coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (cp_natDegree u v z n))

open Polynomial in
private lemma hev_cp (u v α β : ℝ) (z n : ℕ) :
    hev (z + n) (cp u v z n) α β = (u * α - v * β) ^ z * (v * α + u * β) ^ n := by
  induction n with
  | zero =>
    induction z with
    | zero => simp [hev, cp]
    | succ z ih =>
      have h1 : cp u v (z + 1) 0 = cp u v z 0 * (C u * X + C (-v)) := by
        simp [cp, pow_succ, sub_eq_add_neg]
      have h2 := hev_mul_lin (z + 0) (cp u v z 0) (cp_coeff_big u v z 0) u (-v) α β
      rw [ih, ← h1] at h2
      exact h2.trans (by ring)
  | succ n ih =>
    have h1 : cp u v z (n + 1) = cp u v z n * (C v * X + C u) := by
      simp [cp, pow_succ, mul_assoc]
    rw [h1, show z + (n + 1) = z + n + 1 by ring, hev_mul_lin _ _ (cp_coeff_big u v z n), ih]
    ring

open Polynomial in
private lemma cp_gen (u v s : ℝ) (T p : ℕ) (hp : p ≤ T) :
    ∑ z ∈ range (T + 1), (T.choose z : ℝ) * s ^ z * (cp u v z (T - z)).coeff p =
      T.choose p * ((u * s + v) ^ p * (u - v * s) ^ (T - p)) := by
  have h1 : ∑ z ∈ range (T + 1), C ((T.choose z : ℝ) * s ^ z) * cp u v z (T - z) =
      (C (u * s + v) * X + C (u - v * s)) ^ T := by
    have h2 : (C (u * s + v) * X + C (u - v * s) : ℝ[X]) =
        C s * (C u * X - C v) + (C v * X + C u) := by
      simp only [C_add, C_mul, C_sub]; ring
    rw [h2, add_pow]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [cp, C_mul, mul_pow, C_pow, map_natCast]
    ring
  have h3 := congrArg (fun f => f.coeff p) h1
  simp only [finsetSum_coeff, coeff_C_mul] at h3
  rw [h3, add_pow, finsetSum_coeff, Finset.sum_eq_single p]
  · rw [mul_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    simp only [le_refl, ite_true, Nat.sub_self]
    rw [← C_eq_natCast, ← C_mul, coeff_C_zero]; ring
  · intro q _ hq
    rw [mul_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul, ← C_eq_natCast, ← C_mul,
      mul_comm (X ^ q), coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hq)]
    simp
  · intro h; exact absurd (mem_range.2 (Nat.lt_succ_of_le hp)) h

open Polynomial in
private lemma cp_orth {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (T : ℕ) {z z' : ℕ} (hz : z ≤ T)
    (hz' : z' ≤ T) :
    (T.choose z : ℝ) * ∑ p ∈ range (T + 1), (p.factorial * (T - p).factorial : ℝ) *
      ((cp u v z (T - z)).coeff p * (cp u v z' (T - z')).coeff p) =
      if z = z' then (T.factorial : ℝ) else 0 := by
  set B : ℕ → ℝ := fun y => (T.choose y : ℝ) * ∑ p ∈ range (T + 1),
    (p.factorial * (T - p).factorial : ℝ) *
      ((cp u v y (T - y)).coeff p * (cp u v z' (T - z')).coeff p) with hB
  have h1 : ∀ s : ℝ, ∑ y ∈ range (T + 1), B y * s ^ y = T.factorial * s ^ z' := by
    intro s
    have h2 : ∑ y ∈ range (T + 1), B y * s ^ y = ∑ p ∈ range (T + 1),
        (p.factorial * (T - p).factorial : ℝ) * (cp u v z' (T - z')).coeff p *
          ∑ y ∈ range (T + 1), (T.choose y : ℝ) * s ^ y * (cp u v y (T - y)).coeff p := by
      simp only [hB, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => by ring
    have h3 : ∑ p ∈ range (T + 1),
        (p.factorial * (T - p).factorial : ℝ) * (cp u v z' (T - z')).coeff p *
          ∑ y ∈ range (T + 1), (T.choose y : ℝ) * s ^ y * (cp u v y (T - y)).coeff p =
        T.factorial * hev T (cp u v z' (T - z')) (u * s + v) (u - v * s) := by
      rw [hev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpT : p ≤ T := by simpa [Nat.lt_succ_iff] using hp
      rw [cp_gen u v s T p hpT, ← Nat.choose_mul_factorial_mul_factorial hpT]
      push_cast; ring
    have h4 := hev_cp u v (u * s + v) (u - v * s) z' (T - z')
    rw [Nat.add_sub_cancel' hz'] at h4
    rw [h2, h3, h4]
    have e1 : u * (u * s + v) - v * (u - v * s) = s := by linear_combination s * huv
    have e2 : v * (u * s + v) + u * (u - v * s) = 1 := by linear_combination huv
    rw [e1, e2, one_pow, mul_one]
  have h5 : (∑ y ∈ range (T + 1), C (B y) * X ^ y : ℝ[X]) = C (T.factorial : ℝ) * X ^ z' := by
    refine Polynomial.funext fun s => ?_
    simpa [eval_finsetSum] using h1 s
  have h6 := congrArg (fun f => f.coeff z) h5
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_of_le hz, ite_true] at h6
  exact h6

lemma coup_orth {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (T : ℕ) {z z' : ℕ} (hz : z ≤ T)
    (hz' : z' ≤ T) :
    ∑ p ∈ range (T + 1), LaughlinGap.coup u v z T p * LaughlinGap.coup u v z' T p =
      if z = z' then 1 else 0 := by
  have hc : ∀ p ∈ range (T + 1), LaughlinGap.coup u v z T p * LaughlinGap.coup u v z' T p =
      (√(z.factorial * (T - z).factorial : ℝ) * √(z'.factorial * (T - z').factorial : ℝ))⁻¹ *
        ((p.factorial * (T - p).factorial : ℝ) *
          ((cp u v z (T - z)).coeff p * (cp u v z' (T - z')).coeff p)) := by
    intro p hp
    have hpT : p ≤ T := by simpa [Nat.lt_succ_iff] using hp
    have h0 : (0 : ℝ) ≤ p.factorial * (T - p).factorial := by positivity
    simp only [LaughlinGap.coup, hz, hz', hpT, and_self, ite_true, cp]
    rw [Real.sqrt_div h0, Real.sqrt_div h0]
    have h1 := Real.mul_self_sqrt h0
    refine Eq.trans ?_ (congrArg (fun a : ℝ => (√(z.factorial * (T - z).factorial : ℝ) *
      √(z'.factorial * (T - z').factorial : ℝ))⁻¹ *
        (a * ((cp u v z (T - z)).coeff p * (cp u v z' (T - z')).coeff p))) h1)
    simp only [cp]; ring
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum]
  have h2 := cp_orth huv T hz hz'
  have h3 : (T.choose z : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hz).ne'
  by_cases hzz : z = z'
  · subst hzz
    simp only [ite_true] at h2 ⊢
    have h4 : (0 : ℝ) < z.factorial * (T - z).factorial := by positivity
    rw [Real.mul_self_sqrt h4.le, inv_mul_eq_one₀ h4.ne']
    refine mul_left_cancel₀ h3 ?_
    rw [h2, ← Nat.choose_mul_factorial_mul_factorial hz]
    push_cast; ring
  · simp only [hzz, ite_false] at h2 ⊢
    rw [(mul_eq_zero.1 h2).resolve_left h3, mul_zero]

lemma coup_complete {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (T : ℕ) {p p' : ℕ} (hp : p ≤ T)
    (hp' : p' ≤ T) :
    ∑ z ∈ range (T + 1), LaughlinGap.coup u v z T p * LaughlinGap.coup u v z T p' =
      if p = p' then 1 else 0 := by
  let A : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ := fun z p => LaughlinGap.coup u v z T p
  have h1 : A * A.transpose = 1 := by
    ext z z'
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ p : Fin (T + 1), LaughlinGap.coup u v z T p * LaughlinGap.coup u v z' T p = _
    rw [Fin.sum_univ_eq_sum_range (fun p => LaughlinGap.coup u v z T p * LaughlinGap.coup u v z' T p) (T + 1),
      coup_orth huv T (Nat.lt_succ_iff.1 z.2) (Nat.lt_succ_iff.1 z'.2)]
    simp [Fin.ext_iff]
  have h2 : A.transpose * A = 1 := mul_eq_one_comm.1 h1
  have h3 := congrFun (congrFun h2 ⟨p, Nat.lt_succ_of_le hp⟩) ⟨p', Nat.lt_succ_of_le hp'⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h3
  change ∑ z : Fin (T + 1), LaughlinGap.coup u v z T p * LaughlinGap.coup u v z T p' = _ at h3
  rw [Fin.sum_univ_eq_sum_range (fun z => LaughlinGap.coup u v z T p * LaughlinGap.coup u v z T p') (T + 1)] at h3
  simpa [Fin.ext_iff] using h3

private lemma expand_vec {ι κ F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [DecidableEq ι] (s : Finset ι) (t : Finset κ) (m : κ → ι → ℝ) (y : ι → F)
    {i : ι} (hi : i ∈ s)
    (hm : ∀ i' ∈ s, ∑ k ∈ t, m k i * m k i' = if i = i' then 1 else 0) :
    ∑ k ∈ t, (m k i : ℂ) • ∑ i' ∈ s, (m k i' : ℂ) • y i' = y i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h : ∀ i' ∈ s, ∑ k ∈ t, ((m k i : ℂ) * (m k i' : ℂ)) • y i' = if i = i' then y i' else 0 := by
    intro i' hi'
    rw [← Finset.sum_smul]
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) (hm i' hi')
    push_cast at h1
    rw [h1]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq s i y, ite_eq_left hi]

private lemma half_sq : (1 / √2 : ℝ) ^ 2 + (1 / √2) ^ 2 = 1 := by
  rw [div_pow, Real.sq_sqrt two_pos.le]; norm_num

private lemma third_sq : (1 / √3 : ℝ) ^ 2 + √(2 / 3) ^ 2 = 1 := by
  rw [div_pow, Real.sq_sqrt three_pos.le, Real.sq_sqrt (by norm_num)]; norm_num

private lemma coup_of_lt (u v : ℝ) {z T : ℕ} (h : T < z) (p : ℕ) : LaughlinGap.coup u v z T p = 0 :=
  ite_eq_right fun h' => absurd h'.1 (by omega)

private lemma s2_odd_complete {N j j' : ℕ} (hj : j < N - j) (hj' : j' < N - j') :
    ∑ r ∈ range (N + 1), (if Odd r then 2 * (LaughlinGap.s2 r N j * LaughlinGap.s2 r N j') else 0) =
      if j = j' then 1 else 0 := by
  have h1 : ∀ r ∈ range (N + 1),
      (if Odd r then 2 * (LaughlinGap.s2 r N j * LaughlinGap.s2 r N j') else 0) =
      LaughlinGap.s2 r N j * LaughlinGap.s2 r N j' - LaughlinGap.s2 r N (N - j) * LaughlinGap.s2 r N j' :=
    fun r hr => by
      have h := LaughlinGap.coup_symm (1 / √2) (r := r) (T := N) (p := j)
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) (by omega)
      change LaughlinGap.s2 r N (N - j) = (-1) ^ r * LaughlinGap.s2 r N j at h
      rw [h]
      rcases Nat.even_or_odd r with hro | hro
      · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hro), hro.neg_one_pow]; ring
      · rw [ite_eq_left hro, hro.neg_one_pow]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have h2 := coup_complete half_sq N (show j ≤ N by omega) (show j' ≤ N by omega)
  have h3 := coup_complete half_sq N (show N - j ≤ N by omega) (show j' ≤ N by omega)
  rw [ite_eq_right (show ¬ N - j = j' by omega)] at h3
  change ∑ z ∈ range (N + 1), LaughlinGap.s2 z N j * LaughlinGap.s2 z N j' = _ at h2
  change ∑ z ∈ range (N + 1), LaughlinGap.s2 z N (N - j) * LaughlinGap.s2 z N j' = _ at h3
  rw [h2, h3, sub_zero]

def levels4 (T : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range (T + 1)).sigma fun D => LaughlinGap.odds D

private lemma mem_triples_iff {T : ℕ} {a : ℕ × ℕ × ℕ} :
    a ∈ LaughlinGap.JetSystem.triples T ↔ a.1 + a.2.1 + a.2.2 = T ∧ a.2.1 < a.2.2 := by
  simp only [LaughlinGap.JetSystem.triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma s4_complete {T : ℕ} {a a' : ℕ × ℕ × ℕ} (ha : a ∈ LaughlinGap.JetSystem.triples T)
    (ha' : a' ∈ LaughlinGap.JetSystem.triples T) :
    ∑ k ∈ levels4 T, LaughlinGap.s4 k.1 k.2 a.1 a.2.1 a.2.2 * LaughlinGap.s4 k.1 k.2 a'.1 a'.2.1 a'.2.2 =
      if a = a' then 1 else 0 := by
  obtain ⟨p, j, k⟩ := a
  obtain ⟨p', j', k'⟩ := a'
  rw [mem_triples_iff] at ha ha'
  simp only at ha ha' ⊢
  have h1 : ∑ x ∈ levels4 T, LaughlinGap.s4 x.1 x.2 p j k * LaughlinGap.s4 x.1 x.2 p' j' k' =
      ∑ x ∈ (range (T + 1)).sigma (fun r => range (T - r + 1)),
        (if Odd x.1 then 2 * (LaughlinGap.s2 x.1 (j + k) j * LaughlinGap.s2 x.1 (j' + k') j') *
          (LaughlinGap.s2 x.2 (T - x.1) p * LaughlinGap.s2 x.2 (T - x.1) p') else 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 - x.2⟩) (fun x _ => ⟨x.1 + x.2, x.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨D, r⟩ hx
      simp only [levels4, LaughlinGap.odds, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc] at hx ⊢
      exact ⟨⟨by omega, by omega⟩, hx.2.2⟩
    · rintro ⟨r, m⟩ hx
      simp only [levels4, LaughlinGap.odds, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc] at hx ⊢
      have := hx.2.pos
      exact ⟨by omega, ⟨by omega, by omega⟩, hx.2⟩
    · rintro ⟨D, r⟩ hx
      simp only [levels4, LaughlinGap.odds, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc] at hx ⊢
      have : r + (D - r) = D := by omega
      rw [this]
    · rintro ⟨r, m⟩ _
      simp only [add_tsub_cancel_left]
    · rintro ⟨D, r⟩ hx
      simp only [levels4, LaughlinGap.odds, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc] at hx ⊢
      have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt two_pos.le
      have c1 : r ≤ D := by omega
      have e1 : p + j + k = T := ha.1
      have e2 : p' + j' + k' = T := ha'.1
      simp only [LaughlinGap.s4, e1, e2, c1, true_and, show D ≤ T by omega, and_true]
      by_cases q1 : r ≤ j + k
      · by_cases q2 : r ≤ j' + k'
        · rw [ite_eq_left q1, ite_eq_left q2]
          linear_combination (LaughlinGap.s2 r (j + k) j * LaughlinGap.s2 r (j' + k') j' *
            (LaughlinGap.s2 (D - r) (T - r) p * LaughlinGap.s2 (D - r) (T - r) p')) * h2
        · have h0 : LaughlinGap.s2 r (j' + k') j' = 0 := coup_of_lt _ _ (by omega) _
          rw [ite_eq_right q2, h0]; ring
      · have h0 : LaughlinGap.s2 r (j + k) j = 0 := coup_of_lt _ _ (by omega) _
        rw [ite_eq_right q1, h0]; ring
  have h2 : ∀ r ∈ range (T + 1), ∑ m ∈ range (T - r + 1),
      (if Odd r then 2 * (LaughlinGap.s2 r (j + k) j * LaughlinGap.s2 r (j' + k') j') *
          (LaughlinGap.s2 m (T - r) p * LaughlinGap.s2 m (T - r) p') else 0) =
      if p = p' then (if Odd r then 2 * (LaughlinGap.s2 r (j + k) j * LaughlinGap.s2 r (j' + k') j') else 0) else 0 := by
    intro r _
    by_cases hr : Odd r
    · simp only [ite_eq_left hr]
      rw [← Finset.mul_sum]
      by_cases q1 : r ≤ j + k
      · by_cases q2 : r ≤ j' + k'
        · have h := coup_complete half_sq (T - r) (show p ≤ T - r by omega)
            (show p' ≤ T - r by omega)
          change ∑ z ∈ range (T - r + 1), LaughlinGap.s2 z (T - r) p * LaughlinGap.s2 z (T - r) p' = _ at h
          rw [h]
          split_ifs <;> ring
        · have h0 : LaughlinGap.s2 r (j' + k') j' = 0 := coup_of_lt _ _ (by omega) _
          rw [h0]; simp
      · have h0 : LaughlinGap.s2 r (j + k) j = 0 := coup_of_lt _ _ (by omega) _
        rw [h0]; simp
    · simp [hr]
  rw [h1, Finset.sum_sigma, Finset.sum_congr rfl h2]
  by_cases hp : p = p'
  · subst hp
    have hN : j' + k' = j + k := by omega
    simp only [ite_true, hN]
    have h3 : ∑ r ∈ range (j + k + 1), (if Odd r then
        2 * (LaughlinGap.s2 r (j + k) j * LaughlinGap.s2 r (j + k) j') else 0) =
        ∑ r ∈ range (T + 1), (if Odd r then
          2 * (LaughlinGap.s2 r (j + k) j * LaughlinGap.s2 r (j + k) j') else 0) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun r _ hr => ?_
      rw [Finset.mem_range] at hr
      have h0 : LaughlinGap.s2 r (j + k) j = 0 := coup_of_lt _ _ (by omega) _
      rw [h0]; simp
    rw [← h3, s2_odd_complete (by omega) (by omega)]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, true_and]
    omega
  · simp only [ite_eq_right hp, Finset.sum_const_zero]
    rw [ite_eq_right]
    simp [hp]

lemma cb_expand_Xi (T : LaughlinGap.JetSystem) {N p : ℕ} (hp : p ≤ N) (x : T.X) (ψ : T.F) :
    T.c (N - p) x (T.b p x ψ) =
      ∑ z ∈ range (N + 1), (LaughlinGap.s3 z N p : ℂ) • T.Xi N z x ψ := by
  have hXi : ∀ z, T.Xi N z x ψ =
      ∑ q ∈ range (N + 1), (LaughlinGap.s3 z N q : ℂ) • T.c (N - q) x (T.b q x ψ) := fun z => by
    simp only [LaughlinGap.JetSystem.Xi, FunLike.coe_sum, ContinuousLinearMap.coe_smul',
      Finset.sum_apply, Pi.smul_apply, mul_apply_eq_comp]
  simp_rw [hXi]
  exact (expand_vec (range (N + 1)) (range (N + 1)) (fun z q => LaughlinGap.s3 z N q)
    (fun q => T.c (N - q) x (T.b q x ψ)) (Finset.mem_range.2 (by omega)) fun p' hp' =>
      coup_complete third_sq N hp (by rw [Finset.mem_range] at hp'; omega)).symm

lemma ccb_expand_Om (T : LaughlinGap.JetSystem) {N p j k : ℕ} (hN : p + j + k = N) (x : T.X) (ψ : T.F) :
    T.c k x (T.c j x (T.b p x ψ)) =
      ∑ l ∈ levels4 N, (LaughlinGap.s4 l.1 l.2 p j k : ℂ) • T.Om N l.1 l.2 x ψ := by
  have hOm : ∀ D r, T.Om N D r x ψ =
      ∑ a ∈ LaughlinGap.JetSystem.triples N,
        (LaughlinGap.s4 D r a.1 a.2.1 a.2.2 : ℂ) • T.c a.2.2 x (T.c a.2.1 x (T.b a.1 x ψ)) := fun D r => by
    simp only [LaughlinGap.JetSystem.Om, FunLike.coe_sum, ContinuousLinearMap.coe_smul',
      Finset.sum_apply, Pi.smul_apply, mul_apply_eq_comp]
  have key : ∀ j k : ℕ, p + j + k = N → j < k → T.c k x (T.c j x (T.b p x ψ)) =
      ∑ l ∈ levels4 N, (LaughlinGap.s4 l.1 l.2 p j k : ℂ) • T.Om N l.1 l.2 x ψ := fun j k hN' hjk => by
    have ha : (p, j, k) ∈ LaughlinGap.JetSystem.triples N := mem_triples_iff.2 ⟨hN', hjk⟩
    simp_rw [hOm]
    exact (expand_vec (LaughlinGap.JetSystem.triples N) (levels4 N)
      (fun l a => LaughlinGap.s4 l.1 l.2 a.1 a.2.1 a.2.2)
      (fun a => T.c a.2.2 x (T.c a.2.1 x (T.b a.1 x ψ))) ha fun a' ha' => s4_complete ha ha').symm
  have hodd : ∀ l ∈ levels4 N, Odd l.2 := fun l hl => by
    simp only [levels4, LaughlinGap.odds, Finset.mem_sigma, Finset.mem_filter] at hl
    exact hl.2.2
  rcases lt_trichotomy j k with h | h | h
  · exact key j k hN h
  · subst h
    rw [T.c_sq_apply]
    refine (Finset.sum_eq_zero fun l hl => ?_).symm
    have h0 : LaughlinGap.s4 l.1 l.2 p j j = 0 := by
      have hs := LaughlinGap.s4_antisymm (D := l.1) (hodd l hl) p j j
      linarith
    rw [h0, Complex.ofReal_zero, zero_smul]
  · rw [T.c_anti_apply k j, key k j (by omega) h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [LaughlinGap.s4_antisymm (D := l.1) (hodd l hl) p j k, Complex.ofReal_neg, neg_smul, neg_neg]

end CouplingCompleteness

/-! ## Lemma 5: pure curved-surface step `P ≤ D + o(H)` and quartet bound `R_X ≤ c4 D + o(H)` -/

/-- Upper bound `fourBodyP (S n) ψ ≤ C * (S n).h ψ` with a constant `C` for any
`AsymptoticallyPlanar` sequence. -/
lemma fourBodyP_le_const_h {S : ℕ → LaughlinGap.JetSystem} (hS : LaughlinGap.AsymptoticallyPlanar S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ ψ : (S n).F, fourBodyP (S n) ψ ≤ C * (S n).h ψ := by
  -- For each D ∈ Icc 1 16, Om D D 1 x ψ is a finite linear combination of c a.2.2 x (c a.2.1 x (b a.1 x ψ))
  have hcb_bound : ∀ (k j p : ℕ), ∀ᶠ n in atTop, ∀ ψ : (S n).F,
      ∫ x, ‖(S n).c k x ((S n).c j x ((S n).b p x ψ))‖ ^ 2 ∂(S n).μ ≤ (S n).h ψ := by
    intro k j p
    filter_upwards [LaughlinGap.pair_level hS p (1 / 4) (by norm_num),
      LaughlinGap.jets_orthonormal hS j j (1 / 4) (by norm_num),
      LaughlinGap.jets_orthonormal hS k k (1 / 4) (by norm_num)] with n hp hj hk ψ
    have hnorm : ∀ {i : ℕ} (hi : ∀ x, ‖(S n).KU i i x x - if i = i then 1 else 0‖ ≤ 1 / 4) (x : (S n).X) (φ : (S n).F),
        ‖(S n).c i x φ‖ ^ 2 ≤ (5 / 4 : ℝ) * ‖φ‖ ^ 2 := fun {i} hi x φ => by
      have h1 := hi x
      rw [if_pos rfl] at h1
      have hre : ((S n).KU i i x x).re = ‖(S n).u i x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      have h2 := (Complex.abs_re_le_norm _).trans h1
      rw [Complex.sub_re, hre, Complex.one_re] at h2
      have hu : ‖(S n).u i x‖ ^ 2 ≤ 5 / 4 := by linarith [(abs_le.1 h2).2]
      have hc := ((S n).c i x).le_of_opNorm_le ((S n).norm_a_le _) φ
      calc ‖(S n).c i x φ‖ ^ 2 ≤ (‖(S n).u i x‖ * ‖φ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
        _ = ‖(S n).u i x‖ ^ 2 * ‖φ‖ ^ 2 := mul_pow _ _ _
        _ ≤ (5 / 4 : ℝ) * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    have hb_bm : LaughlinGap.BddSM fun x => (S n).b p x ψ :=
      ((S n).b_bddSM p).apply (LaughlinGap.BddSM.const ψ)
    have hcb_bm : LaughlinGap.BddSM fun x => (S n).c j x ((S n).b p x ψ) :=
      ((S n).c_bddSM j).apply hb_bm
    have hccb_bm : LaughlinGap.BddSM fun x => (S n).c k x ((S n).c j x ((S n).b p x ψ)) :=
      ((S n).c_bddSM k).apply hcb_bm
    have hpt : ∀ x, ‖(S n).c k x ((S n).c j x ((S n).b p x ψ))‖ ^ 2 ≤
        (25 / 16 : ℝ) * ‖(S n).b p x ψ‖ ^ 2 := fun x => by
      calc ‖(S n).c k x ((S n).c j x ((S n).b p x ψ))‖ ^ 2
          ≤ (5 / 4 : ℝ) * ‖(S n).c j x ((S n).b p x ψ)‖ ^ 2 := hnorm hk x _
        _ ≤ (5 / 4 : ℝ) * ((5 / 4 : ℝ) * ‖(S n).b p x ψ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hnorm hj x _) (by norm_num)
        _ = (25 / 16 : ℝ) * ‖(S n).b p x ψ‖ ^ 2 := by ring
    have hint : ∫ x, ‖(S n).c k x ((S n).c j x ((S n).b p x ψ))‖ ^ 2 ∂(S n).μ ≤
        (25 / 16 : ℝ) * ∫ x, ‖(S n).b p x ψ‖ ^ 2 ∂(S n).μ := by
      rw [← integral_const_mul]
      exact integral_mono (hccb_bm.norm_sq.integrable _) ((hb_bm.norm_sq.const_mul _).integrable _) hpt
    have hp2 : 2 * ∫ x, ‖(S n).b p x ψ‖ ^ 2 ∂(S n).μ ≤ (5 / 4 : ℝ) * (S n).h ψ := by
      linarith [(abs_le.1 (hp ψ)).2]
    have hh_nn := (S n).h_nonneg ψ
    nlinarith
  -- For each D ∈ Icc 1 16, bound 4 * ∫ ‖Om D D 1 x ψ‖^2 by C_D * h ψ using Cauchy-Schwarz
  let C_D : ℕ → ℝ := fun D =>
    4 * (∑ a ∈ LaughlinGap.JetSystem.triples D, LaughlinGap.s4 D 1 a.1 a.2.1 a.2.2 ^ 2) *
      ((LaughlinGap.JetSystem.triples D).card : ℝ)
  refine ⟨∑ D ∈ Finset.Icc 1 16, C_D D, Finset.sum_nonneg fun D _ => by
    unfold C_D; exact mul_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _), ?_⟩
  have hD_all : ∀ D ∈ Finset.Icc 1 16, ∀ᶠ n in atTop, ∀ ψ : (S n).F,
      4 * ∫ x, ‖(S n).Om D D 1 x ψ‖ ^ 2 ∂(S n).μ ≤ C_D D * (S n).h ψ := fun D _ => by
    have hall : ∀ᶠ n in atTop, ∀ a ∈ LaughlinGap.JetSystem.triples D, ∀ ψ : (S n).F,
        ∫ x, ‖(S n).c a.2.2 x ((S n).c a.2.1 x ((S n).b a.1 x ψ))‖ ^ 2 ∂(S n).μ ≤ (S n).h ψ :=
      (Filter.eventually_all_finset (LaughlinGap.JetSystem.triples D)).2 fun a _ =>
        hcb_bound a.2.2 a.2.1 a.1
    filter_upwards [hall] with n hn ψ
    have hOm_bm : LaughlinGap.BddSM fun x => (S n).Om D D 1 x ψ := by
      have hOp : LaughlinGap.BddSM fun x => (S n).Om D D 1 x :=
        LaughlinGap.BddSM.sum _ fun a _ =>
          ((((S n).c_bddSM a.2.2).opMul ((S n).c_bddSM a.2.1)).opMul ((S n).b_bddSM a.1)).const_smul _
      exact hOp.apply (LaughlinGap.BddSM.const ψ)
    have hccb_bm : ∀ a ∈ LaughlinGap.JetSystem.triples D,
        LaughlinGap.BddSM fun x => (S n).c a.2.2 x ((S n).c a.2.1 x ((S n).b a.1 x ψ)) := fun a _ =>
      ((S n).c_bddSM a.2.2).apply (((S n).c_bddSM a.2.1).apply
        (((S n).b_bddSM a.1).apply (LaughlinGap.BddSM.const ψ)))
    have hpt : ∀ x, ‖(S n).Om D D 1 x ψ‖ ^ 2 ≤
        (∑ a ∈ LaughlinGap.JetSystem.triples D, LaughlinGap.s4 D 1 a.1 a.2.1 a.2.2 ^ 2) *
          ∑ a ∈ LaughlinGap.JetSystem.triples D,
            ‖(S n).c a.2.2 x ((S n).c a.2.1 x ((S n).b a.1 x ψ))‖ ^ 2 := fun x => by
      have h1 : ‖(S n).Om D D 1 x ψ‖ ≤ ∑ a ∈ LaughlinGap.JetSystem.triples D,
          |LaughlinGap.s4 D 1 a.1 a.2.1 a.2.2| *
            ‖(S n).c a.2.2 x ((S n).c a.2.1 x ((S n).b a.1 x ψ))‖ := by
        simp only [LaughlinGap.JetSystem.Om, FunLike.coe_sum, ContinuousLinearMap.coe_smul',
          Finset.sum_apply, Pi.smul_apply, mul_apply_eq_comp]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖(S n).Om D D 1 x ψ‖ ^ 2
          ≤ (∑ a ∈ LaughlinGap.JetSystem.triples D,
              |LaughlinGap.s4 D 1 a.1 a.2.1 a.2.2| *
                ‖(S n).c a.2.2 x ((S n).c a.2.1 x ((S n).b a.1 x ψ))‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ a ∈ LaughlinGap.JetSystem.triples D, |LaughlinGap.s4 D 1 a.1 a.2.1 a.2.2| ^ 2) *
              ∑ a ∈ LaughlinGap.JetSystem.triples D,
                ‖(S n).c a.2.2 x ((S n).c a.2.1 x ((S n).b a.1 x ψ))‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = _ := by simp_rw [sq_abs]
    have hint : ∫ x, ‖(S n).Om D D 1 x ψ‖ ^ 2 ∂(S n).μ ≤
        (∑ a ∈ LaughlinGap.JetSystem.triples D, LaughlinGap.s4 D 1 a.1 a.2.1 a.2.2 ^ 2) *
          ∑ a ∈ LaughlinGap.JetSystem.triples D,
            ∫ x, ‖(S n).c a.2.2 x ((S n).c a.2.1 x ((S n).b a.1 x ψ))‖ ^ 2 ∂(S n).μ := by
      rw [← integral_finsetSum _ fun a ha => (hccb_bm a ha).norm_sq.integrable _,
        ← integral_const_mul]
      exact integral_mono (hOm_bm.norm_sq.integrable _)
        (((LaughlinGap.BddSM.sum _ fun a ha => (hccb_bm a ha).norm_sq).const_mul _).integrable _)
        hpt
    have hsum : ∑ a ∈ LaughlinGap.JetSystem.triples D,
        ∫ x, ‖(S n).c a.2.2 x ((S n).c a.2.1 x ((S n).b a.1 x ψ))‖ ^ 2 ∂(S n).μ ≤
        ((LaughlinGap.JetSystem.triples D).card : ℝ) * (S n).h ψ := by
      calc _ ≤ ∑ _a ∈ LaughlinGap.JetSystem.triples D, (S n).h ψ := Finset.sum_le_sum fun a ha => hn a ha ψ
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hs_nn : 0 ≤ ∑ a ∈ LaughlinGap.JetSystem.triples D, LaughlinGap.s4 D 1 a.1 a.2.1 a.2.2 ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hsum hs_nn
    have h4 := mul_le_mul_of_nonneg_left (hint.trans hmul) (by norm_num : (0 : ℝ) ≤ 4)
    simpa only [C_D, mul_assoc] using h4
  filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 16)).2 hD_all] with n hn ψ
  unfold fourBodyP
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun D hD => hn D hD ψ

/-- Asymptotic form of `P ≤ D + o(H)` (`fourBodyP ≤ T4 + ε h`). -/
theorem fourBodyP_le_T4_asympt {S : ℕ → LaughlinGap.JetSystem}
    (hS : LaughlinGap.AsymptoticallyPlanar S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ψ : (S n).F, fourBodyP (S n) ψ ≤ (S n).T4 ψ + ε * (S n).h ψ := by
  obtain ⟨C, hC0, hC⟩ := fourBodyP_le_const_h hS
  set η : ℝ := ε / (C + 2) with hη_def
  have hη : 0 < η := by positivity
  filter_upwards [LaughlinGap.four_body hS η hη, hC] with n h4 hCn ψ
  have h1 := h4 ψ
  have h2 := hCn ψ
  have hsub : fourBodyP (S n) ψ ≤ ∑ D ∈ Finset.Icc 1 23, 4 * ∫ x, ‖(S n).Om D D 1 x ψ‖ ^ 2 ∂(S n).μ := by
    unfold fourBodyP
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (by norm_num)) ?_
    intro D _ _
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  have hP_nn : 0 ≤ fourBodyP (S n) ψ :=
    Finset.sum_nonneg fun D _ => mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  have hsum23_nn : 0 ≤ ∑ D ∈ Finset.Icc 1 23, 4 * ∫ x, ‖(S n).Om D D 1 x ψ‖ ^ 2 ∂(S n).μ :=
    hP_nn.trans hsub
  have hh_nn := (S n).h_nonneg ψ
  -- Wait: (1 - η) * P ≤ (1 - η) * sum23 ≤ T4 + η * h (if η ≤ 1)!
  -- Even simpler: use η' = min (1 / 2) (ε / (C + 2)), OR notice (1 - η) ≤ 1 may be negative if η > 1.
  -- Let's avoid that by checking: if η ≤ 1 then (1 - η) ≥ 0. Let's handle η directly!
  have h3 : fourBodyP (S n) ψ ≤ (S n).T4 ψ + η * (C + 1) * (S n).h ψ := by
    -- Wait: we should set η := min 1 (ε / (C + 2))!
    by_cases hη1 : η ≤ 1
    · have h1m : 0 ≤ 1 - η := by linarith
      have hmul : (1 - η) * fourBodyP (S n) ψ ≤
          (1 - η) * ∑ D ∈ Finset.Icc 1 23, 4 * ∫ x, ‖(S n).Om D D 1 x ψ‖ ^ 2 ∂(S n).μ :=
        mul_le_mul_of_nonneg_left hsub h1m
      nlinarith
    · push Not at hη1
      have hT4_nn : 0 ≤ (S n).T4 ψ :=
        mul_nonneg (by norm_num) (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
      nlinarith
  have hη_bound : η * (C + 1) ≤ ε := by
    have hC2 : 0 < C + 2 := by linarith
    calc η * (C + 1) = ε / (C + 2) * (C + 1) := rfl
      _ ≤ ε / (C + 2) * (C + 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ ε hC2.ne'
  nlinarith

/-- **Lemma 5, pure curved-surface step (`PlanarFamily` form):** `P ≤ D + ε H`. -/
theorem lemma_5_four_body_P_le_D_at_pf {F2 : LaughlinSurface.DbarL2Estimate} {A : ℝ}
    (PF : PlanarFamily F2 A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ S : LaughlinSurface.SurfaceModel A,
      PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
      ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q), ∀ ψ : S.F,
        fourBodyP (D.system (PF.hR q) (PF.hδ q)) ψ ≤
          (⟪ψ, S.D ψ⟫_ℂ).re + ε * (⟪ψ, S.H ψ⟫_ℂ).re := by
  filter_upwards [PF.eventually_of_asympt
      (Q := fun T => ∀ ψ : T.F, fourBodyP T ψ ≤ T.T4 ψ + ε * T.h ψ)
      (fun T hT => fourBodyP_le_T4_asympt hT hε)]
    with q hq S hL hS D ψ
  have h1 := hq S hL hS D ψ
  rwa [← system_D_eq_T4 D (PF.hR q) (PF.hδ q) ψ, D.system_h (PF.hR q) (PF.hδ q) ψ] at h1

/-- **Lemma 5, pure curved-surface step (`P ≤ D + o(H)`).** -/
theorem lemma_5_four_body_P_le_D_proof (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R δ L₀ δ₀ : ℝ) (hR : 1 < R) (hδ : δ ≤ 1 / 2),
      1 ≤ L₀ ∧ 0 < δ₀ ∧
      ∀ S : LaughlinSurface.SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
        Nonempty (LaughlinSurface.JetData S R δ) ∧
        ∀ D : LaughlinSurface.JetData S R δ, ∀ ψ : S.F,
          fourBodyP (D.system hR hδ) ψ ≤ (⟪ψ, S.D ψ⟫_ℂ).re + ε * (⟪ψ, S.H ψ⟫_ℂ).re := by
  let PF := mkPlanarFamily F2 A
  obtain ⟨q, hq⟩ := (lemma_5_four_body_P_le_D_at_pf PF hε).exists
  exact ⟨PF.R q, PF.δ q, PF.L₀ q, PF.δ₀ q, PF.hR q, PF.hδ q, PF.hL₀ q, PF.hδ₀ q,
    fun S hL hS => ⟨PF.nonempty_jetData q S hL hS, hq S hL hS⟩⟩

/-- **Exact pointwise congruence:** `d.PlanarFourBody c4` implies `d.RX T ψ ≤ c4 * fourBodyP T ψ`
on every `JetSystem` with zero error. -/
theorem lemma_5_four_pointwise (d : TwoFieldData) {c4 : ℝ}
    (hplan : d.PlanarFourBody c4) (T : LaughlinGap.JetSystem) (ψ : T.F) :
    d.RX T ψ ≤ c4 * fourBodyP T ψ := by
  classical
  unfold TwoFieldData.RX fourBodyP
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun D hD => ?_
  have h1_mem : 1 ∈ LaughlinGap.odds D := by
    simp only [LaughlinGap.odds, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, (Finset.mem_Icc.1 hD).1⟩, odd_one⟩
  -- Pointwise at each x : T.X, show 0 ≤ ∑ r, ∑ s, ((if r=1 ∧ s=1 then c4 else 0) - d.M D r s) * Re ⟪Om r, Om s⟫
  have hpt : ∀ x : T.X,
      ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
        d.M D r s * (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re ≤
      c4 * ‖T.Om D D 1 x ψ‖ ^ 2 := fun x => by
    let W : Submodule ℂ T.F :=
      Submodule.span ℂ ((LaughlinGap.quads D).image (fun A => T.quad A x ψ) : Set T.F)
    have hW : FiniteDimensional ℂ W := FiniteDimensional.span_finset ℂ _
    let e := stdOrthonormalBasis ℂ W
    have hmem : ∀ r, T.Om D D r x ψ ∈ W := fun r => by
      rw [T.Om_eq_quad' D r x]
      simp only [FunLike.coe_sum, ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply]
      refine Submodule.sum_mem _ fun A hA => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (by exact_mod_cast Finset.mem_image_of_mem (fun A => T.quad A x ψ) hA)
    have hin : ∀ r k, ⟪(e k : T.F), T.Om D D r x ψ⟫_ℂ =
        ∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D r A : ℂ) * ⟪(e k : T.F), T.quad A x ψ⟫_ℂ := fun r k => by
      rw [T.Om_eq_quad' D r x]
      simp only [FunLike.coe_sum, ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply,
        inner_sum, inner_smul_right]
    have hinner : ∀ r s, ⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ =
        ∑ k, conj (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D r A : ℂ) * ⟪(e k : T.F), T.quad A x ψ⟫_ℂ) *
          (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D s A : ℂ) * ⟪(e k : T.F), T.quad A x ψ⟫_ℂ) :=
      fun r s => by
        have h := e.sum_inner_mul_inner ⟨T.Om D D r x ψ, hmem r⟩ ⟨T.Om D D s x ψ, hmem s⟩
        simp only [Submodule.coe_inner] at h
        rw [← h]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← inner_conj_symm, hin r k, hin s k]
    have hdiff_nn : 0 ≤ ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
        ((if r = 1 ∧ s = 1 then c4 else 0) - d.M D r s) *
          (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re := by
      have hre : ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
          ((if r = 1 ∧ s = 1 then c4 else 0) - d.M D r s) *
            (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re =
          ∑ k, (∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
            (((if r = 1 ∧ s = 1 then c4 else 0) - d.M D r s : ℝ) : ℂ) *
              conj (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D r A : ℂ) * ⟪(e k : T.F), T.quad A x ψ⟫_ℂ) *
              (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D s A : ℂ) * ⟪(e k : T.F), T.quad A x ψ⟫_ℂ)).re := by
        have hterm : ∀ r s,
            ((if r = 1 ∧ s = 1 then c4 else 0) - d.M D r s) *
              (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re =
            ∑ k, ((((if r = 1 ∧ s = 1 then c4 else 0) - d.M D r s : ℝ) : ℂ) *
              conj (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D r A : ℂ) * ⟪(e k : T.F), T.quad A x ψ⟫_ℂ) *
              (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D s A : ℂ) * ⟪(e k : T.F), T.quad A x ψ⟫_ℂ)).re := fun r s => by
          rw [hinner, Complex.re_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc, Complex.re_ofReal_mul]
        simp_rw [hterm]
        trans ∑ k, ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
            ((((if r = 1 ∧ s = 1 then c4 else 0) - d.M D r s : ℝ) : ℂ) *
              conj (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D r A : ℂ) * ⟪(e k : T.F), T.quad A x ψ⟫_ℂ) *
              (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D s A : ℂ) * ⟪(e k : T.F), T.quad A x ψ⟫_ℂ)).re
        · trans ∑ r ∈ LaughlinGap.odds D, ∑ k, ∑ s ∈ LaughlinGap.odds D,
              ((((if r = 1 ∧ s = 1 then c4 else 0) - d.M D r s : ℝ) : ℂ) *
                conj (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D r A : ℂ) * ⟪(e k : T.F), T.quad A x ψ⟫_ℂ) *
                (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D s A : ℂ) * ⟪(e k : T.F), T.quad A x ψ⟫_ℂ)).re
          · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun k _ => by simp only [Complex.re_sum]
      rw [hre]
      exact Finset.sum_nonneg fun k _ => hplan D hD (fun A => ⟪(e k : T.F), T.quad A x ψ⟫_ℂ)
    have hsplit : ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
        ((if r = 1 ∧ s = 1 then c4 else 0) - d.M D r s) *
          (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re =
        c4 * ‖T.Om D D 1 x ψ‖ ^ 2 -
          ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
            d.M D r s * (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single 1]
      · rw [Finset.sum_eq_single 1]
        · rw [if_pos ⟨rfl, rfl⟩, T.re_inner_self]
        · intro s _ hs; simp [hs]
        · intro h; exact absurd h1_mem h
      · intro r _ hr
        refine Finset.sum_eq_zero fun s _ => by simp [hr]
      · intro h; exact absurd h1_mem h
    linarith
  -- Integrate hpt over x and multiply by 4!
  have hOm_bm : ∀ r, LaughlinGap.BddSM fun x => T.Om D D r x ψ := fun r => by
    have hOp : LaughlinGap.BddSM fun x => T.Om D D r x :=
      LaughlinGap.BddSM.sum _ fun a _ =>
        (((T.c_bddSM a.2.2).opMul (T.c_bddSM a.2.1)).opMul (T.b_bddSM a.1)).const_smul _
    exact hOp.apply (LaughlinGap.BddSM.const ψ)
  have hint_lhs : ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
      d.M D r s * ∫ x, (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re ∂T.μ =
      ∫ x, ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
        d.M D r s * (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re ∂T.μ := by
    have hi : ∀ r s, Integrable (fun x => d.M D r s * (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re) T.μ :=
      fun r s => (((hOm_bm r).inner (hOm_bm s)).re.const_mul _).integrable T.μ
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hi r s]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun s _ => hi r s]
    refine Finset.sum_congr rfl fun s _ => (integral_const_mul _ _).symm
  have hmono : ∫ x, ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
      d.M D r s * (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re ∂T.μ ≤
      ∫ x, c4 * ‖T.Om D D 1 x ψ‖ ^ 2 ∂T.μ :=
    integral_mono
      ((LaughlinGap.BddSM.sum _ fun r _ => LaughlinGap.BddSM.sum _ fun s _ =>
        ((hOm_bm r).inner (hOm_bm s)).re.const_mul _).integrable T.μ)
      (((hOm_bm 1).norm_sq.const_mul c4).integrable T.μ)
      hpt
  rw [integral_const_mul] at hmono
  rw [hint_lhs]
  linarith

/-- **Lemma 5 (`lem:four`), `PlanarFamily` form:** `d.RX ≤ c4 * D + ε * H`. -/
theorem lemma_5_four_at_pf {F2 : LaughlinSurface.DbarL2Estimate} {A : ℝ}
    (PF : PlanarFamily F2 A) (d : TwoFieldData) {c4 : ℝ} (hc4 : 0 ≤ c4)
    (hplan : d.PlanarFourBody c4) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ S : LaughlinSurface.SurfaceModel A,
      PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
      ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q), ∀ ψ : S.F,
        d.RX (D.system (PF.hR q) (PF.hδ q)) ψ ≤
          c4 * (⟪ψ, S.D ψ⟫_ℂ).re + ε * (⟪ψ, S.H ψ⟫_ℂ).re := by
  have hη : 0 < ε / (c4 + 1) := by positivity
  filter_upwards [lemma_5_four_body_P_le_D_at_pf PF hη] with q hq S hL hS D ψ
  have h1 := lemma_5_four_pointwise d hplan (D.system (PF.hR q) (PF.hδ q)) ψ
  have h2 := hq S hL hS D ψ
  have hh_nn : 0 ≤ (⟪ψ, S.H ψ⟫_ℂ).re := by
    rw [← D.system_h (PF.hR q) (PF.hδ q) ψ]
    exact (D.system (PF.hR q) (PF.hδ q)).h_nonneg ψ
  have hmul : c4 * (ε / (c4 + 1)) ≤ ε := by
    have hc1 : 0 < c4 + 1 := by linarith
    calc c4 * (ε / (c4 + 1)) ≤ (c4 + 1) * (ε / (c4 + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = ε := mul_div_cancel₀ ε hc1.ne'
  calc d.RX (D.system (PF.hR q) (PF.hδ q)) ψ
      ≤ c4 * fourBodyP (D.system (PF.hR q) (PF.hδ q)) ψ := h1
    _ ≤ c4 * ((⟪ψ, S.D ψ⟫_ℂ).re + ε / (c4 + 1) * (⟪ψ, S.H ψ⟫_ℂ).re) :=
        mul_le_mul_of_nonneg_left h2 hc4
    _ = c4 * (⟪ψ, S.D ψ⟫_ℂ).re + (c4 * (ε / (c4 + 1))) * (⟪ψ, S.H ψ⟫_ℂ).re := by ring
    _ ≤ c4 * (⟪ψ, S.D ψ⟫_ℂ).re + ε * (⟪ψ, S.H ψ⟫_ℂ).re := by gcongr

/-- **Lemma 5 (`lem:four`).** -/
theorem lemma_5_four_proof (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ)
    (d : TwoFieldData) {c4 : ℝ} (hc4 : 0 ≤ c4) (hplan : d.PlanarFourBody c4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R δ L₀ δ₀ : ℝ) (hR : 1 < R) (hδ : δ ≤ 1 / 2),
      1 ≤ L₀ ∧ 0 < δ₀ ∧
      ∀ S : LaughlinSurface.SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
        Nonempty (LaughlinSurface.JetData S R δ) ∧
        ∀ D : LaughlinSurface.JetData S R δ, ∀ ψ : S.F,
          d.RX (D.system hR hδ) ψ ≤ c4 * (⟪ψ, S.D ψ⟫_ℂ).re + ε * (⟪ψ, S.H ψ⟫_ℂ).re := by
  let PF := mkPlanarFamily F2 A
  obtain ⟨q, hq⟩ := (lemma_5_four_at_pf PF d hc4 hplan hε).exists
  exact ⟨PF.R q, PF.δ q, PF.L₀ q, PF.δ₀ q, PF.hR q, PF.hδ q, PF.hL₀ q, PF.hδ₀ q,
    fun S hL hS => ⟨PF.nonempty_jetData q S hL hS, hq S hL hS⟩⟩

/-! ## Surface averaging `(4.5)` of the two fields `Q_0, Q_2` -/

/-- Exact normal ordering of `‖d.field T t x ψ‖^2` (mirroring `LaughlinGap.JetSystem.norm_sq_Frow`). -/
lemma norm_sq_twoField (d : TwoFieldData) (T : LaughlinGap.JetSystem) (t : Bool) (x : T.X) (ψ : T.F) :
    ‖d.field T t x ψ‖ ^ 2 =
      d.b t ^ 2 * ‖T.b (TwoFieldData.tval t) x ψ‖ ^ 2
      + (∑ j ∈ d.I t, ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          2 * d.b t * d.al t j p *
            (⟪T.c j x (T.b (TwoFieldData.tval t) x ψ),
              T.c (TwoFieldData.tval t + j - p) x (T.b p x ψ)⟫_ℂ).re
        + ∑ j ∈ d.I t, ∑ m ∈ d.I t,
            ∑ p ∈ range (TwoFieldData.tval t + j + 1),
            ∑ q ∈ range (TwoFieldData.tval t + m + 1),
              d.al t j p * d.al t m q *
                (T.KU j m x x *
                  ⟪T.c (TwoFieldData.tval t + j - p) x (T.b p x ψ),
                    T.c (TwoFieldData.tval t + m - q) x (T.b q x ψ)⟫_ℂ).re)
      - ∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            d.al t j p * d.al t m q *
              (⟪T.c m x (T.c (TwoFieldData.tval t + j - p) x (T.b p x ψ)),
                T.c j x (T.c (TwoFieldData.tval t + m - q) x (T.b q x ψ))⟫_ℂ).re := by
  set w : ℕ → ℕ → T.F := fun j p =>
    ContinuousLinearMap.adjoint (T.c j x) (T.c (TwoFieldData.tval t + j - p) x (T.b p x ψ)) with hw
  set W : T.F := ∑ j ∈ d.I t, ∑ p ∈ range (TwoFieldData.tval t + j + 1), (d.al t j p : ℂ) • w j p with hW
  have hF : d.field T t x ψ = (d.b t : ℂ) • T.b (TwoFieldData.tval t) x ψ + W := by
    simp only [TwoFieldData.field, add_apply, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, mul_apply_eq_comp, hW, hw]
  have hr : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
  have h1 : (⟪T.b (TwoFieldData.tval t) x ψ, W⟫_ℂ).re =
      ∑ j ∈ d.I t, ∑ p ∈ range (TwoFieldData.tval t + j + 1), d.al t j p *
        (⟪T.c j x (T.b (TwoFieldData.tval t) x ψ),
          T.c (TwoFieldData.tval t + j - p) x (T.b p x ψ)⟫_ℂ).re := by
    simp only [hW, hw, inner_sum, inner_smul_right, Complex.re_sum, hr,
      ContinuousLinearMap.adjoint_inner_right]
  have h2 : ∀ j p m q, (⟪w j p, w m q⟫_ℂ).re =
      (T.KU j m x x *
          ⟪T.c (TwoFieldData.tval t + j - p) x (T.b p x ψ),
            T.c (TwoFieldData.tval t + m - q) x (T.b q x ψ)⟫_ℂ).re -
      (⟪T.c m x (T.c (TwoFieldData.tval t + j - p) x (T.b p x ψ)),
        T.c j x (T.c (TwoFieldData.tval t + m - q) x (T.b q x ψ))⟫_ℂ).re := fun j p m q => by
    simp only [hw]
    rw [ContinuousLinearMap.adjoint_inner_left, T.c_adjoint_apply, inner_sub_right,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right, Complex.sub_re]
  have h3 : ‖W‖ ^ 2 =
      ∑ j ∈ d.I t, ∑ m ∈ d.I t,
        ∑ p ∈ range (TwoFieldData.tval t + j + 1),
        ∑ q ∈ range (TwoFieldData.tval t + m + 1),
          d.al t j p * d.al t m q * (⟪w j p, w m q⟫_ℂ).re := by
    rw [← T.re_inner_self, hW, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_inner, Complex.re_sum]
    have hinner_p : ∀ p ∈ range (TwoFieldData.tval t + j + 1),
        (⟪(d.al t j p : ℂ) • w j p, ∑ m ∈ d.I t, ∑ q ∈ range (TwoFieldData.tval t + m + 1),
          (d.al t m q : ℂ) • w m q⟫_ℂ).re =
        ∑ m ∈ d.I t, ∑ q ∈ range (TwoFieldData.tval t + m + 1),
          d.al t j p * d.al t m q * (⟪w j p, w m q⟫_ℂ).re := fun p _ => by
      rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hr, hr]
      ring
    rw [Finset.sum_congr rfl hinner_p, Finset.sum_comm]
  have h4 : ‖(d.b t : ℂ) • T.b (TwoFieldData.tval t) x ψ + W‖ ^ 2 =
      d.b t ^ 2 * ‖T.b (TwoFieldData.tval t) x ψ‖ ^ 2 +
        2 * d.b t * (⟪T.b (TwoFieldData.tval t) x ψ, W⟫_ℂ).re + ‖W‖ ^ 2 := by
    have h5 := norm_add_sq (𝕜 := ℂ) ((d.b t : ℂ) • T.b (TwoFieldData.tval t) x ψ) W
    rw [h5, norm_smul, mul_pow, inner_smul_left, Complex.conj_ofReal]
    have h6 : ‖(d.b t : ℂ)‖ ^ 2 = d.b t ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h6]
    change _ + 2 * ((d.b t : ℂ) * ⟪T.b (TwoFieldData.tval t) x ψ, W⟫_ℂ).re + _ = _
    rw [hr]
    ring
  rw [hF, h4, h1, h3]
  simp only [h2, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  ring

/-- Helper: `Close` for small forms on an `AsymptoticallyPlanar` sequence. -/
def SmallDiff (S : ℕ → LaughlinGap.JetSystem) (P Q : ∀ n, (S n).F → ℝ) : Prop :=
  LaughlinGap.SmallForm S fun n ψ => P n ψ - Q n ψ

lemma SmallDiff.of_eq {S : ℕ → LaughlinGap.JetSystem} {P Q : ∀ n, (S n).F → ℝ}
    (h : ∀ n ψ, P n ψ = Q n ψ) : SmallDiff S P Q := fun ε hε =>
  Eventually.of_forall fun n ψ => by
    change |P n ψ - Q n ψ| ≤ _
    rw [h n ψ, sub_self, abs_zero]
    exact mul_nonneg hε.le ((S n).h_nonneg ψ)

lemma SmallDiff.symm {S : ℕ → LaughlinGap.JetSystem} {P Q : ∀ n, (S n).F → ℝ}
    (h : SmallDiff S P Q) : SmallDiff S Q P := fun ε hε => by
  filter_upwards [h ε hε] with n h1 ψ
  change |Q n ψ - P n ψ| ≤ _
  rw [abs_sub_comm]; exact h1 ψ

lemma SmallDiff.add {S : ℕ → LaughlinGap.JetSystem} {P Q P' Q' : ∀ n, (S n).F → ℝ}
    (h : SmallDiff S P Q) (h' : SmallDiff S P' Q') :
    SmallDiff S (fun n ψ => P n ψ + P' n ψ) (fun n ψ => Q n ψ + Q' n ψ) := fun ε hε => by
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with n h1 h2 ψ
  have e : P n ψ + P' n ψ - (Q n ψ + Q' n ψ) = (P n ψ - Q n ψ) + (P' n ψ - Q' n ψ) := by ring
  rw [e]
  linarith [abs_add_le (P n ψ - Q n ψ) (P' n ψ - Q' n ψ), h1 ψ, h2 ψ]

lemma SmallDiff.sub {S : ℕ → LaughlinGap.JetSystem} {P Q P' Q' : ∀ n, (S n).F → ℝ}
    (h : SmallDiff S P Q) (h' : SmallDiff S P' Q') :
    SmallDiff S (fun n ψ => P n ψ - P' n ψ) (fun n ψ => Q n ψ - Q' n ψ) := fun ε hε => by
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with n h1 h2 ψ
  have e : P n ψ - P' n ψ - (Q n ψ - Q' n ψ) = (P n ψ - Q n ψ) - (P' n ψ - Q' n ψ) := by ring
  rw [e]
  linarith [abs_sub (P n ψ - Q n ψ) (P' n ψ - Q' n ψ), h1 ψ, h2 ψ]

lemma SmallDiff.trans {S : ℕ → LaughlinGap.JetSystem} {P Q R : ∀ n, (S n).F → ℝ}
    (h : SmallDiff S P Q) (h' : SmallDiff S Q R) : SmallDiff S P R := fun ε hε => by
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with n h1 h2 ψ
  linarith [abs_sub_le (P n ψ) (Q n ψ) (R n ψ), h1 ψ, h2 ψ]

lemma SmallDiff.const_mul {S : ℕ → LaughlinGap.JetSystem} {P Q : ∀ n, (S n).F → ℝ}
    (h : SmallDiff S P Q) (r : ℝ) :
    SmallDiff S (fun n ψ => r * P n ψ) (fun n ψ => r * Q n ψ) := fun ε hε => by
  have hr : 0 < |r| + 1 := by positivity
  filter_upwards [h (ε / (|r| + 1)) (div_pos hε hr)] with n h1 ψ
  rw [← mul_sub, abs_mul]
  calc |r| * |P n ψ - Q n ψ| ≤ (|r| + 1) * (ε / (|r| + 1) * (S n).h ψ) :=
        mul_le_mul (by linarith) (h1 ψ) (abs_nonneg _) hr.le
    _ = ε * (S n).h ψ := by field_simp

lemma SmallDiff.sum {S : ℕ → LaughlinGap.JetSystem} {ι : Type*} (s : Finset ι)
    {P Q : ι → ∀ n, (S n).F → ℝ} (h : ∀ i ∈ s, SmallDiff S (P i) (Q i)) :
    SmallDiff S (fun n ψ => ∑ i ∈ s, P i n ψ) (fun n ψ => ∑ i ∈ s, Q i n ψ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact SmallDiff.of_eq fun n ψ => by simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Replacing `KU j m x x` by `δ_{j, m}` inside an integrated inner product of `c l (b p ψ)` incurs `o(H)`. -/
private lemma KU_diag_replace {S : ℕ → LaughlinGap.JetSystem} (hS : LaughlinGap.AsymptoticallyPlanar S)
    (j m l₁ p₁ l₂ p₂ : ℕ) :
    SmallDiff S
      (fun n ψ => ∫ x, ((S n).KU j m x x *
        ⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re ∂(S n).μ)
      (fun n ψ => if j = m then
        ∫ x, (⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re ∂(S n).μ
      else 0) := by
  intro ε hε
  filter_upwards [LaughlinGap.jets_orthonormal hS j m (ε / 2) (half_pos hε),
    LaughlinGap.pair_level hS p₁ (1 / 4) (by norm_num),
    LaughlinGap.pair_level hS p₂ (1 / 4) (by norm_num),
    LaughlinGap.jets_orthonormal hS l₁ l₁ (1 / 4) (by norm_num),
    LaughlinGap.jets_orthonormal hS l₂ l₂ (1 / 4) (by norm_num)]
    with n hjm hp₁ hp₂ hl₁ hl₂ ψ
  have hcb_le : ∀ (l p : ℕ), (∀ x, ‖(S n).KU l l x x - if l = l then 1 else 0‖ ≤ 1 / 4) →
      |2 * ∫ x, ‖(S n).b p x ψ‖ ^ 2 ∂(S n).μ - (S n).h ψ| ≤ 1 / 4 * (S n).h ψ →
      ∫ x, ‖(S n).c l x ((S n).b p x ψ)‖ ^ 2 ∂(S n).μ ≤ (S n).h ψ := fun l p hl hp => by
    have hb_bm : LaughlinGap.BddSM fun x => (S n).b p x ψ :=
      ((S n).b_bddSM p).apply (LaughlinGap.BddSM.const ψ)
    have hcb_bm : LaughlinGap.BddSM fun x => (S n).c l x ((S n).b p x ψ) :=
      ((S n).c_bddSM l).apply hb_bm
    have hpt : ∀ x, ‖(S n).c l x ((S n).b p x ψ)‖ ^ 2 ≤ (5 / 4 : ℝ) * ‖(S n).b p x ψ‖ ^ 2 := fun x => by
      have h1 := hl x; rw [if_pos rfl] at h1
      have hre : ((S n).KU l l x x).re = ‖(S n).u l x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      have h2 := (Complex.abs_re_le_norm _).trans h1
      rw [Complex.sub_re, hre, Complex.one_re] at h2
      have hu : ‖(S n).u l x‖ ^ 2 ≤ 5 / 4 := by linarith [(abs_le.1 h2).2]
      have hc := ((S n).c l x).le_of_opNorm_le ((S n).norm_a_le _) ((S n).b p x ψ)
      calc ‖(S n).c l x ((S n).b p x ψ)‖ ^ 2 ≤ (‖(S n).u l x‖ * ‖(S n).b p x ψ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hc 2
        _ = ‖(S n).u l x‖ ^ 2 * ‖(S n).b p x ψ‖ ^ 2 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    have hint := integral_mono (hcb_bm.norm_sq.integrable (S n).μ)
      ((hb_bm.norm_sq.const_mul _).integrable (S n).μ) hpt
    rw [integral_const_mul] at hint
    have hp' : 2 * ∫ x, ‖(S n).b p x ψ‖ ^ 2 ∂(S n).μ ≤ (5 / 4 : ℝ) * (S n).h ψ := by
      linarith [(abs_le.1 hp).2]
    have hh_nn := (S n).h_nonneg ψ
    nlinarith
  have h1_le := hcb_le l₁ p₁ hl₁ (hp₁ ψ)
  have h2_le := hcb_le l₂ p₂ hl₂ (hp₂ ψ)
  have hcb1 : LaughlinGap.BddSM fun x => (S n).c l₁ x ((S n).b p₁ x ψ) :=
    ((S n).c_bddSM l₁).apply (((S n).b_bddSM p₁).apply (LaughlinGap.BddSM.const ψ))
  have hcb2 : LaughlinGap.BddSM fun x => (S n).c l₂ x ((S n).b p₂ x ψ) :=
    ((S n).c_bddSM l₂).apply (((S n).b_bddSM p₂).apply (LaughlinGap.BddSM.const ψ))
  have hK : LaughlinGap.BddSM fun x => (S n).KU j m x x := ((S n).u_bddSM j).inner ((S n).u_bddSM m)
  set δ : ℂ := if j = m then 1 else 0 with hδ_def
  have hdiff : ∫ x, ((S n).KU j m x x *
        ⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re ∂(S n).μ -
      (if j = m then ∫ x, (⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re ∂(S n).μ else 0) =
      ∫ x, (((S n).KU j m x x - δ) *
        ⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re ∂(S n).μ := by
    have hδ_int : (if j = m then ∫ x, (⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re ∂(S n).μ else 0) =
        ∫ x, (δ * ⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re ∂(S n).μ := by
      by_cases h : j = m
      · simp [h, hδ_def]
      · simp [h, hδ_def]
    rw [hδ_int, ← integral_sub ((hK.mul (hcb1.inner hcb2)).re.integrable _)
      (((LaughlinGap.BddSM.const δ).mul (hcb1.inner hcb2)).re.integrable _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [sub_mul, Complex.sub_re]
  rw [hdiff]
  have hpt : ∀ x, |(((S n).KU j m x x - δ) *
      ⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re| ≤
      (ε / 2) * (‖(S n).c l₁ x ((S n).b p₁ x ψ)‖ ^ 2 + ‖(S n).c l₂ x ((S n).b p₂ x ψ)‖ ^ 2) := fun x => by
    have h1 : |(((S n).KU j m x x - δ) *
        ⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re| ≤
        (ε / 2) * (‖(S n).c l₁ x ((S n).b p₁ x ψ)‖ * ‖(S n).c l₂ x ((S n).b p₂ x ψ)‖) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul (hjm x) (norm_inner_le_norm _ _)
        (norm_nonneg ⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ) (by positivity)
    have ham : ‖(S n).c l₁ x ((S n).b p₁ x ψ)‖ * ‖(S n).c l₂ x ((S n).b p₂ x ψ)‖ ≤
        ‖(S n).c l₁ x ((S n).b p₁ x ψ)‖ ^ 2 + ‖(S n).c l₂ x ((S n).b p₂ x ψ)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖(S n).c l₁ x ((S n).b p₁ x ψ)‖ - ‖(S n).c l₂ x ((S n).b p₂ x ψ)‖),
        sq_nonneg ‖(S n).c l₁ x ((S n).b p₁ x ψ)‖, sq_nonneg ‖(S n).c l₂ x ((S n).b p₂ x ψ)‖]
    exact h1.trans (mul_le_mul_of_nonneg_left ham (by positivity))
  have hbm_diff : LaughlinGap.BddSM fun x => (((S n).KU j m x x - δ) *
      ⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re :=
    ((hK.sub (LaughlinGap.BddSM.const δ)).mul (hcb1.inner hcb2)).re
  calc |∫ x, (((S n).KU j m x x - δ) *
          ⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re ∂(S n).μ|
      ≤ ∫ x, |(((S n).KU j m x x - δ) *
          ⟪(S n).c l₁ x ((S n).b p₁ x ψ), (S n).c l₂ x ((S n).b p₂ x ψ)⟫_ℂ).re| ∂(S n).μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (ε / 2) * (‖(S n).c l₁ x ((S n).b p₁ x ψ)‖ ^ 2 +
          ‖(S n).c l₂ x ((S n).b p₂ x ψ)‖ ^ 2) ∂(S n).μ :=
        integral_mono (hbm_diff.integrable _).abs
          (((hcb1.norm_sq.add hcb2.norm_sq).const_mul _).integrable _) hpt
    _ = (ε / 2) * (∫ x, ‖(S n).c l₁ x ((S n).b p₁ x ψ)‖ ^ 2 ∂(S n).μ +
          ∫ x, ‖(S n).c l₂ x ((S n).b p₂ x ψ)‖ ^ 2 ∂(S n).μ) := by
        rw [integral_const_mul, integral_add (hcb1.norm_sq.integrable _) (hcb2.norm_sq.integrable _)]
    _ ≤ (ε / 2) * ((S n).h ψ + (S n).h ψ) := mul_le_mul_of_nonneg_left (add_le_add h1_le h2_le) (by positivity)
    _ = ε * (S n).h ψ := by ring

/-- Integrated inner product of two finite real-coefficient linear combinations. -/
private lemma integral_re_inner_sum {Y F ι κ : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (s : Finset ι) (t : Finset κ) (α : ι → ℝ) (β : κ → ℝ) (f : ι → Y → F) (g : κ → Y → F)
    (hf : ∀ i ∈ s, LaughlinGap.BddSM (f i)) (hg : ∀ k ∈ t, LaughlinGap.BddSM (g k)) :
    ∫ x, (⟪∑ i ∈ s, (α i : ℂ) • f i x, ∑ k ∈ t, (β k : ℂ) • g k x⟫_ℂ).re ∂μ =
      ∑ i ∈ s, ∑ k ∈ t, α i * β k * ∫ x, (⟪f i x, g k x⟫_ℂ).re ∂μ := by
  have hr : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
  have h : ∀ x, (⟪∑ i ∈ s, (α i : ℂ) • f i x, ∑ k ∈ t, (β k : ℂ) • g k x⟫_ℂ).re =
      ∑ i ∈ s, ∑ k ∈ t, α i * β k * (⟪f i x, g k x⟫_ℂ).re := fun x => by
    rw [sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hr, hr, mul_assoc]
  simp only [h]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    · exact fun k hk => (((hf i hi).inner (hg k hk)).re.const_mul _).integrable μ
  · exact fun i hi => (LaughlinGap.BddSM.sum t fun k hk =>
      ((hf i hi).inner (hg k hk)).re.const_mul (α i * β k)).integrable μ

private lemma pull_five_sums {ι : Type*} (d : TwoFieldData) (s₀ : Finset ι)
    (f : Bool → ℕ → ℕ → ℕ → ℕ → ι → ℝ) :
    (∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
      ∑ p ∈ range (TwoFieldData.tval t + j + 1),
      ∑ q ∈ range (TwoFieldData.tval t + m + 1),
      ∑ i ∈ s₀, f t j m p q i) =
    ∑ i ∈ s₀, ∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
      ∑ p ∈ range (TwoFieldData.tval t + j + 1),
      ∑ q ∈ range (TwoFieldData.tval t + m + 1), f t j m p q i := by
  trans ∑ t : Bool, ∑ i ∈ s₀, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
      ∑ p ∈ range (TwoFieldData.tval t + j + 1),
      ∑ q ∈ range (TwoFieldData.tval t + m + 1), f t j m p q i
  · refine Finset.sum_congr rfl fun t _ => ?_
    trans ∑ j ∈ d.I t, ∑ i ∈ s₀, ∑ m ∈ d.I t,
        ∑ p ∈ range (TwoFieldData.tval t + j + 1),
        ∑ q ∈ range (TwoFieldData.tval t + m + 1), f t j m p q i
    · refine Finset.sum_congr rfl fun j _ => ?_
      trans ∑ m ∈ d.I t, ∑ i ∈ s₀,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1), f t j m p q i
      · refine Finset.sum_congr rfl fun m _ => ?_
        trans ∑ p ∈ range (TwoFieldData.tval t + j + 1), ∑ i ∈ s₀,
            ∑ q ∈ range (TwoFieldData.tval t + m + 1), f t j m p q i
        · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    · exact Finset.sum_comm
  · exact Finset.sum_comm

private lemma twoField_part4_eq_neg_RX (d : TwoFieldData) (T : LaughlinGap.JetSystem) (ψ : T.F) :
    (∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
      ∑ p ∈ range (TwoFieldData.tval t + j + 1),
      ∑ q ∈ range (TwoFieldData.tval t + m + 1),
        2 * d.al t j p * d.al t m q *
          ∑ D ∈ Finset.Icc 1 16, ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
            (LaughlinGap.s4 D r p (TwoFieldData.tval t + j - p) m *
              LaughlinGap.s4 D s q (TwoFieldData.tval t + m - q) j) *
              ∫ x, (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re ∂T.μ) =
    -d.RX T ψ := by
  let G : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun t j m p q D r s =>
    2 * d.al t j p * d.al t m q *
      ((LaughlinGap.s4 D r p (TwoFieldData.tval t + j - p) m *
        LaughlinGap.s4 D s q (TwoFieldData.tval t + m - q) j) *
        ∫ x, (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re ∂T.μ)
  have hlhs : (∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
      ∑ p ∈ range (TwoFieldData.tval t + j + 1),
      ∑ q ∈ range (TwoFieldData.tval t + m + 1),
        2 * d.al t j p * d.al t m q *
          ∑ D ∈ Finset.Icc 1 16, ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
            (LaughlinGap.s4 D r p (TwoFieldData.tval t + j - p) m *
              LaughlinGap.s4 D s q (TwoFieldData.tval t + m - q) j) *
              ∫ x, (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re ∂T.μ) =
      ∑ D ∈ Finset.Icc 1 16, ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
        ∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1), G t j m p q D r s := by
    trans (∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
        ∑ p ∈ range (TwoFieldData.tval t + j + 1),
        ∑ q ∈ range (TwoFieldData.tval t + m + 1),
        ∑ D ∈ Finset.Icc 1 16, ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
          G t j m p q D r s)
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => ?_
      simp only [G, Finset.mul_sum]
    · refine (pull_five_sums d (Finset.Icc 1 16) fun t j m p q D =>
        ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D, G t j m p q D r s).trans ?_
      refine Finset.sum_congr rfl fun D _ => ?_
      refine (pull_five_sums d (LaughlinGap.odds D) fun t j m p q r =>
        ∑ s ∈ LaughlinGap.odds D, G t j m p q D r s).trans ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      exact pull_five_sums d (LaughlinGap.odds D) fun t j m p q s => G t j m p q D r s
  rw [hlhs]
  unfold TwoFieldData.RX
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← neg_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold TwoFieldData.M
  have hfac : -(4 : ℝ) * (-(1 / 2 : ℝ) * (∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
      ∑ p ∈ range (TwoFieldData.tval t + j + 1), ∑ q ∈ range (TwoFieldData.tval t + m + 1),
        d.al t j p * d.al t m q *
          (LaughlinGap.s4 D r p (TwoFieldData.tval t + j - p) m *
            LaughlinGap.s4 D s q (TwoFieldData.tval t + m - q) j)) *
      ∫ x, (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re ∂T.μ) =
      2 * (∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
        ∑ p ∈ range (TwoFieldData.tval t + j + 1), ∑ q ∈ range (TwoFieldData.tval t + m + 1),
          d.al t j p * d.al t m q *
            (LaughlinGap.s4 D r p (TwoFieldData.tval t + j - p) m *
              LaughlinGap.s4 D s q (TwoFieldData.tval t + m - q) j)) *
        ∫ x, (⟪T.Om D D r x ψ, T.Om D D s x ψ⟫_ℂ).re ∂T.μ := by ring
  rw [hfac]
  simp only [G, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => by ring

set_option maxHeartbeats 600000 in
/-- **Surface averaging `(4.5)` on any `AsymptoticallyPlanar` sequence:**
`d.SX (S n) ψ = (b false ^ 2 + b true ^ 2) * h + ∑_{a < 17} planarTrimer a * r3 a + d.RX + o(H)`. -/
theorem two_field_averaging_asympt {S : ℕ → LaughlinGap.JetSystem}
    (hS : LaughlinGap.AsymptoticallyPlanar S) (d : TwoFieldData) :
    SmallDiff S
      (fun n ψ => d.SX (S n) ψ)
      (fun n ψ => (d.b false ^ 2 + d.b true ^ 2) * (S n).h ψ +
        ∑ a ∈ range 17, d.planarTrimer a * (S n).r3 a ψ + d.RX (S n) ψ) := by
  -- Helper: three-body inner product averaging for a fixed total degree N ≤ 16
  have h3_avg : ∀ {N p q : ℕ} (hp : p ≤ N) (hq : q ≤ N),
      SmallDiff S
        (fun n ψ => ∫ x, (⟪(S n).c (N - p) x ((S n).b p x ψ),
            (S n).c (N - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ)
        (fun n ψ => ∑ a ∈ range (N + 1),
            (LaughlinGap.s3 a N p * LaughlinGap.s3 a N q) * (1 / 3 * (S n).r3 a ψ)) := by
    intro N p q hp hq
    have heq : ∀ n ψ, ∫ x, (⟪(S n).c (N - p) x ((S n).b p x ψ),
          (S n).c (N - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ =
        ∑ a ∈ range (N + 1), ∑ a' ∈ range (N + 1),
          LaughlinGap.s3 a N p * LaughlinGap.s3 a' N q *
            ∫ x, (⟪(S n).Xi N a x ψ, (S n).Xi N a' x ψ⟫_ℂ).re ∂(S n).μ := fun n ψ => by
      have hXi_bm : ∀ z, LaughlinGap.BddSM fun x => (S n).Xi N z x ψ := fun z =>
        (LaughlinGap.BddSM.sum _ fun r _ =>
          (((S n).c_bddSM (N - r)).opMul ((S n).b_bddSM r)).const_smul _).apply
          (LaughlinGap.BddSM.const ψ)
      simp_rw [cb_expand_Xi (S n) hp _ ψ, cb_expand_Xi (S n) hq _ ψ]
      exact integral_re_inner_sum (S n).μ _ _ _ _ _ _ (fun a _ => hXi_bm a) (fun a' _ => hXi_bm a')
    refine (SmallDiff.of_eq heq).trans ?_
    refine SmallDiff.sum (range (N + 1)) fun a ha => ?_
    have haN : a ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have htarget : ∀ n ψ,
        (LaughlinGap.s3 a N p * LaughlinGap.s3 a N q) * (1 / 3 * (S n).r3 a ψ) =
        ∑ a' ∈ range (N + 1), LaughlinGap.s3 a N p * LaughlinGap.s3 a' N q *
          (if a = a' then ∫ x, ‖(S n).Xi a a x ψ‖ ^ 2 ∂(S n).μ else 0) := fun n ψ => by
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl, LaughlinGap.JetSystem.r3]; ring
      · intro a' _ ha'; simp [Ne.symm ha']
      · intro h; exact absurd ha h
    refine (SmallDiff.sum (range (N + 1)) fun a' ha' => ?_).trans (SmallDiff.symm (SmallDiff.of_eq htarget))
    exact SmallDiff.const_mul (LaughlinGap.average3 hS haN (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha'))) _
  -- Helper: four-body inner product averaging for a fixed total degree N ≤ 16
  have h4_avg : ∀ {N p₁ l₁ m₁ p₂ l₂ m₂ : ℕ} (h1 : p₁ + l₁ + m₁ = N) (h2 : p₂ + l₂ + m₂ = N)
      (hN : N ≤ 16),
      SmallDiff S
        (fun n ψ => ∫ x, (⟪(S n).c m₁ x ((S n).c l₁ x ((S n).b p₁ x ψ)),
            (S n).c m₂ x ((S n).c l₂ x ((S n).b p₂ x ψ))⟫_ℂ).re ∂(S n).μ)
        (fun n ψ => ∑ D ∈ Finset.Icc 1 16, ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
            (LaughlinGap.s4 D r p₁ l₁ m₁ * LaughlinGap.s4 D s p₂ l₂ m₂) *
              ∫ x, (⟪(S n).Om D D r x ψ, (S n).Om D D s x ψ⟫_ℂ).re ∂(S n).μ) := by
    intro N p₁ l₁ m₁ p₂ l₂ m₂ h1 h2 hN
    have heq : ∀ n ψ, ∫ x, (⟪(S n).c m₁ x ((S n).c l₁ x ((S n).b p₁ x ψ)),
          (S n).c m₂ x ((S n).c l₂ x ((S n).b p₂ x ψ))⟫_ℂ).re ∂(S n).μ =
        ∑ l ∈ levels4 N, ∑ l' ∈ levels4 N,
          LaughlinGap.s4 l.1 l.2 p₁ l₁ m₁ * LaughlinGap.s4 l'.1 l'.2 p₂ l₂ m₂ *
            ∫ x, (⟪(S n).Om N l.1 l.2 x ψ, (S n).Om N l'.1 l'.2 x ψ⟫_ℂ).re ∂(S n).μ := fun n ψ => by
      have hOm_bm : ∀ D r, LaughlinGap.BddSM fun x => (S n).Om N D r x ψ := fun D r =>
        (LaughlinGap.BddSM.sum _ fun a _ =>
          ((((S n).c_bddSM a.2.2).opMul ((S n).c_bddSM a.2.1)).opMul ((S n).b_bddSM a.1)).const_smul _).apply
          (LaughlinGap.BddSM.const ψ)
      simp_rw [ccb_expand_Om (S n) h1 _ ψ, ccb_expand_Om (S n) h2 _ ψ]
      exact integral_re_inner_sum (S n).μ _ _ _ _ _ _
        (fun l _ => hOm_bm l.1 l.2) (fun l' _ => hOm_bm l'.1 l'.2)
    refine (SmallDiff.of_eq heq).trans ?_
    have hdiag : SmallDiff S
        (fun n ψ => ∑ l ∈ levels4 N, ∑ l' ∈ levels4 N,
          LaughlinGap.s4 l.1 l.2 p₁ l₁ m₁ * LaughlinGap.s4 l'.1 l'.2 p₂ l₂ m₂ *
            ∫ x, (⟪(S n).Om N l.1 l.2 x ψ, (S n).Om N l'.1 l'.2 x ψ⟫_ℂ).re ∂(S n).μ)
        (fun n ψ => ∑ l ∈ levels4 N, ∑ l' ∈ levels4 N,
          LaughlinGap.s4 l.1 l.2 p₁ l₁ m₁ * LaughlinGap.s4 l'.1 l'.2 p₂ l₂ m₂ *
            if l.1 = l'.1 then ∫ x, (⟪(S n).Om l.1 l.1 l.2 x ψ, (S n).Om l.1 l.1 l'.2 x ψ⟫_ℂ).re ∂(S n).μ
            else 0) := by
      refine SmallDiff.sum (levels4 N) fun l hl => SmallDiff.sum (levels4 N) fun l' hl' => ?_
      simp only [levels4, Finset.mem_sigma, Finset.mem_range] at hl hl'
      exact SmallDiff.const_mul (LaughlinGap.average4 hS (Nat.lt_succ_iff.1 hl.1) (Nat.lt_succ_iff.1 hl'.1) hl.2 hl'.2) _
    refine hdiag.trans (SmallDiff.of_eq fun n ψ => ?_)
    -- Collapse ∑ l ∈ levels4 N, ∑ l' ∈ levels4 N, (if l.1 = l'.1 ...) into ∑ D ∈ Icc 1 16, ∑ r, ∑ s
    have hcol : ∑ l ∈ levels4 N, ∑ l' ∈ levels4 N,
        LaughlinGap.s4 l.1 l.2 p₁ l₁ m₁ * LaughlinGap.s4 l'.1 l'.2 p₂ l₂ m₂ *
          (if l.1 = l'.1 then ∫ x, (⟪(S n).Om l.1 l.1 l.2 x ψ, (S n).Om l.1 l.1 l'.2 x ψ⟫_ℂ).re ∂(S n).μ else 0) =
        ∑ D ∈ range (N + 1), ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
          (LaughlinGap.s4 D r p₁ l₁ m₁ * LaughlinGap.s4 D s p₂ l₂ m₂) *
            ∫ x, (⟪(S n).Om D D r x ψ, (S n).Om D D s x ψ⟫_ℂ).re ∂(S n).μ := by
      simp only [levels4, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single D]
      · refine Finset.sum_congr rfl fun s _ => by simp
      · intro D' _ hD'
        refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hD']
      · intro h; exact absurd hD h
    rw [hcol]
    -- Show D = 0 has odds 0 = ∅ and D > N has s4 D r p₁ l₁ m₁ = 0 (since p₁ + l₁ + m₁ = N < D)
    have hsub1 : range (N + 1) \ {0} ⊆ Finset.Icc 1 16 := by
      intro D hD
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc] at hD ⊢
      omega
    have hzero : ∑ r ∈ LaughlinGap.odds 0, ∑ s ∈ LaughlinGap.odds 0,
        (LaughlinGap.s4 0 r p₁ l₁ m₁ * LaughlinGap.s4 0 s p₂ l₂ m₂) *
          ∫ x, (⟪(S n).Om 0 0 r x ψ, (S n).Om 0 0 s x ψ⟫_ℂ).re ∂(S n).μ = 0 := by
      have : LaughlinGap.odds 0 = ∅ := by decide
      simp [this]
    have hbig : ∀ D ∈ Finset.Icc 1 16, D ∉ range (N + 1) →
        ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
          (LaughlinGap.s4 D r p₁ l₁ m₁ * LaughlinGap.s4 D s p₂ l₂ m₂) *
            ∫ x, (⟪(S n).Om D D r x ψ, (S n).Om D D s x ψ⟫_ℂ).re ∂(S n).μ = 0 := by
      intro D _ hD
      rw [Finset.mem_range] at hD
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      have h0 : LaughlinGap.s4 D r p₁ l₁ m₁ = 0 := by
        unfold LaughlinGap.s4
        rw [ite_eq_right]
        omega
      rw [h0, zero_mul, zero_mul]
    rw [← Finset.sum_sdiff (show {0} ⊆ range (N + 1) by simp), Finset.sum_singleton, hzero, add_zero]
    exact Finset.sum_subset hsub1 fun D hD hDnot => by
      have hDne : D ≠ 0 := by
        have := (Finset.mem_Icc.1 hD).1; omega
      have hDnot' : D ∉ range (N + 1) := by
        intro hmem; exact hDnot (Finset.mem_sdiff.2 ⟨hmem, by simp [hDne]⟩)
      exact hbig D hD hDnot'
  -- Now expand SX (S n) ψ using norm_sq_twoField!
  have hSX_split : ∀ n ψ, d.SX (S n) ψ =
      (∑ t : Bool, d.b t ^ 2 * (2 * ∫ x, ‖(S n).b (TwoFieldData.tval t) x ψ‖ ^ 2 ∂(S n).μ))
      + (∑ t : Bool, ∑ j ∈ d.I t, ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          4 * d.b t * d.al t j p *
            ∫ x, (⟪(S n).c j x ((S n).b (TwoFieldData.tval t) x ψ),
              (S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)⟫_ℂ).re ∂(S n).μ)
      + (∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            2 * d.al t j p * d.al t m q *
              ∫ x, ((S n).KU j m x x *
                ⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
                  (S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ)
      - (∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            2 * d.al t j p * d.al t m q *
              ∫ x, (⟪(S n).c m x ((S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)),
                (S n).c j x ((S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ))⟫_ℂ).re ∂(S n).μ) := by
    intro n ψ
    unfold TwoFieldData.SX
    have hb : ∀ p, LaughlinGap.BddSM fun x => (S n).b p x ψ := fun p =>
      ((S n).b_bddSM p).apply (LaughlinGap.BddSM.const ψ)
    have hcb : ∀ j p, LaughlinGap.BddSM fun x => (S n).c j x ((S n).b p x ψ) := fun j p =>
      ((S n).c_bddSM j).apply (hb p)
    have hccb : ∀ k j p, LaughlinGap.BddSM fun x => (S n).c k x ((S n).c j x ((S n).b p x ψ)) :=
      fun k j p => ((S n).c_bddSM k).apply (hcb j p)
    have hK : ∀ j m, LaughlinGap.BddSM fun x => (S n).KU j m x x := fun j m =>
      ((S n).u_bddSM j).inner ((S n).u_bddSM m)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [norm_sq_twoField d (S n) t _ ψ]
    have i1 := ((hb (TwoFieldData.tval t)).norm_sq.const_mul (d.b t ^ 2)).integrable (S n).μ
    have i2 := (LaughlinGap.BddSM.sum (d.I t) fun j _ =>
      LaughlinGap.BddSM.sum (range (TwoFieldData.tval t + j + 1)) fun p _ =>
        ((hcb j (TwoFieldData.tval t)).inner (hcb (TwoFieldData.tval t + j - p) p)).re.const_mul
          (2 * d.b t * d.al t j p)).integrable (S n).μ
    have i3 := (LaughlinGap.BddSM.sum (d.I t) fun j _ => LaughlinGap.BddSM.sum (d.I t) fun m _ =>
      LaughlinGap.BddSM.sum (range (TwoFieldData.tval t + j + 1)) fun p _ =>
      LaughlinGap.BddSM.sum (range (TwoFieldData.tval t + m + 1)) fun q _ =>
        ((hK j m).mul ((hcb (TwoFieldData.tval t + j - p) p).inner
          (hcb (TwoFieldData.tval t + m - q) q))).re.const_mul (d.al t j p * d.al t m q)).integrable (S n).μ
    have i4 := (LaughlinGap.BddSM.sum (d.I t) fun j _ => LaughlinGap.BddSM.sum (d.I t) fun m _ =>
      LaughlinGap.BddSM.sum (range (TwoFieldData.tval t + j + 1)) fun p _ =>
      LaughlinGap.BddSM.sum (range (TwoFieldData.tval t + m + 1)) fun q _ =>
        ((hccb m (TwoFieldData.tval t + j - p) p).inner
          (hccb j (TwoFieldData.tval t + m - q) q)).re.const_mul (d.al t j p * d.al t m q)).integrable (S n).μ
    have i23 : Integrable (fun x =>
        (∑ j ∈ d.I t, ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          2 * d.b t * d.al t j p *
            (⟪(S n).c j x ((S n).b (TwoFieldData.tval t) x ψ),
              (S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)⟫_ℂ).re) +
        (∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            d.al t j p * d.al t m q *
              ((S n).KU j m x x *
                ⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
                  (S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ)⟫_ℂ).re)) (S n).μ :=
      i2.add i3
    have i123 : Integrable (fun x =>
        d.b t ^ 2 * ‖(S n).b (TwoFieldData.tval t) x ψ‖ ^ 2 +
        ((∑ j ∈ d.I t, ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          2 * d.b t * d.al t j p *
            (⟪(S n).c j x ((S n).b (TwoFieldData.tval t) x ψ),
              (S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)⟫_ℂ).re) +
        (∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            d.al t j p * d.al t m q *
              ((S n).KU j m x x *
                ⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
                  (S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ)⟫_ℂ).re))) (S n).μ :=
      i1.add i23
    rw [integral_sub i123 i4, integral_add i1 i23, integral_add i2 i3,
      integral_const_mul, mul_sub, mul_add, mul_add]
    have s2 : 2 * ∫ x, ∑ j ∈ d.I t, ∑ p ∈ range (TwoFieldData.tval t + j + 1),
        2 * d.b t * d.al t j p *
          (⟪(S n).c j x ((S n).b (TwoFieldData.tval t) x ψ),
            (S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)⟫_ℂ).re ∂(S n).μ =
        ∑ j ∈ d.I t, ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          4 * d.b t * d.al t j p *
            ∫ x, (⟪(S n).c j x ((S n).b (TwoFieldData.tval t) x ψ),
              (S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)⟫_ℂ).re ∂(S n).μ := by
      rw [integral_finsetSum _ fun j _ => (LaughlinGap.BddSM.sum _ fun p _ =>
        ((hcb j (TwoFieldData.tval t)).inner (hcb (TwoFieldData.tval t + j - p) p)).re.const_mul _).integrable _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun p _ =>
        (((hcb j (TwoFieldData.tval t)).inner (hcb (TwoFieldData.tval t + j - p) p)).re.const_mul _).integrable _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_const_mul]; ring
    have s3 : 2 * ∫ x, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
        ∑ p ∈ range (TwoFieldData.tval t + j + 1),
        ∑ q ∈ range (TwoFieldData.tval t + m + 1),
          d.al t j p * d.al t m q *
            ((S n).KU j m x x *
              ⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
                (S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ =
        ∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            2 * d.al t j p * d.al t m q *
              ∫ x, ((S n).KU j m x x *
                ⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
                  (S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ := by
      have hi : ∀ j m p q, Integrable (fun x => d.al t j p * d.al t m q *
          ((S n).KU j m x x * ⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
            (S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ)⟫_ℂ).re) (S n).μ :=
        fun j m p q => (((hK j m).mul ((hcb _ _).inner (hcb _ _))).re.const_mul _).integrable _
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun m _ =>
            integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi j m p q,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun p _ =>
            integrable_finsetSum _ fun q _ => hi j m p q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi j m p q,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum _ fun q _ => hi j m p q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul]; ring
    have s4 : 2 * ∫ x, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
        ∑ p ∈ range (TwoFieldData.tval t + j + 1),
        ∑ q ∈ range (TwoFieldData.tval t + m + 1),
          d.al t j p * d.al t m q *
            (⟪(S n).c m x ((S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)),
              (S n).c j x ((S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ))⟫_ℂ).re ∂(S n).μ =
        ∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            2 * d.al t j p * d.al t m q *
              ∫ x, (⟪(S n).c m x ((S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)),
                (S n).c j x ((S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ))⟫_ℂ).re ∂(S n).μ := by
      have hi : ∀ j m p q, Integrable (fun x => d.al t j p * d.al t m q *
          (⟪(S n).c m x ((S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)),
            (S n).c j x ((S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ))⟫_ℂ).re) (S n).μ :=
        fun j m p q => (((hccb _ _ _).inner (hccb _ _ _)).re.const_mul _).integrable _
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun m _ =>
            integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi j m p q,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun p _ =>
            integrable_finsetSum _ fun q _ => hi j m p q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi j m p q,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum _ fun q _ => hi j m p q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul]; ring
    rw [s2, s3, s4]
    ring
  -- Part 1: Bare term ≈ (b false ^ 2 + b true ^ 2) * h
  have hpart1 : SmallDiff S
      (fun n ψ => ∑ t : Bool, d.b t ^ 2 * (2 * ∫ x, ‖(S n).b (TwoFieldData.tval t) x ψ‖ ^ 2 ∂(S n).μ))
      (fun n ψ => (d.b false ^ 2 + d.b true ^ 2) * (S n).h ψ) := by
    refine (SmallDiff.sum Finset.univ fun t _ =>
      SmallDiff.const_mul (LaughlinGap.pair_level hS (TwoFieldData.tval t)) (d.b t ^ 2)).trans
      (SmallDiff.of_eq fun n ψ => by rw [Fintype.sum_bool]; ring)
  -- Part 2 & 3: Three-body terms ≈ ∑ a ∈ range 17, d.planarTrimer a * r3 a
  have hpart2 : SmallDiff S
      (fun n ψ => ∑ t : Bool, ∑ j ∈ d.I t, ∑ p ∈ range (TwoFieldData.tval t + j + 1),
        4 * d.b t * d.al t j p *
          ∫ x, (⟪(S n).c j x ((S n).b (TwoFieldData.tval t) x ψ),
            (S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)⟫_ℂ).re ∂(S n).μ)
      (fun n ψ => (2 / 3 : ℝ) * ∑ t : Bool, ∑ j ∈ d.I t,
        ∑ a ∈ range (TwoFieldData.tval t + j + 1),
          (2 * d.b t * LaughlinGap.s3 a (TwoFieldData.tval t + j) (TwoFieldData.tval t) *
            d.Xcoeff t a (TwoFieldData.tval t + j)) * (S n).r3 a ψ) := by
    have hstep : SmallDiff S
        (fun n ψ => ∑ t : Bool, ∑ j ∈ d.I t, ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          4 * d.b t * d.al t j p *
            ∫ x, (⟪(S n).c j x ((S n).b (TwoFieldData.tval t) x ψ),
              (S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)⟫_ℂ).re ∂(S n).μ)
        (fun n ψ => ∑ t : Bool, ∑ j ∈ d.I t, ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          4 * d.b t * d.al t j p *
            ∑ a ∈ range (TwoFieldData.tval t + j + 1),
              (LaughlinGap.s3 a (TwoFieldData.tval t + j) (TwoFieldData.tval t) *
                LaughlinGap.s3 a (TwoFieldData.tval t + j) p) * (1 / 3 * (S n).r3 a ψ)) := by
      refine SmallDiff.sum Finset.univ fun t _ => SmallDiff.sum (d.I t) fun j _ =>
        SmallDiff.sum (range (TwoFieldData.tval t + j + 1)) fun p hp => ?_
      have hp' : p ≤ TwoFieldData.tval t + j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
      have hj_eq : TwoFieldData.tval t + j - TwoFieldData.tval t = j := Nat.add_sub_cancel_left _ _
      have havg := h3_avg (N := TwoFieldData.tval t + j) (p := TwoFieldData.tval t) (q := p)
        (Nat.le_add_right _ _) hp'
      rw [hj_eq] at havg
      exact havg.const_mul _
    refine hstep.trans (SmallDiff.of_eq fun n ψ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold TwoFieldData.Xcoeff
    rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hpart3 : SmallDiff S
      (fun n ψ => ∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
        ∑ p ∈ range (TwoFieldData.tval t + j + 1),
        ∑ q ∈ range (TwoFieldData.tval t + m + 1),
          2 * d.al t j p * d.al t m q *
            ∫ x, ((S n).KU j m x x *
              ⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
                (S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ)
      (fun n ψ => (2 / 3 : ℝ) * ∑ t : Bool, ∑ j ∈ d.I t,
        ∑ a ∈ range (TwoFieldData.tval t + j + 1),
          d.Xcoeff t a (TwoFieldData.tval t + j) ^ 2 * (S n).r3 a ψ) := by
    have hstep1 : SmallDiff S
        (fun n ψ => ∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            2 * d.al t j p * d.al t m q *
              ∫ x, ((S n).KU j m x x *
                ⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
                  (S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ)
        (fun n ψ => ∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            2 * d.al t j p * d.al t m q *
              (if j = m then
                ∫ x, (⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
                  (S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ
              else 0)) :=
      SmallDiff.sum Finset.univ fun t _ => SmallDiff.sum (d.I t) fun j _ =>
        SmallDiff.sum (d.I t) fun m _ =>
        SmallDiff.sum (range (TwoFieldData.tval t + j + 1)) fun p _ =>
        SmallDiff.sum (range (TwoFieldData.tval t + m + 1)) fun q _ =>
          (KU_diag_replace hS j m _ p _ q).const_mul _
    have hcollapse : ∀ n ψ,
        (∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            2 * d.al t j p * d.al t m q *
              (if j = m then
                ∫ x, (⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
                  (S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ
              else 0)) =
        ∑ t : Bool, ∑ j ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + j + 1),
            2 * d.al t j p * d.al t j q *
              ∫ x, (⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
                (S n).c (TwoFieldData.tval t + j - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ := fun n ψ => by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp
      · intro m _ hm
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by simp [Ne.symm hm]
      · intro h; exact absurd hj h
    have hstep2 : SmallDiff S
        (fun n ψ => ∑ t : Bool, ∑ j ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + j + 1),
            2 * d.al t j p * d.al t j q *
              ∫ x, (⟪(S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ),
                (S n).c (TwoFieldData.tval t + j - q) x ((S n).b q x ψ)⟫_ℂ).re ∂(S n).μ)
        (fun n ψ => ∑ t : Bool, ∑ j ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + j + 1),
            2 * d.al t j p * d.al t j q *
              ∑ a ∈ range (TwoFieldData.tval t + j + 1),
                (LaughlinGap.s3 a (TwoFieldData.tval t + j) p *
                  LaughlinGap.s3 a (TwoFieldData.tval t + j) q) * (1 / 3 * (S n).r3 a ψ)) :=
      SmallDiff.sum Finset.univ fun t _ => SmallDiff.sum (d.I t) fun j _ =>
        SmallDiff.sum (range (TwoFieldData.tval t + j + 1)) fun p hp =>
        SmallDiff.sum (range (TwoFieldData.tval t + j + 1)) fun q hq =>
          (h3_avg (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp))
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq))).const_mul _
    refine (hstep1.trans ((SmallDiff.of_eq hcollapse).trans hstep2)).trans (SmallDiff.of_eq fun n ψ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.mul_sum]
    trans ∑ a ∈ range (TwoFieldData.tval t + j + 1),
        ∑ p ∈ range (TwoFieldData.tval t + j + 1),
        ∑ q ∈ range (TwoFieldData.tval t + j + 1),
          2 * d.al t j p * d.al t j q *
            ((LaughlinGap.s3 a (TwoFieldData.tval t + j) p *
              LaughlinGap.s3 a (TwoFieldData.tval t + j) q) * (1 / 3 * (S n).r3 a ψ))
    · trans ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ a ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + j + 1),
            2 * d.al t j p * d.al t j q *
              ((LaughlinGap.s3 a (TwoFieldData.tval t + j) p *
                LaughlinGap.s3 a (TwoFieldData.tval t + j) q) * (1 / 3 * (S n).r3 a ψ))
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun a _ => ?_
      unfold TwoFieldData.Xcoeff
      rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
  -- Combine Part 2 + Part 3 into ∑ a ∈ range 17, d.planarTrimer a * r3 a
  have hpart23_eq : ∀ n ψ,
      ((2 / 3 : ℝ) * ∑ t : Bool, ∑ j ∈ d.I t,
        ∑ a ∈ range (TwoFieldData.tval t + j + 1),
          (2 * d.b t * LaughlinGap.s3 a (TwoFieldData.tval t + j) (TwoFieldData.tval t) *
            d.Xcoeff t a (TwoFieldData.tval t + j)) * (S n).r3 a ψ) +
      ((2 / 3 : ℝ) * ∑ t : Bool, ∑ j ∈ d.I t,
        ∑ a ∈ range (TwoFieldData.tval t + j + 1),
          d.Xcoeff t a (TwoFieldData.tval t + j) ^ 2 * (S n).r3 a ψ) =
      ∑ a ∈ range 17, d.planarTrimer a * (S n).r3 a ψ := by
    intro n ψ
    unfold TwoFieldData.planarTrimer
    have hdeg_j : ∀ t, ∀ j ∈ d.I t, TwoFieldData.tval t + j ≤ 16 := fun t j hj => by
      have h := d.deg_le t j hj j hj
      unfold TwoFieldData.tval; omega
    -- First combine the two sums on the LHS and extend a to range 17 (since Xcoeff t a T = 0 for a > T)
    have hX_zero : ∀ t a T, T < a → d.Xcoeff t a T = 0 := fun t a T hTa => by
      unfold TwoFieldData.Xcoeff
      split_ifs
      · refine Finset.sum_eq_zero fun p _ => ?_
        rw [LaughlinGap.s3, coup_of_lt _ _ hTa, mul_zero]
      · rfl
    have hX_out : ∀ t a T, (TwoFieldData.tval t ≤ T → T - TwoFieldData.tval t ∉ d.I t) →
        d.Xcoeff t a T = 0 := fun t a T hnot => by
      unfold TwoFieldData.Xcoeff
      split_ifs with hle
      · refine Finset.sum_eq_zero fun p _ => ?_
        simp [TwoFieldData.al, hnot hle]
      · rfl
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hcomb : ∑ t : Bool, (∑ j ∈ d.I t, ∑ a ∈ range (TwoFieldData.tval t + j + 1),
          (2 * d.b t * LaughlinGap.s3 a (TwoFieldData.tval t + j) (TwoFieldData.tval t) *
            d.Xcoeff t a (TwoFieldData.tval t + j)) * (S n).r3 a ψ +
        ∑ j ∈ d.I t, ∑ a ∈ range (TwoFieldData.tval t + j + 1),
          d.Xcoeff t a (TwoFieldData.tval t + j) ^ 2 * (S n).r3 a ψ) =
        ∑ a ∈ range 17, (∑ t : Bool, ∑ T ∈ range 17,
          (2 * d.b t * LaughlinGap.s3 a T (TwoFieldData.tval t) * d.Xcoeff t a T +
            d.Xcoeff t a T ^ 2)) * (S n).r3 a ψ := by
      have h1 : ∀ t : Bool,
          (∑ j ∈ d.I t, ∑ a ∈ range (TwoFieldData.tval t + j + 1),
              (2 * d.b t * LaughlinGap.s3 a (TwoFieldData.tval t + j) (TwoFieldData.tval t) *
                d.Xcoeff t a (TwoFieldData.tval t + j)) * (S n).r3 a ψ +
            ∑ j ∈ d.I t, ∑ a ∈ range (TwoFieldData.tval t + j + 1),
              d.Xcoeff t a (TwoFieldData.tval t + j) ^ 2 * (S n).r3 a ψ) =
          ∑ a ∈ range 17, ∑ T ∈ range 17,
            (2 * d.b t * LaughlinGap.s3 a T (TwoFieldData.tval t) * d.Xcoeff t a T +
              d.Xcoeff t a T ^ 2) * (S n).r3 a ψ := fun t => by
        rw [← Finset.sum_add_distrib]
        have hstep : ∀ j ∈ d.I t,
            (∑ a ∈ range (TwoFieldData.tval t + j + 1),
                (2 * d.b t * LaughlinGap.s3 a (TwoFieldData.tval t + j) (TwoFieldData.tval t) *
                  d.Xcoeff t a (TwoFieldData.tval t + j)) * (S n).r3 a ψ +
              ∑ a ∈ range (TwoFieldData.tval t + j + 1),
                d.Xcoeff t a (TwoFieldData.tval t + j) ^ 2 * (S n).r3 a ψ) =
            ∑ a ∈ range 17,
              (2 * d.b t * LaughlinGap.s3 a (TwoFieldData.tval t + j) (TwoFieldData.tval t) *
                d.Xcoeff t a (TwoFieldData.tval t + j) +
                d.Xcoeff t a (TwoFieldData.tval t + j) ^ 2) * (S n).r3 a ψ := fun j hj => by
          rw [← Finset.sum_add_distrib]
          have hsub : range (TwoFieldData.tval t + j + 1) ⊆ range 17 :=
            Finset.range_subset_range.2 (by have := hdeg_j t j hj; omega)
          rw [Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun a _ => by ring
          · intro a _ ha
            rw [Finset.mem_range] at ha
            have hlt : TwoFieldData.tval t + j < a := by omega
            simp [hX_zero t a _ hlt]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        -- Reindex j ∈ d.I t ↔ T = tval t + j ∈ range 17
        refine Finset.sum_bij_ne_zero (fun j _ _ => TwoFieldData.tval t + j)
          (fun j hj _ => Finset.mem_range.2 (by have := hdeg_j t j hj; omega))
          (fun j₁ _ _ j₂ _ _ heq => by omega)
          (fun T hT hne => ?_)
          (fun _ _ _ => rfl)
        have hle : TwoFieldData.tval t ≤ T := by
          by_contra hlt
          push Not at hlt
          have h0 : d.Xcoeff t a T = 0 := by simp [TwoFieldData.Xcoeff, Nat.not_le.2 hlt]
          exact hne (by simp [h0])
        have hmem : T - TwoFieldData.tval t ∈ d.I t := by
          by_contra hnot
          have h0 : d.Xcoeff t a T = 0 := hX_out t a T (fun _ => hnot)
          exact hne (by simp [h0])
        exact ⟨T - TwoFieldData.tval t, hmem, by
          intro h0; exact hne (by simpa [Nat.add_sub_of_le hle] using h0),
          Nat.add_sub_of_le hle⟩
      rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
    rw [hcomb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  -- Part 4: Four-body term ≈ - d.RX (S n) ψ (so subtracting it gives + d.RX!)
  have hpart4 : SmallDiff S
      (fun n ψ => ∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
        ∑ p ∈ range (TwoFieldData.tval t + j + 1),
        ∑ q ∈ range (TwoFieldData.tval t + m + 1),
          2 * d.al t j p * d.al t m q *
            ∫ x, (⟪(S n).c m x ((S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)),
              (S n).c j x ((S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ))⟫_ℂ).re ∂(S n).μ)
      (fun n ψ => -d.RX (S n) ψ) := by
    have hstep : SmallDiff S
        (fun n ψ => ∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            2 * d.al t j p * d.al t m q *
              ∫ x, (⟪(S n).c m x ((S n).c (TwoFieldData.tval t + j - p) x ((S n).b p x ψ)),
                (S n).c j x ((S n).c (TwoFieldData.tval t + m - q) x ((S n).b q x ψ))⟫_ℂ).re ∂(S n).μ)
        (fun n ψ => ∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
          ∑ p ∈ range (TwoFieldData.tval t + j + 1),
          ∑ q ∈ range (TwoFieldData.tval t + m + 1),
            2 * d.al t j p * d.al t m q *
              ∑ D ∈ Finset.Icc 1 16, ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
                (LaughlinGap.s4 D r p (TwoFieldData.tval t + j - p) m *
                  LaughlinGap.s4 D s q (TwoFieldData.tval t + m - q) j) *
                  ∫ x, (⟪(S n).Om D D r x ψ, (S n).Om D D s x ψ⟫_ℂ).re ∂(S n).μ) := by
      refine SmallDiff.sum Finset.univ fun t _ => SmallDiff.sum (d.I t) fun j hj =>
        SmallDiff.sum (d.I t) fun m hm =>
        SmallDiff.sum (range (TwoFieldData.tval t + j + 1)) fun p hp =>
        SmallDiff.sum (range (TwoFieldData.tval t + m + 1)) fun q hq => ?_
      have hdeg := d.deg_le t j hj m hm
      have hp' : p ≤ TwoFieldData.tval t + j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
      have hq' : q ≤ TwoFieldData.tval t + m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
      have h1 : p + (TwoFieldData.tval t + j - p) + m = TwoFieldData.tval t + j + m := by omega
      have h2 : q + (TwoFieldData.tval t + m - q) + j = TwoFieldData.tval t + j + m := by omega
      have hN : TwoFieldData.tval t + j + m ≤ 16 := by unfold TwoFieldData.tval; exact hdeg
      exact (h4_avg h1 h2 hN).const_mul _
    exact hstep.trans (SmallDiff.of_eq fun n ψ => twoField_part4_eq_neg_RX d (S n) ψ)
  -- Combine all 4 parts!
  have h123 := (hpart1.add ((hpart2.add hpart3).trans (SmallDiff.of_eq hpart23_eq))).sub hpart4
  refine (SmallDiff.of_eq fun n ψ => ?_).trans (h123.trans (SmallDiff.of_eq fun n ψ => by ring))
  rw [hSX_split]; ring

/-! ## Theorem 1 (`thm:gap`), compact families, auxiliary sequences, and Corollary 2 -/

/-- Weighted summability `∑ (k + 1)^2 t_k < ∞` deduced from `[ST, §1.3]`'s polynomial-times-`2^{-k}`
decay `t_decay` (`t_k ≤ C (k + 1)^{10} 2^{-k}`). -/
theorem TwoFieldPlanarInput.t_summable {h_val c4_val B_val : ℝ}
    (ST : TwoFieldPlanarInput h_val c4_val B_val) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ST.t_w k := by
  obtain ⟨C, hC0, hC⟩ := ST.t_decay
  have hbase : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 12 * (1 / 2 : ℝ) ^ k := by
    refine summable_of_ratio_test_tendsto_lt_one (l := (1 / 2 : ℝ)) (by norm_num) ?_ ?_
    · filter_upwards with k
      exact ne_of_gt (by positivity)
    · have hlim : Tendsto (fun k : ℕ =>
          (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) ^ 12 * (1 / 2 : ℝ)) atTop (𝓝 (1 ^ 12 * (1 / 2 : ℝ))) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) := by
          refine tendsto_const_nhds.add ?_
          exact tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
          rw [add_zero] at h1
          refine h1.congr fun k => ?_
          have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          field_simp [hpos.ne']
        exact (h2.pow 12).mul tendsto_const_nhds
      rw [one_pow, one_mul] at hlim
      refine hlim.congr fun k => ?_
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hpos1 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
      have hhalf : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      simp only [Nat.cast_add, Nat.cast_one, Real.norm_eq_abs, pow_succ]
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity), div_pow]
      field_simp [hpos.ne', hhalf.ne']
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (ST.t_nonneg k))
    (fun k => ?_) (hbase.mul_left C)
  have h1 := hC k
  have h2 : ((k : ℝ) + 1) ^ 2 * ST.t_w k ≤
      ((k : ℝ) + 1) ^ 2 * (C * ((k : ℝ) + 1) ^ 10 * (1 / 2 : ℝ) ^ k) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith [show ((k : ℝ) + 1) ^ 2 * (C * ((k : ℝ) + 1) ^ 10 * (1 / 2 : ℝ) ^ k) =
    C * (((k : ℝ) + 1) ^ 12 * (1 / 2 : ℝ) ^ k) by ring]

/-- General form of Theorem 1 (`thm:gap`) on a `PlanarFamily`, given the `PlanarFamily` form of
Lemma 4 (`hswap`). Yields `(L₀, δ₀)` with `c H + (1/14) D ≤ ‖H ψ‖^2` for all `L₀ ≤ S.L`,
`S.Near δ₀`. -/
theorem theorem_1_general_of_swap {F2 : LaughlinSurface.DbarL2Estimate}
    (ST : SeidelTangTwoFieldInput) {A : ℝ} (PF : PlanarFamily F2 A)
    (hswap : ∀ (k : ℕ) {η : ℝ}, 0 < η →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ q : ℕ in atTop,
        ∀ S : LaughlinSurface.SurfaceModel A, PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
          ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q),
            ∃ (Gk : S.V →L[ℂ] S.V) (Mk : TensorVU S.V S.U →L[ℂ] TensorVU S.V S.U),
              (∀ ψ : S.F, 0 ≤ (⟪ψ, S.E2 Gk ψ⟫_ℂ).re - (⟪ψ, S.E3 Mk ψ⟫_ℂ).re) ∧
              ‖Gk - 1‖ ≤ η ∧
              ∀ ψ : S.F,
                |(⟪ψ, S.E3 Mk ψ⟫_ℂ).re -
                  ∑ a ∈ Finset.range (m + 1), ell k a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ| ≤
                    η * (⟪ψ, S.H ψ⟫_ℂ).re)
    {c : ℝ} (hc : c < cT) :
    ∃ (L₀ δ₀ : ℝ), 1 ≤ L₀ ∧ 0 < δ₀ ∧
      ∀ S : LaughlinSurface.SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
        ∀ ψ : S.F,
          c * (⟪ψ, S.H ψ⟫_ℂ).re + (1 / 14 : ℝ) * (⟪ψ, S.D ψ⟫_ℂ).re ≤ ‖S.H ψ‖ ^ 2 := by
  set ε : ℝ := (cT - c) / 4 with hε_def
  have hε : 0 < ε := by linarith
  -- Package ST.σ as a Finsupp ℕ →₀ ℝ supported in range 10
  let fσ : ℕ →₀ ℝ := ∑ a ∈ Finset.range 10, Finsupp.single a (ST.σ a)
  have hfσ_apply : ∀ a : ℕ, fσ a = ST.σ a := fun a => by
    simp only [fσ, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]
    by_cases ha : a < 10
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.2 ha) h
    · rw [Finset.sum_eq_zero, ST.σ_vanish a (by omega)]
      intro b hb
      have hb' : b < 10 := Finset.mem_range.1 hb
      simp [show b ≠ a by omega]
  have hfσ_sum : ∀ (T : LaughlinGap.JetSystem) (ψ : T.F),
      ∑ a ∈ fσ.support, fσ a * T.r3 a ψ = ∑ a ∈ Finset.range 17, ST.σ a * T.r3 a ψ := fun T ψ => by
    have hsub : fσ.support ⊆ Finset.range 17 := fun a ha => by
      rw [Finsupp.mem_support_iff, hfσ_apply] at ha
      rw [Finset.mem_range]
      by_contra hlt
      exact ha (ST.σ_vanish a (by omega))
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun a _ => by rw [hfσ_apply]
    · intro a _ ha
      rw [Finsupp.notMem_support_iff.1 ha, zero_mul]
  -- 1. Two-body estimate
  have hq2 : ∀ᶠ q : ℕ in atTop, ∀ S : LaughlinSurface.SurfaceModel A,
      PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
      ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q), ∀ ψ : S.F,
        |(⟪ψ, S.E2 S.Gop ψ⟫_ℂ).re - (⟪ψ, S.H ψ⟫_ℂ).re| ≤ ε * (⟪ψ, S.H ψ⟫_ℂ).re := by
    filter_upwards [PF.eventually_of_asympt
        (Q := fun T => ∀ ψ : T.F, |T.T2 ψ - T.h ψ| ≤ ε * T.h ψ)
        (fun T hT => LaughlinGap.two_body hT ε hε)]
      with q hq S hL hS D ψ
    have h1 := hq S hL hS D ψ
    rwa [← system_E2G_eq_T2 D (PF.hR q) (PF.hδ q) ψ, D.system_h (PF.hR q) (PF.hδ q) ψ] at h1
  -- 2. Theorem 3 with u = 1, f = fσ, t = ST.t_w
  have hq3 := theorem_3_exchange_at_pf PF hswap ST.t_w ST.t_nonneg ST.t_summable 1 fσ
    (fun a ha0 ha1 ha3 => by
      rw [one_mul, hfσ_apply]
      exact ST.scalar_budget a ha0 ha1 ha3) hε
  -- 3. Surface averaging (4.5)
  have hqS := PF.eventually_of_asympt
    (Q := fun T => ∀ ψ : T.F,
      |ST.data.SX T ψ - ((ST.data.b false ^ 2 + ST.data.b true ^ 2) * T.h ψ +
        ∑ a ∈ range 17, ST.data.planarTrimer a * T.r3 a ψ + ST.data.RX T ψ)| ≤ ε * T.h ψ)
    (fun T hT => two_field_averaging_asympt hT ST.data ε hε)
  -- 4. Lemma 5 (c4 = 13 / 14)
  have hq4 := lemma_5_four_at_pf PF ST.data (by norm_num : (0 : ℝ) ≤ 13 / 14) ST.quartet_planar hε
  -- Pick ONE common q!
  obtain ⟨q, h2, h3, havg, h4⟩ := (hq2.and (hq3.and (hqS.and hq4))).exists
  refine ⟨PF.L₀ q, PF.δ₀ q, PF.hL₀ q, PF.hδ₀ q, fun S hL hS ψ => ?_⟩
  obtain ⟨D⟩ := PF.nonempty_jetData q S hL hS
  let T := D.system (PF.hR q) (PF.hδ q)
  have hh : T.h ψ = (⟪ψ, S.H ψ⟫_ℂ).re := D.system_h (PF.hR q) (PF.hδ q) ψ
  have hH_sq : ‖S.H ψ‖ ^ 2 = (⟪ψ, S.E2 S.Gop ψ⟫_ℂ).re + (⟪ψ, S.E3C ψ⟫_ℂ).re + (⟪ψ, S.D ψ⟫_ℂ).re := by
    have hno := congrArg (fun op : S.F →L[ℂ] S.F => (⟪ψ, op ψ⟫_ℂ).re) (surface_normal_ordering_proof S)
    simp only [add_apply, inner_add_right, Complex.add_re] at hno
    rwa [re_inner_H_sq S ψ] at hno
  have h2' := (abs_le.1 (h2 S hL hS D ψ)).1
  have h3' := h3 S hL hS D ψ
  let ψT : T.F := ψ
  rw [ST.B_eq, one_mul, hfσ_sum T ψT] at h3'
  have havg' := (abs_le.1 (havg S hL hS D ψ)).2
  rw [ST.h_eq, hh] at havg'
  have htrimer : ∑ a ∈ Finset.range 17, ST.data.planarTrimer a * T.r3 a ψ =
      -∑ a ∈ Finset.range 17, ST.σ a * T.r3 a ψ := by
    simp_rw [ST.trimer_planar, neg_mul, Finset.sum_neg_distrib]
  rw [htrimer] at havg'
  have hSX_nn : 0 ≤ ST.data.SX T ψ :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have h4' := h4 S hL hS D ψ
  have hcT : (1 : ℝ) - 3691 / 4096 - 16682 / 189189 = cT := by unfold cT; norm_num
  have hH_nn : 0 ≤ (⟪ψ, S.H ψ⟫_ℂ).re := hh ▸ T.h_nonneg ψ
  have hcoef : (1 - 3691 / 4096 - 16682 / 189189 - 4 * ε) = c := by rw [hcT, hε_def]; ring
  nlinarith only [hH_sq, h2', h3', havg', hSX_nn, h4', hcoef, hH_nn]

end SeidelTang
