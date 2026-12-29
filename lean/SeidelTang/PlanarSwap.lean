-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SeidelTangDefs
public import LaughlinGap.Planar
public import LaughlinGap.Asympt
public import SeidelTang.EllCauchy

@[expose] public section

/-!
# Planar Swap Identities for Lemma 4 (`lem:swap`)

Proves the two exact planar identities underlying the chart-swap construction:
* `planarG_eq_planarV`: the planar limit of `G_k = ∑_α P_α^* P_α` is the identity (`planarV 0`).
* `planarSwap_hasSum`: the planar limit of `M_k = ∑_α (P_α ⊗ I)^* S_{23} (P_α ⊗ I)` expands
  as `∑_{a ≥ 0} ell k a * planarR3 a x s y s'`.
-/

open scoped ComplexConjugate
open MeasureTheory Complex Finset

noncomputable section

namespace SeidelTang

/-- Planar kernel of the Gram operator `G_k = ∑_α P_α^* P_α`. -/
def planarG (k : ℕ) (x y : ℂ) : ℂ :=
  ∑ i ∈ range (k + 1), ∑ i' ∈ range (k + 1),
    ((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
      LaughlinGap.planarK i i' x y * LaughlinGap.planarK (k - i) (k - i') x y

/-- Planar kernel of the swap operator `M_k = ∑_α (P_α ⊗ I)^* S_{23} (P_α ⊗ I)`. -/
def planarSwap (k : ℕ) (x s y s' : ℂ) : ℂ :=
  ∑ i ∈ range (k + 1), ∑ i' ∈ range (k + 1),
    ((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
      LaughlinGap.planarK i i' x y *
      LaughlinGap.planarU (k - i') s y * conj (LaughlinGap.planarU (k - i) s' x)

/-- `swapCoeff k i = s2 k k i` for `i ≤ k`. -/
lemma swapCoeff_eq_s2 {k i : ℕ} (hi : i ≤ k) :
    swapCoeff k i = LaughlinGap.s2 k k i := by
  rw [swapCoeff, ite_eq_left hi, LaughlinGap.s2_top hi]
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hi_pos : (0 : ℝ) < (i.factorial : ℝ) := by positivity
  have hki_pos : (0 : ℝ) < ((k - i).factorial : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hch : (Nat.choose k i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hch_eq : (Nat.choose k i : ℝ) = (k.factorial : ℝ) / ((i.factorial : ℝ) * ((k - i).factorial : ℝ)) := by
    rw [eq_div_iff (mul_pos hi_pos hki_pos).ne']
    linarith
  have hsqrt_pow : (1 / √2) ^ k = 1 / √((2 : ℝ) ^ k) := by
    rw [div_pow, one_pow, LaughlinGap.sqrt_two_pow]
  rw [hch_eq, hsqrt_pow]
  have hs1 : √((i.factorial : ℝ) * ((k - i).factorial : ℝ) / (k.factorial : ℝ)) =
      √((i.factorial : ℝ) * ((k - i).factorial : ℝ)) / √(k.factorial : ℝ) :=
    Real.sqrt_div (by positivity) _
  have hs2 : √((k.factorial : ℝ) / ((2 : ℝ) ^ k * (i.factorial : ℝ) * ((k - i).factorial : ℝ))) =
      √(k.factorial : ℝ) / (√((2 : ℝ) ^ k) * √((i.factorial : ℝ) * ((k - i).factorial : ℝ))) := by
    rw [mul_assoc ((2 : ℝ) ^ k), Real.sqrt_div hk_pos.le, Real.sqrt_mul h2_pos.le]
  rw [hs1, hs2]
  have ha : √((i.factorial : ℝ) * ((k - i).factorial : ℝ)) ^ 2 =
      (i.factorial : ℝ) * ((k - i).factorial : ℝ) := Real.sq_sqrt (by positivity)
  have hb : √(k.factorial : ℝ) ^ 2 = (k.factorial : ℝ) := Real.sq_sqrt hk_pos.le
  have ha0 : √((i.factorial : ℝ) * ((k - i).factorial : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hb0 : √(k.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk_pos).ne'
  have hc0 : √((2 : ℝ) ^ k) ≠ 0 := (Real.sqrt_pos.2 h2_pos).ne'
  field_simp [ha0, hb0, hc0]
  rw [ha, hb]
  ring

/-- The paired sum of `swapCoeff k i * planarU i a x * planarU (k - i) b x` separates into
centre and relative coordinates via `Planar.s2_product`. -/
lemma sum_swapCoeff_planarU (k : ℕ) (a b x : ℂ) :
    ∑ i ∈ range (k + 1), (swapCoeff k i : ℂ) *
        (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) b x) =
      LaughlinGap.planarU 0 ((a + b) / (√2 : ℝ)) ((√2 : ℝ) * x) *
        LaughlinGap.planarU k ((a - b) / (√2 : ℝ)) 0 := by
  have h := LaughlinGap.Planar.s2_product (z := k) (T := k) le_rfl a b x
  rw [Nat.sub_self] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [swapCoeff_eq_s2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

private lemma integrable_conj_planarU_mul (i i' : ℕ) (x y : ℂ) :
    Integrable fun a : ℂ => conj (LaughlinGap.planarU i a x) * LaughlinGap.planarU i' a y :=
  (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (LaughlinGap.Planar.integrable_planarU_left i x)).mul_bdd
    (c := i'.factorial * Real.exp 1 / √(i'.factorial))
    (LaughlinGap.Planar.continuous_planarU_left i' y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => LaughlinGap.Planar.norm_planarU_le i' a y)

/-- Orthogonal change of variables `(a, b) ↦ ((a + b)/√2, (a - b)/√2)` for `planeMeasure`
via `LaughlinGap.integral_rel_centre`. -/
private lemma integral_ortho_plane {f g : ℂ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f LaughlinGap.planeMeasure) (hgi : Integrable g LaughlinGap.planeMeasure) :
    ∫ a, ∫ b, f ((a + b) / (√2 : ℝ)) * g ((a - b) / (√2 : ℝ))
        ∂LaughlinGap.planeMeasure ∂LaughlinGap.planeMeasure =
      (∫ u, f u ∂LaughlinGap.planeMeasure) * (∫ v, g v ∂LaughlinGap.planeMeasure) := by
  have hr2 : (√2 : ℝ) ≠ 0 := by positivity
  have hscale : ∀ {h : ℂ → ℂ},
      ∫ z, h (z / (√2 : ℝ)) ∂LaughlinGap.planeMeasure =
        (2 : ℂ) * ∫ u, h u ∂LaughlinGap.planeMeasure := by
    intro h
    rw [LaughlinGap.integral_plane_smul, LaughlinGap.integral_plane_smul]
    have hsm := Measure.integral_comp_smul (volume : Measure ℂ) h (√2 : ℝ)⁻¹
    simp only [Complex.finrank_real_complex, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_inv] at hsm
    have heq : (fun z : ℂ => h ((√2 : ℝ)⁻¹ • z)) = fun z : ℂ => h (z / (√2 : ℝ)) := by
      funext z
      congr 1
      rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    rw [heq] at hsm
    rw [hsm, smul_comm, ← Complex.coe_smul, smul_eq_mul]
    simp [abs_of_pos (two_pos (α := ℝ))]
  have hf_sc_m : Measurable fun z : ℂ => f (z / (√2 : ℝ)) := hf.comp (measurable_id.div_const _)
  have hg_sc_m : Measurable fun z : ℂ => g (z / (√2 : ℝ)) := hg.comp (measurable_id.div_const _)
  have hf_sc_i : Integrable (fun z : ℂ => f (z / (√2 : ℝ))) LaughlinGap.planeMeasure := by
    rw [LaughlinGap.integrable_plane_iff] at hfi ⊢
    have := hfi.comp_smul (inv_ne_zero hr2)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    congr 1
    rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  have hg_sc_i : Integrable (fun z : ℂ => g (z / (√2 : ℝ))) LaughlinGap.planeMeasure := by
    rw [LaughlinGap.integrable_plane_iff] at hgi ⊢
    have := hgi.comp_smul (inv_ne_zero hr2)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    congr 1
    rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  have hrc := LaughlinGap.integral_rel_centre hg_sc_m hf_sc_m hg_sc_i hf_sc_i
  simp_rw [mul_comm (g ((_ - _) / (√2 : ℝ))) (f ((_ + _) / (√2 : ℝ)))] at hrc
  rw [hrc, hscale, hscale]
  ring

/-- **Planar Gram identity:** `planarG k x y = planarV 0 x y` for every `k : ℕ`. -/
theorem planarG_eq_planarV (k : ℕ) (x y : ℂ) :
    planarG k x y = LaughlinGap.planarV 0 x y := by
  have hint_pl : ∀ i i' : ℕ, ∀ a b : ℂ,
      Integrable (fun s : ℂ => conj (LaughlinGap.planarU i s a) * LaughlinGap.planarU i' s b)
        LaughlinGap.planeMeasure := fun i i' a b =>
    (LaughlinGap.integrable_plane_iff _).2 (integrable_conj_planarU_mul i i' a b)
  have hK_pl : ∀ i i' a b, LaughlinGap.planarK i i' a b =
      ∫ s, conj (LaughlinGap.planarU i s a) * LaughlinGap.planarU i' s b ∂LaughlinGap.planeMeasure :=
    fun i i' a b => (LaughlinGap.integral_planeMeasure _).symm
  have hG_int : planarG k x y =
      ∫ a, ∫ b,
        conj (∑ i ∈ range (k + 1), (swapCoeff k i : ℂ) *
          (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) b x)) *
        (∑ i' ∈ range (k + 1), (swapCoeff k i' : ℂ) *
          (LaughlinGap.planarU i' a y * LaughlinGap.planarU (k - i') b y))
        ∂LaughlinGap.planeMeasure ∂LaughlinGap.planeMeasure := by
    unfold planarG
    simp_rw [hK_pl]
    have hterm : ∀ i i',
        ((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
          (∫ a, conj (LaughlinGap.planarU i a x) * LaughlinGap.planarU i' a y ∂LaughlinGap.planeMeasure) *
          (∫ b, conj (LaughlinGap.planarU (k - i) b x) * LaughlinGap.planarU (k - i') b y ∂LaughlinGap.planeMeasure) =
        ∫ a, ∫ b,
          conj ((swapCoeff k i : ℂ) * (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) b x)) *
          ((swapCoeff k i' : ℂ) * (LaughlinGap.planarU i' a y * LaughlinGap.planarU (k - i') b y))
          ∂LaughlinGap.planeMeasure ∂LaughlinGap.planeMeasure := fun i i' => by
      have h1 : ∀ a, ∫ b,
          conj ((swapCoeff k i : ℂ) * (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) b x)) *
          ((swapCoeff k i' : ℂ) * (LaughlinGap.planarU i' a y * LaughlinGap.planarU (k - i') b y))
          ∂LaughlinGap.planeMeasure =
          (((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
            (conj (LaughlinGap.planarU i a x) * LaughlinGap.planarU i' a y)) *
          ∫ b, conj (LaughlinGap.planarU (k - i) b x) * LaughlinGap.planarU (k - i') b y
            ∂LaughlinGap.planeMeasure := fun a => by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
        simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
      simp_rw [h1, integral_mul_const, integral_const_mul]
    simp_rw [hterm]
    have hint_b : ∀ i i' a, Integrable (fun b =>
        conj ((swapCoeff k i : ℂ) * (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) b x)) *
        ((swapCoeff k i' : ℂ) * (LaughlinGap.planarU i' a y * LaughlinGap.planarU (k - i') b y)))
        LaughlinGap.planeMeasure := fun i i' a =>
      ((hint_pl (k - i) (k - i') x y).const_mul (((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
        (conj (LaughlinGap.planarU i a x) * LaughlinGap.planarU i' a y))).congr
        (Filter.Eventually.of_forall fun b => by simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring)
    have hint_a : ∀ i i', Integrable (fun a => ∫ b,
        conj ((swapCoeff k i : ℂ) * (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) b x)) *
        ((swapCoeff k i' : ℂ) * (LaughlinGap.planarU i' a y * LaughlinGap.planarU (k - i') b y))
        ∂LaughlinGap.planeMeasure) LaughlinGap.planeMeasure := fun i i' => by
      have h1 : (fun a => ∫ b,
          conj ((swapCoeff k i : ℂ) * (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) b x)) *
          ((swapCoeff k i' : ℂ) * (LaughlinGap.planarU i' a y * LaughlinGap.planarU (k - i') b y))
          ∂LaughlinGap.planeMeasure) =
        fun a => (((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
          (∫ b, conj (LaughlinGap.planarU (k - i) b x) * LaughlinGap.planarU (k - i') b y
            ∂LaughlinGap.planeMeasure)) *
          (conj (LaughlinGap.planarU i a x) * LaughlinGap.planarU i' a y) := funext fun a => by
        rw [← integral_const_mul, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
        simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
      rw [h1]
      exact (hint_pl i i' x y).const_mul _
    rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun i' _ => hint_a i i').symm,
      ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hint_a i i']
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    have hinner_a : ∑ i ∈ range (k + 1), ∑ i' ∈ range (k + 1), ∫ b,
        conj ((swapCoeff k i : ℂ) * (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) b x)) *
        ((swapCoeff k i' : ℂ) * (LaughlinGap.planarU i' a y * LaughlinGap.planarU (k - i') b y))
        ∂LaughlinGap.planeMeasure =
      ∫ b, ∑ i ∈ range (k + 1), ∑ i' ∈ range (k + 1),
        conj ((swapCoeff k i : ℂ) * (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) b x)) *
        ((swapCoeff k i' : ℂ) * (LaughlinGap.planarU i' a y * LaughlinGap.planarU (k - i') b y))
        ∂LaughlinGap.planeMeasure := by
      rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun i' _ => hint_b i i' a).symm,
        ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hint_b i i' a]
    dsimp only
    rw [hinner_a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hG_int]
  simp_rw [sum_swapCoeff_planarU]
  have hsplit : ∀ a b : ℂ,
      conj (LaughlinGap.planarU 0 ((a + b) / (√2 : ℝ)) ((√2 : ℝ) * x) *
          LaughlinGap.planarU k ((a - b) / (√2 : ℝ)) 0) *
        (LaughlinGap.planarU 0 ((a + b) / (√2 : ℝ)) ((√2 : ℝ) * y) *
          LaughlinGap.planarU k ((a - b) / (√2 : ℝ)) 0) =
      (conj (LaughlinGap.planarU 0 ((a + b) / (√2 : ℝ)) ((√2 : ℝ) * x)) *
        LaughlinGap.planarU 0 ((a + b) / (√2 : ℝ)) ((√2 : ℝ) * y)) *
      (conj (LaughlinGap.planarU k ((a - b) / (√2 : ℝ)) 0) *
        LaughlinGap.planarU k ((a - b) / (√2 : ℝ)) 0) := fun a b => by
    simp only [map_mul]; ring
  simp_rw [hsplit]
  have hfm : Measurable fun u : ℂ =>
      conj (LaughlinGap.planarU 0 u ((√2 : ℝ) * x)) * LaughlinGap.planarU 0 u ((√2 : ℝ) * y) :=
    (Complex.continuous_conj.comp (LaughlinGap.Planar.continuous_planarU_left 0 _)).measurable.mul
      (LaughlinGap.Planar.continuous_planarU_left 0 _).measurable
  have hgm : Measurable fun v : ℂ =>
      conj (LaughlinGap.planarU k v 0) * LaughlinGap.planarU k v 0 :=
    (Complex.continuous_conj.comp (LaughlinGap.Planar.continuous_planarU_left k 0)).measurable.mul
      (LaughlinGap.Planar.continuous_planarU_left k 0).measurable
  rw [integral_ortho_plane hfm hgm (hint_pl 0 0 _ _) (hint_pl k k 0 0), ← hK_pl, ← hK_pl,
    LaughlinGap.Planar.K00, LaughlinGap.planarK_diag, ite_eq_left rfl, mul_one,
    LaughlinGap.Planar.planarV_eq]

/-- Closed form for `planarSwap k x s y s'`, matching the exponential generating function of `ell k a`. -/
lemma planarSwap_closed (k : ℕ) (x s y s' : ℂ) :
    planarSwap k x s y s' =
      (LaughlinGap.planarU 0 x y * LaughlinGap.planarU 0 s y * conj (LaughlinGap.planarU 0 s' x)) *
        ∑ r ∈ range (k + 1),
          ((Nat.choose k r : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (k - r) *
            (((1 / 2 : ℂ) * ((x - s) * conj (y - s'))) ^ r / (r.factorial : ℂ)) := by
  have hint_a : ∀ i i', Integrable fun a : ℂ =>
      conj ((swapCoeff k i : ℂ) * (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) s' x)) *
      ((swapCoeff k i' : ℂ) * (LaughlinGap.planarU i' a y * LaughlinGap.planarU (k - i') s y)) *
      (1 / Real.pi : ℝ) := fun i i' =>
    ((integrable_conj_planarU_mul i i' x y).const_mul (((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
      LaughlinGap.planarU (k - i') s y * conj (LaughlinGap.planarU (k - i) s' x) *
      (1 / Real.pi : ℝ))).congr (Filter.Eventually.of_forall fun a => by
        simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring)
  have hS_int : planarSwap k x s y s' =
      ∫ a : ℂ,
        conj (∑ i ∈ range (k + 1), (swapCoeff k i : ℂ) *
          (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) s' x)) *
        (∑ i' ∈ range (k + 1), (swapCoeff k i' : ℂ) *
          (LaughlinGap.planarU i' a y * LaughlinGap.planarU (k - i') s y)) *
        (1 / Real.pi : ℝ) := by
    unfold planarSwap LaughlinGap.planarK
    have hterm : ∀ i i',
        ((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
          (∫ a : ℂ, conj (LaughlinGap.planarU i a x) * LaughlinGap.planarU i' a y * (1 / Real.pi : ℝ)) *
          LaughlinGap.planarU (k - i') s y * conj (LaughlinGap.planarU (k - i) s' x) =
        ∫ a : ℂ,
          conj ((swapCoeff k i : ℂ) * (LaughlinGap.planarU i a x * LaughlinGap.planarU (k - i) s' x)) *
          ((swapCoeff k i' : ℂ) * (LaughlinGap.planarU i' a y * LaughlinGap.planarU (k - i') s y)) *
          (1 / Real.pi : ℝ) := fun i i' => by
      have hconst : ((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
          (∫ a : ℂ, conj (LaughlinGap.planarU i a x) * LaughlinGap.planarU i' a y * (1 / Real.pi : ℝ)) *
          LaughlinGap.planarU (k - i') s y * conj (LaughlinGap.planarU (k - i) s' x) =
          (((swapCoeff k i * swapCoeff k i' : ℝ) : ℂ) *
            LaughlinGap.planarU (k - i') s y * conj (LaughlinGap.planarU (k - i) s' x)) *
          (∫ a : ℂ, conj (LaughlinGap.planarU i a x) * LaughlinGap.planarU i' a y * (1 / Real.pi : ℝ)) := by ring
      rw [hconst, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    simp_rw [hterm]
    rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun i' _ => hint_a i i').symm,
      ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hint_a i i']
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hS_int]
  simp_rw [sum_swapCoeff_planarU]
  have hpref : ∀ a : ℂ,
      conj (LaughlinGap.planarU 0 ((a + s') / (√2 : ℝ)) ((√2 : ℝ) * x) *
          LaughlinGap.planarU k ((a - s') / (√2 : ℝ)) 0) *
        (LaughlinGap.planarU 0 ((a + s) / (√2 : ℝ)) ((√2 : ℝ) * y) *
          LaughlinGap.planarU k ((a - s) / (√2 : ℝ)) 0) =
      (exp (x * conj s' + s * conj y -
          (x * conj x + y * conj y + (s * conj s + s' * conj s') / 2)) /
        ((2 : ℂ) ^ k * (k.factorial : ℂ))) *
      (conj (a - s') ^ k * (a - s) ^ k * exp (x * conj a + conj y * a - (‖a‖ : ℂ) ^ 2)) := by
    intro a
    have hr2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := LaughlinGap.Planar.sqrt_two_sq
    have h2sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, h2]
    have h2k : ((√2 : ℝ) : ℂ) ^ k * ((√2 : ℝ) : ℂ) ^ k = (2 : ℂ) ^ k := by rw [← mul_pow, h2]
    have hfk : ((√(k.factorial) : ℝ) : ℂ) * (√(k.factorial) : ℝ) = (k.factorial : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
    rw [LaughlinGap.Planar.planarU_eq k _ 0, LaughlinGap.Planar.planarU_eq k _ 0]
    simp only [sub_zero, map_mul, map_div₀, map_pow, Complex.conj_ofReal]
    have hexp :
        conj (LaughlinGap.planarU 0 ((a + s') / (√2 : ℝ)) ((√2 : ℝ) * x)) *
        conj (LaughlinGap.planarU 0 ((a - s') / (√2 : ℝ)) 0) *
        LaughlinGap.planarU 0 ((a + s) / (√2 : ℝ)) ((√2 : ℝ) * y) *
        LaughlinGap.planarU 0 ((a - s) / (√2 : ℝ)) 0 =
        exp (x * conj s' + s * conj y -
          (x * conj x + y * conj y + (s * conj s + s' * conj s') / 2)) *
        exp (x * conj a + conj y * a - (‖a‖ : ℂ) ^ 2) := by
      simp only [LaughlinGap.Planar.planarU_zero, ← Complex.exp_conj, ← Complex.exp_add,
        LaughlinGap.Planar.ofReal_norm_sq]
      congr 1
      simp only [map_sub, map_add, map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal,
        map_zero, map_ofNat]
      field_simp [hr2]
      have h2' : ((√2 : ℝ) : ℂ) ^ 2 = 2 := h2sq
      generalize ((√2 : ℝ) : ℂ) = r2 at h2'
      have h4' : r2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2']; norm_num
      ring_nf
      simp only [h2', h4']
      ring
    have hpoly : conj ((a - s') / (√2 : ℝ)) ^ k / (√(k.factorial) : ℝ) *
        (((a - s) / (√2 : ℝ)) ^ k / (√(k.factorial) : ℝ)) =
        conj (a - s') ^ k * (a - s) ^ k / ((2 : ℂ) ^ k * (k.factorial : ℂ)) := by
      rw [map_div₀, Complex.conj_ofReal, div_pow, div_pow, div_div, div_div, div_mul_div_comm]
      congr 1
      calc ((√2 : ℝ) : ℂ) ^ k * (√(k.factorial) : ℝ) * (((√2 : ℝ) : ℂ) ^ k * (√(k.factorial) : ℝ))
          = (((√2 : ℝ) : ℂ) ^ k * ((√2 : ℝ) : ℂ) ^ k) *
            ((√(k.factorial) : ℝ) * (√(k.factorial) : ℝ)) := by ring
        _ = (2 : ℂ) ^ k * (k.factorial : ℂ) := by rw [h2k, hfk]
    calc conj (LaughlinGap.planarU 0 ((a + s') / (√2 : ℝ)) ((√2 : ℝ) * x)) *
          (conj (LaughlinGap.planarU 0 ((a - s') / (√2 : ℝ)) 0) *
            (conj (a - s') / (√2 : ℝ)) ^ k / (√(k.factorial) : ℝ)) *
        (LaughlinGap.planarU 0 ((a + s) / (√2 : ℝ)) ((√2 : ℝ) * y) *
          (LaughlinGap.planarU 0 ((a - s) / (√2 : ℝ)) 0 *
            ((a - s) / (√2 : ℝ)) ^ k / (√(k.factorial) : ℝ)))
        = (conj (LaughlinGap.planarU 0 ((a + s') / (√2 : ℝ)) ((√2 : ℝ) * x)) *
            conj (LaughlinGap.planarU 0 ((a - s') / (√2 : ℝ)) 0) *
            LaughlinGap.planarU 0 ((a + s) / (√2 : ℝ)) ((√2 : ℝ) * y) *
            LaughlinGap.planarU 0 ((a - s) / (√2 : ℝ)) 0) *
          (conj ((a - s') / (√2 : ℝ)) ^ k / (√(k.factorial) : ℝ) *
            (((a - s) / (√2 : ℝ)) ^ k / (√(k.factorial) : ℝ))) := by
            rw [map_div₀, Complex.conj_ofReal]; ring
      _ = _ := by rw [hexp, hpoly]; ring
  simp_rw [hpref]
  have hexpand : ∀ a : ℂ,
      conj (a - s') ^ k * (a - s) ^ k * exp (x * conj a + conj y * a - (‖a‖ : ℂ) ^ 2) =
      ∑ p ∈ range (k + 1), ∑ q ∈ range (k + 1),
        ((Nat.choose k p : ℝ) : ℂ) * ((Nat.choose k q : ℝ) : ℂ) *
          (-1 : ℂ) ^ (p + q) * conj (y - s') ^ (k - p) * (x - s) ^ (k - q) *
          LaughlinGap.Planar.G q p x y a := by
    intro a
    have h1 : conj (a - s') ^ k = ∑ p ∈ range (k + 1),
        ((Nat.choose k p : ℝ) : ℂ) * (-1 : ℂ) ^ p * conj (y - s') ^ (k - p) * conj (y - a) ^ p := by
      have ha1 : conj (a - s') = -conj (y - a) + conj (y - s') := by simp only [map_sub]; ring
      rw [ha1, add_pow]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [neg_pow]
      push_cast; ring
    have h2 : (a - s) ^ k = ∑ q ∈ range (k + 1),
        ((Nat.choose k q : ℝ) : ℂ) * (-1 : ℂ) ^ q * (x - s) ^ (k - q) * (x - a) ^ q := by
      have ha2 : a - s = -(x - a) + (x - s) := by ring
      rw [ha2, add_pow]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [neg_pow]
      push_cast; ring
    rw [h1, h2, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    unfold LaughlinGap.Planar.G
    rw [pow_add]
    ring
  simp_rw [hexpand]
  rw [integral_mul_const, integral_const_mul,
    integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      (LaughlinGap.Planar.integrable_G q p x y).const_mul _]
  have hinner : ∀ p ∈ range (k + 1),
      ∫ a : ℂ, ∑ q ∈ range (k + 1),
        ((Nat.choose k p : ℝ) : ℂ) * ((Nat.choose k q : ℝ) : ℂ) *
          (-1 : ℂ) ^ (p + q) * conj (y - s') ^ (k - p) * (x - s) ^ (k - q) *
          LaughlinGap.Planar.G q p x y a =
      ((Nat.choose k p : ℝ) : ℂ) ^ 2 * (p.factorial : ℂ) *
        ((x - s) * conj (y - s')) ^ (k - p) * (Real.pi * exp (x * conj y)) := by
    intro p hp
    rw [integral_finsetSum _ fun q _ => (LaughlinGap.Planar.integrable_G q p x y).const_mul _]
    simp_rw [integral_const_mul, LaughlinGap.Planar.integral_G]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one, mul_pow]
      ring
    · intro q _ hqp
      simp [hqp]
    · intro hp'; exact absurd hp hp'
  rw [Finset.sum_congr rfl hinner]
  have hU_pref : LaughlinGap.planarU 0 x y * LaughlinGap.planarU 0 s y * conj (LaughlinGap.planarU 0 s' x) =
      exp (x * conj s' + s * conj y -
        (x * conj x + y * conj y + (s * conj s + s' * conj s') / 2)) * exp (x * conj y) := by
    simp only [LaughlinGap.Planar.planarU_zero, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_sub, map_add, map_mul, map_div₀, Complex.conj_conj, map_ofNat]
    ring
  rw [hU_pref]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← Finset.sum_mul, ← Finset.sum_range_reflect (fun p =>
    ((Nat.choose k p : ℝ) : ℂ) ^ 2 * (p.factorial : ℂ) * ((x - s) * conj (y - s')) ^ (k - p))]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  have hsub1 : k + 1 - 1 - r = k - r := by omega
  have hsub2 : k - (k - r) = r := Nat.sub_sub_self hrk
  rw [hsub1, hsub2, Nat.choose_symm hrk]
  have hch : (Nat.choose k r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
  have hfac_k : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hfac_r : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have hpow2 : (2 : ℂ) ^ k = (2 : ℂ) ^ (k - r) * (2 : ℂ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hrk]
  rw [hpow2]
  push_cast
  simp only [mul_pow, div_pow, one_pow]
  field_simp [hpi, hfac_k, hfac_r]
  rw [← hch]
  ring

/-- **Planar swap expansion:** `∑_{a ≥ 0} ell k a * planarR3 a x s y s' = planarSwap k x s y s'`. -/
theorem planarSwap_hasSum (k : ℕ) (x s y s' : ℂ) :
    HasSum (fun a : ℕ => (ell k a : ℂ) * LaughlinGap.planarR3 a x s y s')
      (planarSwap k x s y s') := by
  have h33 := LaughlinGap.Planar.sqrt_three_sq
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  set t : ℂ := LaughlinGap.Planar.rel x s * conj (LaughlinGap.Planar.rel y s') with ht
  set P : ℂ := LaughlinGap.planarU 0 (LaughlinGap.Planar.rel x s) 0 *
    LaughlinGap.planarU 0 0 (LaughlinGap.Planar.rel y s') *
    LaughlinGap.planarU 0 (LaughlinGap.Planar.cen x s) (LaughlinGap.Planar.cen y s') with hP
  have ht' : t = 2 / 3 * ((x - s) * conj (y - s')) := by
    rw [ht, LaughlinGap.Planar.rel_eq, LaughlinGap.Planar.rel_eq]
    simp only [map_mul, map_div₀, Complex.conj_ofReal]
    rw [← h33, ← LaughlinGap.Planar.sqrt_two_sq]
    field_simp
  have key : P * exp (-t / 2) =
      LaughlinGap.planarU 0 x y * LaughlinGap.planarU 0 s y * conj (LaughlinGap.planarU 0 s' x) := by
    rw [hP, ht', LaughlinGap.Planar.conj_planarU_zero, LaughlinGap.Planar.rel_eq,
      LaughlinGap.Planar.rel_eq, LaughlinGap.Planar.cen_eq, LaughlinGap.Planar.cen_eq]
    simp only [LaughlinGap.Planar.planarU_zero, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_div₀, map_sub, map_add, Complex.conj_ofReal, map_zero, map_ofNat]
    have e2 := LaughlinGap.Planar.sqrt_two_sq
    generalize ((√2 : ℝ) : ℂ) = r2 at e2
    generalize ((√3 : ℝ) : ℂ) = r3 at h33 h3
    have e2' : r2 ^ 2 = 2 := by rw [sq, e2]
    have e3' : r3 ^ 2 = 3 := by rw [sq, h33]
    field_simp
    rw [e2', e3']
    ring
  have hsum := (ell_exp_generating k t).mul_left P
  convert hsum using 1
  · funext a
    rw [LaughlinGap.Planar.planarR3_eq, LaughlinGap.Planar.mul_rel]
    ring
  · rw [planarSwap_closed, ← key, mul_assoc, ht']
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    ring

end SeidelTang
