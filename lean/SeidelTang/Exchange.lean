-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SeidelTangDefs
public import SeidelTang.EllCauchy
public import SeidelTang.Algebra
public import SeidelTang.SurfaceBridge

@[expose] public section

/-!
# Theorem 3 (`thm:exchange`) — Exchange-Inequality Surface Transfer

Proves:
* `norm_inner_E2_le`: `‖⟪ψ, S.E2 A ψ⟫_ℂ‖ ≤ ‖A‖ * (⟪ψ, S.H ψ⟫_ℂ).re` for every `A : S.V →L[ℂ] S.V`.
* `r3_le_upper`: the upper bound `(2.5)` `0 ≤ r3 a ψ ≤ (3/2 * (a + 1) + ε) * h ψ` on any
  `AsymptoticallyPlanar` sequence.
* `theorem_3_exchange_at_pf`: given the `PlanarFamily` form of Lemma 4, proves the
  `PlanarFamily` form of Theorem 3 (`thm:exchange`).
-/

open scoped ComplexConjugate InnerProductSpace Topology
open MeasureTheory Complex Finset Filter

noncomputable section

namespace SeidelTang

/-! ## Two-body lift operator norm bound -/

section LiftBound

variable {A : ℝ}

/-- `S.E2 1 = S.H`. -/
lemma surface_E2_one (S : LaughlinSurface.SurfaceModel A) : S.E2 1 = S.H := by
  unfold LaughlinSurface.SurfaceModel.E2 liftE2 LaughlinSurface.SurfaceModel.H LaughlinGap.hamiltonian
  set e := stdOrthonormalBasis ℂ S.V
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : ∀ q, ⟪e p, (1 : S.V →L[ℂ] S.V) (e q)⟫_ℂ = if p = q then 1 else 0 := fun q =>
    orthonormal_iff_ite.mp e.orthonormal p q
  simp only [h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `S.E2` is additive in the operator `G`. -/
lemma surface_E2_sub (S : LaughlinSurface.SurfaceModel A) (G₁ G₂ : S.V →L[ℂ] S.V) :
    S.E2 (G₁ - G₂) = S.E2 G₁ - S.E2 G₂ := by
  unfold LaughlinSurface.SurfaceModel.E2 liftE2
  simp only [ContinuousLinearMap.sub_apply, inner_sub_right, sub_smul, Finset.sum_sub_distrib]

/-- **Two-body lift norm bound:** `‖⟪ψ, S.E2 T ψ⟫_ℂ‖ ≤ ‖T‖ * (⟪ψ, S.H ψ⟫_ℂ).re`. -/
theorem norm_inner_E2_le (S : LaughlinSurface.SurfaceModel A) (T : S.V →L[ℂ] S.V) (ψ : S.F) :
    ‖⟪ψ, S.E2 T ψ⟫_ℂ‖ ≤ ‖T‖ * (⟪ψ, S.H ψ⟫_ℂ).re := by
  classical
  set e := stdOrthonormalBasis ℂ S.V
  set B := fun p => LaughlinGap.pairAnn S.car S.T (e p) ψ
  let W : Submodule ℂ S.F := Submodule.span ℂ (Set.range B)
  have hW_fin : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range B)
  let f := stdOrthonormalBasis ℂ W
  have hBmem : ∀ p, B p ∈ W := fun p => Submodule.subset_span (Set.mem_range_self p)
  have hinner_B : ∀ p q, ⟪B p, B q⟫_ℂ =
      ∑ i, conj ⟪(f i : S.F), B p⟫_ℂ * ⟪(f i : S.F), B q⟫_ℂ := fun p q => by
    have h := f.sum_inner_mul_inner ⟨B p, hBmem p⟩ ⟨B q, hBmem q⟩
    simp only [Submodule.coe_inner] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_conj_symm]
  have hE2 : ⟪ψ, S.E2 T ψ⟫_ℂ =
      ∑ i, ⟪∑ p, ⟪(f i : S.F), B p⟫_ℂ • e p, T (∑ q, ⟪(f i : S.F), B q⟫_ℂ • e q)⟫_ℂ := by
    have h1 : ⟪ψ, S.E2 T ψ⟫_ℂ = ∑ p, ∑ q, ⟪e p, T (e q)⟫_ℂ * ⟪B p, B q⟫_ℂ := by
      unfold LaughlinSurface.SurfaceModel.E2 liftE2
      simp only [FunLike.coe_sum, ContinuousLinearMap.coe_smul', Finset.sum_apply,
        Pi.smul_apply, inner_sum, inner_smul_right, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [h1]
    simp_rw [hinner_B, Finset.mul_sum]
    trans ∑ i, ∑ p, ∑ q, ⟪e p, T (e q)⟫_ℂ * (conj ⟪(f i : S.F), B p⟫_ℂ * ⟪(f i : S.F), B q⟫_ℂ)
    · trans ∑ p, ∑ i, ∑ q, ⟪e p, T (e q)⟫_ℂ * (conj ⟪(f i : S.F), B p⟫_ℂ * ⟪(f i : S.F), B q⟫_ℂ)
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, inner_smul_left, inner_smul_right]
      ring
  have hnorm_sum : ∑ i, ‖∑ p, ⟪(f i : S.F), B p⟫_ℂ • e p‖ ^ 2 = (⟪ψ, S.H ψ⟫_ℂ).re := by
    have h1 : ∀ i, ‖∑ p, ⟪(f i : S.F), B p⟫_ℂ • e p‖ ^ 2 = ∑ p, ‖⟪(f i : S.F), B p⟫_ℂ‖ ^ 2 := fun i => by
      have h2 : ⟪∑ p, ⟪(f i : S.F), B p⟫_ℂ • e p, ∑ q, ⟪(f i : S.F), B q⟫_ℂ • e q⟫_ℂ =
          ∑ p, ((‖⟪(f i : S.F), B p⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [inner_sum]
        have hq : ∀ q, ⟪⟪(f i : S.F), B p⟫_ℂ • e p, ⟪(f i : S.F), B q⟫_ℂ • e q⟫_ℂ =
            if p = q then ((‖⟪(f i : S.F), B p⟫_ℂ‖ ^ 2 : ℝ) : ℂ) else 0 := fun q => by
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal p q]
          split_ifs with hpq
          · subst hpq
            rw [mul_one, Complex.conj_mul', ← Complex.ofReal_pow]
          · simp
        simp_rw [hq]
        simp [Finset.sum_ite_eq]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h2, ← Complex.ofReal_sum]
      exact Complex.ofReal_re _
    have h2 : (⟪ψ, S.H ψ⟫_ℂ).re = ∑ p, ‖B p‖ ^ 2 := by
      unfold LaughlinSurface.SurfaceModel.H LaughlinGap.hamiltonian
      simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum,
        mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
      exact Finset.sum_congr rfl fun p _ => inner_self_eq_norm_sq (𝕜 := ℂ) (B p)
    have h3 : ∀ p, ∑ i, ‖⟪(f i : S.F), B p⟫_ℂ‖ ^ 2 = ‖B p‖ ^ 2 := fun p => by
      have hp := f.sum_sq_norm_inner_right ⟨B p, hBmem p⟩
      simpa [Submodule.coe_inner] using hp
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [h3]
    exact h2.symm
  rw [hE2, ← hnorm_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  set w := ∑ p, ⟪(f i : S.F), B p⟫_ℂ • e p
  calc ‖⟪w, T w⟫_ℂ‖ ≤ ‖w‖ * ‖T w‖ := norm_inner_le_norm w (T w)
    _ ≤ ‖w‖ * (‖T‖ * ‖w‖) := mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg w)
    _ = ‖T‖ * ‖w‖ ^ 2 := by ring

/-- Corollary: `‖Gk - 1‖ ≤ η` implies `(⟪ψ, S.E2 Gk ψ⟫_ℂ).re ≤ (1 + η) * (⟪ψ, S.H ψ⟫_ℂ).re`. -/
theorem re_inner_E2_le_of_norm_sub_one (S : LaughlinSurface.SurfaceModel A)
    {Gk : S.V →L[ℂ] S.V} {η : ℝ} (hG : ‖Gk - 1‖ ≤ η) (ψ : S.F) :
    (⟪ψ, S.E2 Gk ψ⟫_ℂ).re ≤ (1 + η) * (⟪ψ, S.H ψ⟫_ℂ).re := by
  have hH_nn : 0 ≤ (⟪ψ, S.H ψ⟫_ℂ).re := by
    unfold LaughlinSurface.SurfaceModel.H LaughlinGap.hamiltonian
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum,
      mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
    refine Finset.sum_nonneg fun m _ => ?_
    have hnn := inner_self_eq_norm_sq (𝕜 := ℂ) (LaughlinGap.pairAnn S.car S.T (stdOrthonormalBasis ℂ S.V m) ψ)
    change 0 ≤ RCLike.re (⟪_, _⟫_ℂ)
    rw [hnn]
    exact sq_nonneg _
  have hsub : (⟪ψ, S.E2 Gk ψ⟫_ℂ).re - (⟪ψ, S.H ψ⟫_ℂ).re = (⟪ψ, S.E2 (Gk - 1) ψ⟫_ℂ).re := by
    rw [surface_E2_sub, surface_E2_one, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
  have hle : (⟪ψ, S.E2 (Gk - 1) ψ⟫_ℂ).re ≤ η * (⟪ψ, S.H ψ⟫_ℂ).re := by
    calc (⟪ψ, S.E2 (Gk - 1) ψ⟫_ℂ).re
        ≤ ‖⟪ψ, S.E2 (Gk - 1) ψ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖Gk - 1‖ * (⟪ψ, S.H ψ⟫_ℂ).re := norm_inner_E2_le S (Gk - 1) ψ
      _ ≤ η * (⟪ψ, S.H ψ⟫_ℂ).re := mul_le_mul_of_nonneg_right hG hH_nn
  linarith

end LiftBound

/-! ## Upper bound `(2.5)` for `r3 a ψ` -/

/-- Sum of squares of the top-level three-body coefficients is `1`: `∑_{p ≤ a} (s3 a a p)^2 = 1`. -/
lemma sum_sq_s3_top (a : ℕ) :
    ∑ p ∈ Finset.range (a + 1), LaughlinGap.s3 a a p ^ 2 = 1 := by
  have hterm : ∀ p ∈ Finset.range (a + 1),
      LaughlinGap.s3 a a p ^ 2 =
        (Nat.choose a p : ℝ) * (1 / 3 : ℝ) ^ p * (2 / 3 : ℝ) ^ (a - p) := by
    intro p hp
    have hpa : p ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    have h13 : ((1 / √3 : ℝ) ^ p) ^ 2 = (1 / 3 : ℝ) ^ p := by
      rw [← pow_mul, mul_comm p 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h23 : ((-√(2 / 3) : ℝ) ^ (a - p)) ^ 2 = (2 / 3 : ℝ) ^ (a - p) := by
      rw [neg_pow, mul_pow, show ((-1 : ℝ) ^ (a - p)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        one_mul, ← pow_mul, mul_comm (a - p) 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    rw [LaughlinGap.s3, LaughlinGap.JetSystem.coup_top _ _ hpa, mul_pow,
      Real.sq_sqrt (by positivity), mul_pow, mul_pow, h13, h23]
    have hch : (Nat.choose a p : ℝ) * (p.factorial : ℝ) * ((a - p).factorial : ℝ) = (a.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hpa
    have hfa : (a.factorial : ℝ) ≠ 0 := by positivity
    rw [div_eq_mul_inv]
    calc (p.factorial : ℝ) * ((a - p).factorial : ℝ) * (a.factorial : ℝ)⁻¹ *
          ((1 / 3 : ℝ) ^ p * (2 / 3 : ℝ) ^ (a - p) * (Nat.choose a p : ℝ) ^ 2)
        = ((Nat.choose a p : ℝ) * (p.factorial : ℝ) * ((a - p).factorial : ℝ)) * (a.factorial : ℝ)⁻¹ *
            ((Nat.choose a p : ℝ) * (1 / 3 : ℝ) ^ p * (2 / 3 : ℝ) ^ (a - p)) := by ring
      _ = (a.factorial : ℝ) * (a.factorial : ℝ)⁻¹ *
            ((Nat.choose a p : ℝ) * (1 / 3 : ℝ) ^ p * (2 / 3 : ℝ) ^ (a - p)) := by rw [hch]
      _ = _ := by rw [mul_inv_cancel₀ hfa, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hbin := add_pow (1 / 3 : ℝ) (2 / 3 : ℝ) a
  norm_num at hbin
  rw [Finset.sum_congr rfl fun p _ => (show (Nat.choose a p : ℝ) * (1 / 3 : ℝ) ^ p * (2 / 3 : ℝ) ^ (a - p) =
      (1 / 3 : ℝ) ^ p * (2 / 3 : ℝ) ^ (a - p) * (Nat.choose a p : ℝ) by ring)]
  exact hbin.symm

/-- Pointwise Cauchy–Schwarz bound for `‖T.Xi a a x ψ‖^2`. -/
lemma norm_sq_Xi_le (T : LaughlinGap.JetSystem) (a : ℕ) (x : T.X) (ψ : T.F) :
    ‖T.Xi a a x ψ‖ ^ 2 ≤ ∑ p ∈ Finset.range (a + 1), ‖T.c (a - p) x (T.b p x ψ)‖ ^ 2 := by
  have h1 : ‖T.Xi a a x ψ‖ ≤ ∑ p ∈ Finset.range (a + 1),
      |LaughlinGap.s3 a a p| * ‖T.c (a - p) x (T.b p x ψ)‖ := by
    change ‖(∑ p ∈ Finset.range (a + 1), (LaughlinGap.s3 a a p : ℂ) • (T.c (a - p) x * T.b p x)) ψ‖ ≤ _
    simp only [FunLike.coe_sum, ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply,
      mul_apply_eq_comp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖T.Xi a a x ψ‖ ^ 2
      ≤ (∑ p ∈ Finset.range (a + 1), |LaughlinGap.s3 a a p| * ‖T.c (a - p) x (T.b p x ψ)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ p ∈ Finset.range (a + 1), |LaughlinGap.s3 a a p| ^ 2) *
          (∑ p ∈ Finset.range (a + 1), ‖T.c (a - p) x (T.b p x ψ)‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = 1 * ∑ p ∈ Finset.range (a + 1), ‖T.c (a - p) x (T.b p x ψ)‖ ^ 2 := by
        simp_rw [sq_abs, sum_sq_s3_top]
    _ = _ := one_mul _

/-- **Upper bound `(2.5)`:** for every `AsymptoticallyPlanar` sequence and fixed `a : ℕ`,
`r3 a ψ ≤ (3/2 * (a + 1) + ε) * h ψ` eventually. -/
theorem r3_le_upper {S : ℕ → LaughlinGap.JetSystem} (hS : LaughlinGap.AsymptoticallyPlanar S)
    (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ψ : (S n).F,
      (S n).r3 a ψ ≤ (3 / 2 * ((a : ℝ) + 1) + ε) * (S n).h ψ := by
  set δ : ℝ := min 1 (ε / (9 * ((a : ℝ) + 1))) with hδ_def
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδe : 9 * ((a : ℝ) + 1) * δ ≤ ε := by
    have h := min_le_right 1 (ε / (9 * ((a : ℝ) + 1)))
    have hpos : (0 : ℝ) < 9 * ((a : ℝ) + 1) := by positivity
    calc 9 * ((a : ℝ) + 1) * δ ≤ 9 * ((a : ℝ) + 1) * (ε / (9 * ((a : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = ε := by field_simp [hpos.ne']
  have hpair : ∀ᶠ n in atTop, ∀ p ∈ Finset.range (a + 1), ∀ ψ : (S n).F,
      2 * ∫ x, ‖(S n).b p x ψ‖ ^ 2 ∂(S n).μ ≤ (1 + δ) * (S n).h ψ := by
    have hall : ∀ p ∈ Finset.range (a + 1), ∀ᶠ n in atTop, ∀ ψ : (S n).F,
        2 * ∫ x, ‖(S n).b p x ψ‖ ^ 2 ∂(S n).μ ≤ (1 + δ) * (S n).h ψ := fun p _ => by
      filter_upwards [LaughlinGap.pair_level hS p δ hδ] with n hn ψ
      linarith [(abs_le.1 (hn ψ)).2]
    exact (Filter.eventually_all_finset (Finset.range (a + 1))).2 hall
  have horth : ∀ᶠ n in atTop, ∀ p ∈ Finset.range (a + 1), ∀ x : (S n).X,
      ‖(S n).u (a - p) x‖ ^ 2 ≤ 1 + δ := by
    have hall : ∀ p ∈ Finset.range (a + 1), ∀ᶠ n in atTop, ∀ x : (S n).X,
        ‖(S n).u (a - p) x‖ ^ 2 ≤ 1 + δ := fun p _ => by
      filter_upwards [LaughlinGap.jets_orthonormal hS (a - p) (a - p) δ hδ] with n hn x
      have h1 := hn x
      rw [if_pos rfl] at h1
      have hre : ((S n).KU (a - p) (a - p) x x).re = ‖(S n).u (a - p) x‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      have h2 := (Complex.abs_re_le_norm _).trans h1
      rw [Complex.sub_re, hre, Complex.one_re] at h2
      linarith [(abs_le.1 h2).2]
    exact (Filter.eventually_all_finset (Finset.range (a + 1))).2 hall
  filter_upwards [hpair, horth] with n hpair_n horth_n ψ
  have h1 : (S n).r3 a ψ ≤
      3 * ∑ p ∈ Finset.range (a + 1), ∫ x, ‖(S n).c (a - p) x ((S n).b p x ψ)‖ ^ 2 ∂(S n).μ := by
    unfold LaughlinGap.JetSystem.r3
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hXi_bm : LaughlinGap.BddSM fun x => (S n).Xi a a x ψ := by
      have hOp : LaughlinGap.BddSM fun x => (S n).Xi a a x :=
        LaughlinGap.BddSM.sum _ fun p _ =>
          (((S n).c_bddSM (a - p)).opMul ((S n).b_bddSM p)).const_smul _
      exact hOp.apply (LaughlinGap.BddSM.const ψ)
    have hcb_bm : ∀ p, LaughlinGap.BddSM fun x => (S n).c (a - p) x ((S n).b p x ψ) := fun p =>
      ((S n).c_bddSM (a - p)).apply (((S n).b_bddSM p).apply (LaughlinGap.BddSM.const ψ))
    rw [← integral_finsetSum _ fun p _ => (hcb_bm p).norm_sq.integrable _]
    exact integral_mono (hXi_bm.norm_sq.integrable _)
      ((LaughlinGap.BddSM.sum _ fun p _ => (hcb_bm p).norm_sq).integrable _)
      fun x => norm_sq_Xi_le (S n) a x ψ
  have hterm : ∀ p ∈ Finset.range (a + 1),
      ∫ x, ‖(S n).c (a - p) x ((S n).b p x ψ)‖ ^ 2 ∂(S n).μ ≤
        ((1 + δ) ^ 2 / 2) * (S n).h ψ := fun p hp => by
    have hb_bm : LaughlinGap.BddSM fun x => (S n).b p x ψ :=
      ((S n).b_bddSM p).apply (LaughlinGap.BddSM.const ψ)
    have hcb_bm : LaughlinGap.BddSM fun x => (S n).c (a - p) x ((S n).b p x ψ) :=
      ((S n).c_bddSM (a - p)).apply hb_bm
    have hpt : ∀ x, ‖(S n).c (a - p) x ((S n).b p x ψ)‖ ^ 2 ≤ (1 + δ) * ‖(S n).b p x ψ‖ ^ 2 := fun x => by
      have hc := ((S n).c (a - p) x).le_of_opNorm_le ((S n).norm_a_le _) ((S n).b p x ψ)
      calc ‖(S n).c (a - p) x ((S n).b p x ψ)‖ ^ 2
          ≤ (‖(S n).u (a - p) x‖ * ‖(S n).b p x ψ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
        _ = ‖(S n).u (a - p) x‖ ^ 2 * ‖(S n).b p x ψ‖ ^ 2 := mul_pow _ _ _
        _ ≤ (1 + δ) * ‖(S n).b p x ψ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (horth_n p hp x) (sq_nonneg _)
    have hint : ∫ x, ‖(S n).c (a - p) x ((S n).b p x ψ)‖ ^ 2 ∂(S n).μ ≤
        (1 + δ) * ∫ x, ‖(S n).b p x ψ‖ ^ 2 ∂(S n).μ := by
      rw [← integral_const_mul]
      exact integral_mono (hcb_bm.norm_sq.integrable _) ((hb_bm.norm_sq.const_mul _).integrable _) hpt
    have hp2 := hpair_n p hp ψ
    have hnn : 0 ≤ (1 + δ) := by linarith
    nlinarith
  have hsum : ∑ p ∈ Finset.range (a + 1),
      ∫ x, ‖(S n).c (a - p) x ((S n).b p x ψ)‖ ^ 2 ∂(S n).μ ≤
      ((a : ℝ) + 1) * (((1 + δ) ^ 2 / 2) * (S n).h ψ) := by
    calc _ ≤ ∑ _p ∈ Finset.range (a + 1), (((1 + δ) ^ 2 / 2) * (S n).h ψ) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have hh_nn := (S n).h_nonneg ψ
  have hbound : 3 * (((a : ℝ) + 1) * ((1 + δ) ^ 2 / 2)) ≤ 3 / 2 * ((a : ℝ) + 1) + ε := by
    have hsq : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
    have h1 : 3 * (((a : ℝ) + 1) * ((1 + δ) ^ 2 / 2)) ≤
        3 / 2 * ((a : ℝ) + 1) + 9 / 2 * ((a : ℝ) + 1) * δ := by
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) + 1 := by positivity
      nlinarith
    nlinarith [show (0 : ℝ) ≤ ((a : ℝ) + 1) * δ by positivity]
  calc (S n).r3 a ψ
      ≤ 3 * (((a : ℝ) + 1) * (((1 + δ) ^ 2 / 2) * (S n).h ψ)) :=
        h1.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = (3 * (((a : ℝ) + 1) * ((1 + δ) ^ 2 / 2))) * (S n).h ψ := by ring
    _ ≤ (3 / 2 * ((a : ℝ) + 1) + ε) * (S n).h ψ := mul_le_mul_of_nonneg_right hbound hh_nn

/-! ## Theorem 3 (`thm:exchange`) from Lemma 4 (`PlanarFamily` form) -/

set_option maxHeartbeats 600000 in
/-- **Theorem 3 (`thm:exchange`), `PlanarFamily` form:**
given the `PlanarFamily` version of Lemma 4, transfers any valid exchange inequality
to all sufficiently large orders `q` of `PF`. -/
theorem theorem_3_exchange_at_pf {F2 : LaughlinSurface.DbarL2Estimate} {A : ℝ}
    (PF : PlanarFamily F2 A)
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
    (t : ℕ → ℝ) (ht0 : ∀ k, 0 ≤ t k)
    (ht_sum : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * t k)
    (u : ℝ) (f : ℕ →₀ ℝ)
    (hpos : ∀ a : ℕ, a ≠ 0 → a ≠ 1 → a ≠ 3 →
      0 ≤ u * LaughlinGap.q3 a + f a + ∑' k : ℕ, t k * ell k a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ S : LaughlinSurface.SurfaceModel A,
      PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
      ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q), ∀ ψ : S.F,
        -((∑' k : ℕ, t k) + ε) * (⟪ψ, S.H ψ⟫_ℂ).re ≤
          u * (⟪ψ, S.E3C ψ⟫_ℂ).re +
            ∑ a ∈ f.support, f a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ := by
  -- 1. Summability of t and of the Cauchy tail weights w k = t k * (4 e^3 (k + 3)^2)
  have ht_s : Summable t :=
    Summable.of_nonneg_of_le ht0 (fun k => by
      have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [ht0 k]) ht_sum
  set B : ℝ := ∑' k : ℕ, t k with hB_def
  have hB0 : 0 ≤ B := tsum_nonneg ht0
  let w : ℕ → ℝ := fun k => t k * (4 * Real.exp 3 * ((k : ℝ) + 3) ^ 2)
  have hw0 : ∀ k, 0 ≤ w k := fun k => mul_nonneg (ht0 k) (by positivity)
  have hw_sum : Summable w := by
    refine Summable.of_nonneg_of_le hw0 (fun k => ?_) (ht_sum.mul_left (36 * Real.exp 3))
    have hk : ((k : ℝ) + 3) ^ 2 ≤ 9 * ((k : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 4 * Real.exp 3 * ((k : ℝ) + 3) ^ 2 ≤ 36 * Real.exp 3 * ((k : ℝ) + 1) ^ 2 := by
      have := Real.exp_pos 3
      nlinarith
    have := mul_le_mul_of_nonneg_left h1 (ht0 k)
    linarith
  -- Choose K large enough that (3/2) * ∑'_{k > K} w k ≤ ε / 4
  have htail_t : Filter.Tendsto (fun N : ℕ => ∑' k : ℕ, w (k + N)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (∑' k : ℕ, w k) - ∑ k ∈ Finset.range N, w k)
        Filter.atTop (nhds ((∑' k : ℕ, w k) - (∑' k : ℕ, w k))) :=
      tendsto_const_nhds.sub hw_sum.hasSum.tendsto_sum_nat
    rw [sub_self] at h1
    refine h1.congr fun N => ?_
    exact (eq_sub_of_add_eq' (hw_sum.sum_add_tsum_nat_add N)).symm
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    (htail_t.eventually_lt_const (show (0 : ℝ) < ε / 6 by positivity))
  -- Use cutoff K (so included terms are k ∈ range (K + 1), tail starts at K + 1)
  have htail_bound : 3 / 2 * ∑' k : ℕ, w (k + (K + 1)) ≤ ε / 4 := by
    have h1 := (hK (K + 1) (Nat.le_succ K)).le
    linarith
  -- Summability of t k * |ell k a| for each a
  have hte_abs : ∀ a : ℕ, Summable fun k : ℕ => t k * |ell k a| := fun a => by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (ht0 k) (abs_nonneg _)) (fun k => ?_) hw_sum
    have hle := abs_ell_le_cauchy k a
    have hr : ((1 + 1 / ((k : ℝ) + 2))⁻¹) ^ a ≤ 1 := by
      refine pow_le_one₀ (by positivity) ?_
      exact (inv_le_one₀ (by positivity)).2 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])
    have hle1 : |ell k a| ≤ 4 * Real.exp 3 := by
      calc |ell k a| ≤ 4 * Real.exp 3 * ((1 + 1 / ((k : ℝ) + 2))⁻¹) ^ a := hle
        _ ≤ 4 * Real.exp 3 * 1 := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = 4 * Real.exp 3 := mul_one _
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 3) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hle2 : |ell k a| ≤ 4 * Real.exp 3 * ((k : ℝ) + 3) ^ 2 := by nlinarith [Real.exp_pos 3]
    exact mul_le_mul_of_nonneg_left hle2 (ht0 k)
  have hte_sum : ∀ a : ℕ, Summable fun k : ℕ => t k * ell k a := fun a =>
    Summable.of_norm ((hte_abs a).congr fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ht0 k)])
  -- 2. Apply Lemma 4 at η = ε / (8 * (B + 1)) for each k ≤ K
  set η : ℝ := ε / (8 * (B + 1)) with hη_def
  have hη : 0 < η := by positivity
  choose m₀ hm₀ using fun k => hswap k hη
  -- 3. Apply LaughlinGap.three_body uniformly via PlanarFamily with an explicit uniform J₀!
  set ε₃ : ℝ := ε / (8 * (|u| + 1)) with hε₃_def
  have hε₃ : 0 < ε₃ := by positivity
  -- Uniform cutoff J₀ depending ONLY on PF.CU 0 0 and ε₃!
  have h3_unif : ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ᶠ q : ℕ in atTop,
      ∀ S : LaughlinSurface.SurfaceModel A, PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
        ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q), ∀ ψ : S.F,
          |(D.system (PF.hR q) (PF.hδ q)).T3 ψ -
            ∑ a ∈ Finset.range (J + 1),
              LaughlinGap.q3 a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ| ≤
            ε₃ * (D.system (PF.hR q) (PF.hδ q)).h ψ := by
    obtain ⟨C, N, hCN⟩ := LaughlinGap.planarR3_bound
    set M : ℝ := √|PF.CU 0 0| with hM_def
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    set δ₃ : ℝ := ε₃ / (2 * (M ^ 2 + 1)) with hδ₃_def
    have hδ₃ : 0 < δ₃ := by positivity
    have ht := ENNReal.tendsto_sum_nat_add _ (LaughlinGap.three_body_series C N)
    obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.1
      (ht.eventually_le_const (show (0 : ENNReal) < ENNReal.ofReal δ₃ by simpa using hδ₃))
    refine ⟨J₀, fun J hJ => ?_⟩
    -- Prove that for ANY sequence T with PlanarUpTo PF.CU ..., eventually |T3 - ∑_{a ≤ J} q3 a r3 a| ≤ ε₃ h
    by_contra hnot
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ q ≥ n, ∃ (S : LaughlinSurface.SurfaceModel A)
        (_ : PF.L₀ q ≤ S.L) (_ : S.Near (PF.δ₀ q))
        (D : LaughlinSurface.JetData S (PF.R q) (PF.δ q)) (ψ : S.F),
        ε₃ * (D.system (PF.hR q) (PF.hδ q)).h ψ <
          |(D.system (PF.hR q) (PF.hδ q)).T3 ψ -
            ∑ a ∈ Finset.range (J + 1),
              LaughlinGap.q3 a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ| := fun n => by
      obtain ⟨q, hqn, S, hL, hS, D, ψ, hfail⟩ := hnot n
      exact ⟨q, hqn, S, hL, hS, D, ψ, hfail⟩
    choose q hqn S hL hS D ψ hfail using hex
    let T : ℕ → LaughlinGap.JetSystem := fun n => (D n).system (PF.hR (q n)) (PF.hδ (q n))
    have hP : ∀ n, LaughlinGap.PlanarUpTo PF.CU PF.CV PF.Cg PF.κ n (T n) := fun n =>
      planarUpTo_mono (hqn n) (PF.planar (q n) (S n) (hL n) (hS n) (D n)).some
    have hap : LaughlinGap.AsymptoticallyPlanar T :=
      LaughlinGap.asymptoticallyPlanar_of_upTo PF.hκ hP
    -- Notice ‖(T n).c 0 x‖ ≤ M for every n and x!
    have hM_c : ∀ n (x : (T n).X), ‖(T n).c 0 x‖ ≤ M := fun n x => by
      refine ((T n).norm_c_le 0 x).trans (Real.le_sqrt_of_sq_le ?_)
      have hdec := (hP n).decayU 0 0 x x
      rw [(hP n).d_self x, add_zero, one_pow, div_one, inner_self_eq_norm_sq_to_K,
        norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hdec
      exact hdec.trans (le_abs_self _)
    -- Apply LaughlinGap.form4_bound with our fixed M and δ₃ (mirroring LaughlinGap.three_body)!
    have hR : ∀ z, Measurable fun a : Fin 4 → ℂ =>
        ‖LaughlinGap.planarR3 z (a 0) (a 1) (a 2) (a 3)‖ₑ := fun z => by
      have h1 := (((LaughlinGap.IsKer.gram3_diag (hS := hap) z).const_mul 3).locP.1 ()).enorm
      have e : (fun a : Fin 4 → ℂ => ‖LaughlinGap.planarR3 z (a 0) (a 1) (a 2) (a 3)‖ₑ) =
          fun a : Fin 4 → ℂ => ‖3 * (1 / 3 * LaughlinGap.planarR3 z (a 0) (a 1) (a 2) (a 3))‖ₑ := by
        funext a; congr 1; ring
      rw [e]; exact h1
    have sect : ∀ g : ℂ × ℂ × ℂ → Fin 4 → ℂ, Measurable g →
        (∀ z, ∫⁻ w, ‖LaughlinGap.planarR3 z (g w 0) (g w 1) (g w 2) (g w 3)‖ₑ ≤
          ENNReal.ofReal (C * (z + 1) ^ N)) →
        ∫⁻ w, ‖LaughlinGap.rest3 J (g w)‖ₑ ≤ ENNReal.ofReal δ₃ := by
      intro g hg hb
      refine le_trans ?_ (hJ₀ (J + 1) (by omega))
      refine (lintegral_mono fun w => LaughlinGap.rest3_le J (g w)).trans ?_
      have hRg : ∀ z, Measurable fun w =>
          ‖LaughlinGap.planarR3 z (g w 0) (g w 1) (g w 2) (g w 3)‖ₑ := fun z => (hR z).comp hg
      have hRg' : ∀ z : ℕ, AEMeasurable (fun w => 4 * ‖LaughlinGap.q3 (z + (J + 1))‖ₑ *
          ‖LaughlinGap.planarR3 (z + (J + 1)) (g w 0) (g w 1) (g w 2) (g w 3)‖ₑ) volume :=
        fun z => ((hRg _).const_mul _).aemeasurable
      rw [lintegral_tsum hRg']
      refine ENNReal.tsum_le_tsum fun z => ?_
      rw [lintegral_const_mul _ (hRg _)]
      gcongr
      exact hb _
    have hm := (LaughlinGap.rest3_ker hap J).locP.1 ()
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
    have b1 := (LaughlinGap.lintegral_plane3_le (hm.comp g1).enorm).trans (sect _ g1 fun z => (hCN z).1 0)
    have b2 := (LaughlinGap.lintegral_plane3_le (hm.comp g2).enorm).trans (sect _ g2 fun z => (hCN z).2 0)
    have hfb := LaughlinGap.form4_bound
      (k := fun n y y' => -4 * LaughlinGap.kerT3 (T n) y y' -
        ∑ z ∈ Finset.range (J + 1),
          (LaughlinGap.q3 z : ℂ) * (12 * LaughlinGap.gram3 (T n) z z z y y'))
      (LaughlinGap.rest3_ker hap J) hδ₃.le b1 b2 (fun n => (T n).bm_c 0) hM0 hM_c hδ₃
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hfb
    let ψ₀ : (T n₀).F := ψ n₀
    have hle := hn₀ n₀ le_rfl ψ₀
    have hk : ∀ z ∈ Finset.range (J + 1), LaughlinGap.BM fun P : ((T n₀).X × (T n₀).X) × ((T n₀).X × (T n₀).X) =>
        (LaughlinGap.q3 z : ℂ) * (12 * LaughlinGap.gram3 (T n₀) z z z P.1 P.2) := fun z _ =>
      (LaughlinGap.BM.const _).mul ((LaughlinGap.BM.const 12).mul ((T n₀).bm_gram3 z z z))
    have e : (T n₀).T3 ψ₀ - ∑ z ∈ Finset.range (J + 1), LaughlinGap.q3 z * (T n₀).r3 z ψ₀ =
        (LaughlinGap.Qform ((T n₀).μ.prod (T n₀).μ) (fun y y' => -4 * LaughlinGap.kerT3 (T n₀) y y' -
          ∑ z ∈ Finset.range (J + 1),
            (LaughlinGap.q3 z : ℂ) * (12 * LaughlinGap.gram3 (T n₀) z z z y y'))
          ((T n₀).field3 ψ₀)).re := by
      rw [LaughlinGap.Qform_sub ((LaughlinGap.BM.const (-4)).mul (T n₀).bm_kerT3)
            (LaughlinGap.BM.sum _ hk) ((T n₀).bm_field3 ψ₀),
          LaughlinGap.Qform_sum _ hk ((T n₀).bm_field3 ψ₀), Complex.sub_re,
          ← LaughlinGap.JetSystem.T3_form]
      congr 1
      simp_rw [LaughlinGap.Qform_const_mul (LaughlinGap.q3 _ : ℂ),
        ← LaughlinGap.JetSystem.r3_form, ← Complex.ofReal_mul]
      rw [← Complex.ofReal_sum, Complex.ofReal_re]
    have hfinal : |(T n₀).T3 ψ₀ -
        ∑ z ∈ Finset.range (J + 1), LaughlinGap.q3 z * (T n₀).r3 z ψ₀| ≤
        ε₃ * (T n₀).h ψ₀ := by
      rw [e]
      refine (Complex.abs_re_le_norm _).trans (hle.trans ?_)
      have hh := (T n₀).h_nonneg ψ₀
      have hmul : (δ₃ + δ₃) * (M ^ 2 + 1) = ε₃ := by rw [hδ₃_def]; field_simp; ring
      have hMle : (δ₃ + δ₃) * M ^ 2 ≤ ε₃ := by
        have : 0 ≤ δ₃ + δ₃ := by positivity
        nlinarith
      nlinarith
    exact (not_le_of_gt (hfail n₀)) hfinal
  obtain ⟨J₀, hJ₀_all⟩ := h3_unif
  -- 4. Choose the common cutoff m ≥ max J₀ (max (sup f.support) (sup_{k ≤ K} m₀ k))
  let m : ℕ := max J₀ (max (f.support.sup id) ((Finset.range (K + 1)).sup m₀))
  have hm_J₀ : J₀ ≤ m := le_max_left _ _
  have hm_f : ∀ a ∈ f.support, a ∈ Finset.range (m + 1) := fun a ha => by
    rw [Finset.mem_range]
    have h1 : a ≤ f.support.sup id := Finset.le_sup (f := id) ha
    have h2 : f.support.sup id ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hm_swap : ∀ k ∈ Finset.range (K + 1), m₀ k ≤ m := fun k hk =>
    (Finset.le_sup (f := m₀) hk).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hq_3 := hJ₀_all m hm_J₀
  -- Define b a = u * q3 a + f a + ∑_{k ≤ K} t k * ell k a
  let b : ℕ → ℝ := fun a => u * LaughlinGap.q3 a + f a + ∑ k ∈ Finset.range (K + 1), t k * ell k a
  let neg_b : ℕ → ℝ := fun a => max 0 (-b a)
  -- For a ∉ {0, 1, 3}, neg_b a ≤ ∑'_k t(k + K + 1) * |ell(k + K + 1, a)|
  have hneg_b : ∀ a : ℕ, a ≠ 0 → a ≠ 1 → a ≠ 3 →
      neg_b a ≤ ∑' k : ℕ, t (k + (K + 1)) * |ell (k + (K + 1)) a| := by
    intro a ha0 ha1 ha3
    have hp := hpos a ha0 ha1 ha3
    have hsplit := (hte_sum a).sum_add_tsum_nat_add (K + 1)
    rw [← hsplit] at hp
    have hneg : -b a ≤ ∑' k : ℕ, t (k + (K + 1)) * ell (k + (K + 1)) a := by
      simp only [b]; linarith
    have htail_le : ∑' k : ℕ, t (k + (K + 1)) * ell (k + (K + 1)) a ≤
        ∑' k : ℕ, t (k + (K + 1)) * |ell (k + (K + 1)) a| := by
      have hs1 : Summable fun k : ℕ => t (k + (K + 1)) * ell (k + (K + 1)) a :=
        (summable_nat_add_iff (f := fun k => t k * ell k a) (K + 1)).2 (hte_sum a)
      have hs2 : Summable fun k : ℕ => t (k + (K + 1)) * |ell (k + (K + 1)) a| :=
        (summable_nat_add_iff (f := fun k => t k * |ell k a|) (K + 1)).2 (hte_abs a)
      exact hs1.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (le_abs_self _) (ht0 _)) hs2
    refine max_le ?_ (hneg.trans htail_le)
    exact tsum_nonneg fun k => mul_nonneg (ht0 _) (abs_nonneg _)
  -- 5. Upper bound on r3 a for each a ∈ range (m + 1)
  set δr : ℝ := ε / (4 * (∑ a ∈ Finset.range (m + 1), neg_b a + 1)) with hδr_def
  have hδr : 0 < δr := by
    have hnn : 0 ≤ ∑ a ∈ Finset.range (m + 1), neg_b a :=
      Finset.sum_nonneg fun a _ => le_max_left _ _
    positivity
  have hq_r3 : ∀ᶠ q : ℕ in atTop, ∀ a ∈ Finset.range (m + 1),
      ∀ S : LaughlinSurface.SurfaceModel A, PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
        ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q), ∀ ψ : S.F,
          (D.system (PF.hR q) (PF.hδ q)).r3 a ψ ≤
            (3 / 2 * ((a : ℝ) + 1) + δr) * (D.system (PF.hR q) (PF.hδ q)).h ψ := by
    refine (Filter.eventually_all_finset (Finset.range (m + 1))).2 fun a _ => ?_
    exact PF.eventually_of_asympt
      (Q := fun T => ∀ ψ : T.F, T.r3 a ψ ≤ (3 / 2 * ((a : ℝ) + 1) + δr) * T.h ψ)
      (fun T hT => r3_le_upper hT a hδr)
  have hq_swap : ∀ᶠ q : ℕ in atTop, ∀ k ∈ Finset.range (K + 1),
      ∀ S : LaughlinSurface.SurfaceModel A, PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
        ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q),
          ∃ (Gk : S.V →L[ℂ] S.V) (Mk : TensorVU S.V S.U →L[ℂ] TensorVU S.V S.U),
            (∀ ψ : S.F, 0 ≤ (⟪ψ, S.E2 Gk ψ⟫_ℂ).re - (⟪ψ, S.E3 Mk ψ⟫_ℂ).re) ∧
            ‖Gk - 1‖ ≤ η ∧
            ∀ ψ : S.F,
              |(⟪ψ, S.E3 Mk ψ⟫_ℂ).re -
                ∑ a ∈ Finset.range (m + 1), ell k a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ| ≤
                  η * (⟪ψ, S.H ψ⟫_ℂ).re :=
    (Filter.eventually_all_finset (Finset.range (K + 1))).2 fun k hk => hm₀ k m (hm_swap k hk)
  -- 6. Combine all bounds at q!
  filter_upwards [hq_swap, hq_3, hq_r3] with q hsw_q h3_q hr3_q S hL hS D ψ
  set Hψ : ℝ := (⟪ψ, S.H ψ⟫_ℂ).re with hHψ
  have hh_eq : (D.system (PF.hR q) (PF.hδ q)).h ψ = Hψ := D.system_h (PF.hR q) (PF.hδ q) ψ
  have hH_nn : 0 ≤ Hψ := hh_eq ▸ (D.system (PF.hR q) (PF.hδ q)).h_nonneg ψ
  -- Bound ∑_{k ≤ K} t k * ∑_{a ≤ m} ell k a * r3 a ψ ≤ (B + ε / 4) * Hψ
  have hswap_sum : ∑ k ∈ Finset.range (K + 1),
      t k * ∑ a ∈ Finset.range (m + 1), ell k a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ ≤
      (B + ε / 4) * Hψ := by
    have htk_le : ∀ k ∈ Finset.range (K + 1),
        t k * ∑ a ∈ Finset.range (m + 1), ell k a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ ≤
          t k * ((1 + 2 * η) * Hψ) := fun k hk => by
      obtain ⟨Gk, Mk, hpos_k, hG_k, hM_k⟩ := hsw_q k hk S hL hS D
      have h1 := (abs_le.1 (hM_k ψ)).1
      have h2 := hpos_k ψ
      have h3 := re_inner_E2_le_of_norm_sub_one S hG_k ψ
      refine mul_le_mul_of_nonneg_left ?_ (ht0 k)
      linarith
    have hsum_t : ∑ k ∈ Finset.range (K + 1), t k ≤ B :=
      ht_s.sum_le_tsum (Finset.range (K + 1)) fun k _ => ht0 k
    have h2ηB : 2 * η * B ≤ ε / 4 := by
      have hB1 : 0 < B + 1 := by linarith
      calc 2 * η * B = 2 * (ε / (8 * (B + 1))) * B := rfl
        _ = ε / 4 * (B / (B + 1)) := by field_simp [hB1.ne']; ring
        _ ≤ ε / 4 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hB1).2 (by linarith)) (by positivity)
        _ = ε / 4 := mul_one _
    calc _ ≤ ∑ k ∈ Finset.range (K + 1), t k * ((1 + 2 * η) * Hψ) := Finset.sum_le_sum htk_le
      _ = (∑ k ∈ Finset.range (K + 1), t k) * ((1 + 2 * η) * Hψ) := (Finset.sum_mul _ _ _).symm
      _ ≤ B * ((1 + 2 * η) * Hψ) := mul_le_mul_of_nonneg_right hsum_t (by positivity)
      _ = (B + 2 * η * B) * Hψ := by ring
      _ ≤ (B + ε / 4) * Hψ := mul_le_mul_of_nonneg_right (by linarith) hH_nn
  -- Bound u * ∑_{a ≤ m} q3 a * r3 a ψ ≤ u * (⟪ψ, S.E3C ψ⟫).re + (ε / 8) * Hψ
  have hu_bound : u * ∑ a ∈ Finset.range (m + 1),
      LaughlinGap.q3 a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ ≤
      u * (⟪ψ, S.E3C ψ⟫_ℂ).re + (ε / 8) * Hψ := by
    have h3 := h3_q S hL hS D ψ
    rw [← system_E3C_eq_T3 D (PF.hR q) (PF.hδ q) ψ, hh_eq] at h3
    have habs : |u * ((⟪ψ, S.E3C ψ⟫_ℂ).re - ∑ a ∈ Finset.range (m + 1),
        LaughlinGap.q3 a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ)| ≤ (ε / 8) * Hψ := by
      rw [abs_mul]
      calc |u| * |(⟪ψ, S.E3C ψ⟫_ℂ).re - ∑ a ∈ Finset.range (m + 1),
              LaughlinGap.q3 a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ|
          ≤ |u| * (ε₃ * Hψ) := mul_le_mul_of_nonneg_left h3 (abs_nonneg u)
        _ ≤ (|u| + 1) * (ε₃ * Hψ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (ε / 8) * Hψ := by rw [hε₃_def]; field_simp
    have hle := (abs_le.1 habs).1
    linarith
  -- Rewrite ∑_{a ∈ range (m + 1)} f a * r3 a ψ = ∑_{a ∈ f.support} f a * r3 a ψ
  have hf_eq : ∑ a ∈ Finset.range (m + 1), f a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ =
      ∑ a ∈ f.support, f a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ := by
    refine (Finset.sum_subset hm_f ?_).symm
    intro a _ ha
    simp [Finsupp.notMem_support_iff.1 ha]
  -- Upper bound on ∑_{a ≤ m} b a * r3 a ψ
  have hb_upper : ∑ a ∈ Finset.range (m + 1), b a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ ≤
      u * (⟪ψ, S.E3C ψ⟫_ℂ).re +
        ∑ a ∈ f.support, f a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ +
        (B + ε / 4 + ε / 8) * Hψ := by
    have hsplit_b : ∑ a ∈ Finset.range (m + 1), b a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ =
        u * (∑ a ∈ Finset.range (m + 1), LaughlinGap.q3 a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ) +
        (∑ a ∈ Finset.range (m + 1), f a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ) +
        ∑ k ∈ Finset.range (K + 1),
          t k * ∑ a ∈ Finset.range (m + 1), ell k a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ := by
      simp only [b, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit_b, hf_eq]
    linarith
  -- Lower bound on ∑_{a ≤ m} b a * r3 a ψ ≥ -(ε / 2) * Hψ
  have hb_lower : -(ε / 2) * Hψ ≤
      ∑ a ∈ Finset.range (m + 1), b a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ := by
    have hr3_nn : ∀ a, 0 ≤ (D.system (PF.hR q) (PF.hδ q)).r3 a ψ := fun a =>
      mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
    have hr3_zero : ∀ {a : ℕ}, (a = 0 ∨ a = 1 ∨ a = 3) →
        (D.system (PF.hR q) (PF.hδ q)).r3 a ψ = 0 := fun ha => by
      unfold LaughlinGap.JetSystem.r3
      have hz : ∀ x, (D.system (PF.hR q) (PF.hδ q)).Xi _ _ x ψ = 0 := fun x => by
        rw [(D.system (PF.hR q) (PF.hδ q)).Xi_zero ha]; rfl
      simp [hz]
    have hpt : ∀ a ∈ Finset.range (m + 1),
        -(if a = 0 ∨ a = 1 ∨ a = 3 then (0 : ℝ) else
            neg_b a * ((3 / 2 * ((a : ℝ) + 1) + δr) * Hψ)) ≤
          b a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ := fun a ha => by
      by_cases hz : a = 0 ∨ a = 1 ∨ a = 3
      · rw [if_pos hz, hr3_zero hz, mul_zero, neg_zero]
      · rw [if_neg hz]
        have h1 : -neg_b a ≤ b a := by
          have := le_max_right (0 : ℝ) (-b a)
          linarith
        have h2 : -neg_b a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ ≤
            b a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ :=
          mul_le_mul_of_nonneg_right h1 (hr3_nn a)
        have h3 := hr3_q a ha S hL hS D ψ
        rw [hh_eq] at h3
        have h4 : neg_b a * (D.system (PF.hR q) (PF.hδ q)).r3 a ψ ≤
            neg_b a * ((3 / 2 * ((a : ℝ) + 1) + δr) * Hψ) :=
          mul_le_mul_of_nonneg_left h3 (le_max_left _ _)
        linarith
    have hsum_neg : ∑ a ∈ Finset.range (m + 1),
        (if a = 0 ∨ a = 1 ∨ a = 3 then (0 : ℝ) else
            neg_b a * ((3 / 2 * ((a : ℝ) + 1) + δr) * Hψ)) ≤ (ε / 2) * Hψ := by
      have hterm1 : ∑ a ∈ Finset.range (m + 1),
          (if a = 0 ∨ a = 1 ∨ a = 3 then (0 : ℝ) else neg_b a * (3 / 2 * ((a : ℝ) + 1))) ≤ ε / 4 := by
        have hle_a : ∀ a ∈ Finset.range (m + 1),
            (if a = 0 ∨ a = 1 ∨ a = 3 then (0 : ℝ) else neg_b a * (3 / 2 * ((a : ℝ) + 1))) ≤
            3 / 2 * ∑' k : ℕ, t (k + (K + 1)) * (((a : ℝ) + 1) * |ell (k + (K + 1)) a|) := fun a _ => by
          by_cases hz : a = 0 ∨ a = 1 ∨ a = 3
          · rw [if_pos hz]
            exact mul_nonneg (by norm_num) (tsum_nonneg fun k =>
              mul_nonneg (ht0 _) (mul_nonneg (by positivity) (abs_nonneg _)))
          · rw [if_neg hz]
            push Not at hz
            have hnb := hneg_b a hz.1 hz.2.1 hz.2.2
            calc neg_b a * (3 / 2 * ((a : ℝ) + 1))
                ≤ (∑' k : ℕ, t (k + (K + 1)) * |ell (k + (K + 1)) a|) * (3 / 2 * ((a : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_right hnb (by positivity)
              _ = 3 / 2 * (((a : ℝ) + 1) * ∑' k : ℕ, t (k + (K + 1)) * |ell (k + (K + 1)) a|) := by ring
              _ = 3 / 2 * ∑' k : ℕ, ((a : ℝ) + 1) * (t (k + (K + 1)) * |ell (k + (K + 1)) a|) := by
                  rw [← tsum_mul_left]
              _ = _ := by
                  congr 1
                  refine tsum_congr fun k => by ring
        have hsum_k : ∀ a ∈ Finset.range (m + 1),
            Summable fun k : ℕ => t (k + (K + 1)) * (((a : ℝ) + 1) * |ell (k + (K + 1)) a|) := fun a _ => by
          have hs := ((summable_nat_add_iff (f := fun k => t k * |ell k a|) (K + 1)).2 (hte_abs a)).mul_left ((a : ℝ) + 1)
          exact hs.congr fun k => by ring
        calc _ ≤ ∑ a ∈ Finset.range (m + 1),
                3 / 2 * ∑' k : ℕ, t (k + (K + 1)) * (((a : ℝ) + 1) * |ell (k + (K + 1)) a|) :=
              Finset.sum_le_sum hle_a
          _ = 3 / 2 * ∑ a ∈ Finset.range (m + 1),
                ∑' k : ℕ, t (k + (K + 1)) * (((a : ℝ) + 1) * |ell (k + (K + 1)) a|) :=
              (Finset.mul_sum _ _ _).symm
          _ = 3 / 2 * ∑' k : ℕ, ∑ a ∈ Finset.range (m + 1),
                t (k + (K + 1)) * (((a : ℝ) + 1) * |ell (k + (K + 1)) a|) := by
              congr 1
              exact (Summable.tsum_finsetSum hsum_k).symm
          _ ≤ 3 / 2 * ∑' k : ℕ, w (k + (K + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have hs_lhs : Summable fun k : ℕ => ∑ a ∈ Finset.range (m + 1),
                  t (k + (K + 1)) * (((a : ℝ) + 1) * |ell (k + (K + 1)) a|) :=
                summable_sum hsum_k
              have hs_rhs : Summable fun k : ℕ => w (k + (K + 1)) :=
                (summable_nat_add_iff (f := w) (K + 1)).2 hw_sum
              refine hs_lhs.tsum_le_tsum (fun k => ?_) hs_rhs
              rw [← Finset.mul_sum]
              obtain ⟨hc_s, hc_le⟩ := cauchy_ell_sum_bound_proof (k + (K + 1))
              have hfin_le := hc_s.sum_le_tsum (Finset.range (m + 1)) fun a _ => by positivity
              exact mul_le_mul_of_nonneg_left (hfin_le.trans hc_le) (ht0 _)
          _ ≤ ε / 4 := htail_bound
      have hterm2 : ∑ a ∈ Finset.range (m + 1),
          (if a = 0 ∨ a = 1 ∨ a = 3 then (0 : ℝ) else neg_b a * δr) ≤ ε / 4 := by
        have h1 : ∑ a ∈ Finset.range (m + 1),
            (if a = 0 ∨ a = 1 ∨ a = 3 then (0 : ℝ) else neg_b a * δr) ≤
            (∑ a ∈ Finset.range (m + 1), neg_b a) * δr := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs
          · exact mul_nonneg (le_max_left _ _) hδr.le
          · exact le_rfl
        have hnn : 0 ≤ ∑ a ∈ Finset.range (m + 1), neg_b a :=
          Finset.sum_nonneg fun a _ => le_max_left _ _
        have hpos : 0 < ∑ a ∈ Finset.range (m + 1), neg_b a + 1 := by linarith
        calc _ ≤ (∑ a ∈ Finset.range (m + 1), neg_b a) * δr := h1
          _ ≤ (∑ a ∈ Finset.range (m + 1), neg_b a + 1) * δr :=
              mul_le_mul_of_nonneg_right (by linarith) hδr.le
          _ = ε / 4 := by rw [hδr_def]; field_simp [hpos.ne']
      have hsplit : ∑ a ∈ Finset.range (m + 1),
          (if a = 0 ∨ a = 1 ∨ a = 3 then (0 : ℝ) else
              neg_b a * ((3 / 2 * ((a : ℝ) + 1) + δr) * Hψ)) =
          ((∑ a ∈ Finset.range (m + 1),
              if a = 0 ∨ a = 1 ∨ a = 3 then (0 : ℝ) else neg_b a * (3 / 2 * ((a : ℝ) + 1))) +
            (∑ a ∈ Finset.range (m + 1),
              if a = 0 ∨ a = 1 ∨ a = 3 then (0 : ℝ) else neg_b a * δr)) * Hψ := by
        rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right (by linarith) hH_nn
    have hsum_pt := Finset.sum_le_sum hpt
    rw [Finset.sum_neg_distrib] at hsum_pt
    linarith
  -- Final combination: (1/4 + 1/8 + 1/2) ε = 7/8 ε ≤ ε
  nlinarith [hH_nn, hε]

end SeidelTang
