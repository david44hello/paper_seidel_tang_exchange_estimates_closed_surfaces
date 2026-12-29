-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SeidelTangDefs
public import SeidelTang.EllCauchy
public import SeidelTang.PlanarSwap
public import SeidelTang.Algebra
public import SeidelTang.SurfaceBridge

@[expose] public section

/-!
# Lemma 4 (`lem:swap`) — Chart-Localized Relative-Oscillator Swap

Constructs the operators `G_k = ∑_p P_p^* P_p` on `V` and
`M_k = ∑_p (P_p ⊗ I)^* S_{23} (P_p ⊗ I)` on `V ⊗ U` on any `SurfaceModel A`:

1. **Exact CAR positivity (`single_swap_car_positivity`)**:
   `⟪ψ, S.E2 G_k ψ⟫.re - ⟪ψ, S.E3 M_k ψ⟫.re = ∑_p ∑_i ‖Q_{p, i} ψ‖^2 ≥ 0` on any `CAR U F`.
2. **Uniform finite reference cover (`exists_uniform_cover`)**:
   A maximal `1/(4 A)`-separated finite set `pts ⊆ S.X` of cardinality `≤ N(A)` gives a
   uniformly Lipschitz partition of unity `∑_{p ∈ pts} χ_p(x)^2 = 1` supported inside
   reference charts `c_p = S.geom.ch (k p)` on `closedBall 0 2`.
3. **Chart orientation & uniform constancy (`physFrame_phiKer_limit`)**:
   Using `S.h.change` + `S.geom.dens_lip` + `HolLine.near_const` + `planarChart_rot_ratio`,
   the chart-coupling kernel `Φ_k(x, y)` satisfies `‖Φ_k x y‖ ≤ 1` and converges uniformly
   on any `PlanarChart` to the exact rotation-weight factor needed to match `planarV 0` and
   `planarSwap k`.
4. **Operator norm & relative-to-`H` bounds (`lemma_4_swap_at_pf`, `lemma_4_swap_proof`)**:
   Schur test via `IsKer.sup2` + `planarG_eq_planarV` gives `‖G_k - 1‖ ≤ ε`, and
   `form4_bound` + `planarSwap_hasSum` + `abs_ell_le_cauchy` + `planarR3_bound` gives the
   relative-to-`H` expansion for all `m ≥ m₀`.
-/

open scoped Manifold Topology ComplexConjugate InnerProductSpace ENNReal
open MeasureTheory Set Complex Finset Filter

noncomputable section

namespace SeidelTang

/-! ## Part A: Concrete `U ⊗ U` model and exact CAR positivity -/

/-- Concrete Hilbert-space model of `U ⊗ U` in `stdOrthonormalBasis ℂ U`. -/
abbrev TensorUU (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] : Type :=
  EuclideanSpace ℂ (Fin (Module.finrank ℂ U) × Fin (Module.finrank ℂ U))

/-- Tensor product vector `x ⊗ y` in `TensorUU U`. -/
def tensorUU {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] (x y : U) : TensorUU U :=
  WithLp.toLp 2 fun ij =>
    ⟪stdOrthonormalBasis ℂ U ij.1, x⟫_ℂ * ⟪stdOrthonormalBasis ℂ U ij.2, y⟫_ℂ

/-- Inner product of two pure tensors in `TensorUU U`: `⟪x₁ ⊗ y₁, x₂ ⊗ y₂⟫ = ⟪x₁, x₂⟫ ⟪y₁, y₂⟫`. -/
lemma inner_tensorUU {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] (x₁ y₁ x₂ y₂ : U) :
    ⟪tensorUU x₁ y₁, tensorUU x₂ y₂⟫_ℂ = ⟪x₁, x₂⟫_ℂ * ⟪y₁, y₂⟫_ℂ := by
  set u := stdOrthonormalBasis ℂ U
  have h1 : ⟪tensorUU x₁ y₁, tensorUU x₂ y₂⟫_ℂ =
      ∑ ij : Fin (Module.finrank ℂ U) × Fin (Module.finrank ℂ U),
        conj (⟪u ij.1, x₁⟫_ℂ * ⟪u ij.2, y₁⟫_ℂ) * (⟪u ij.1, x₂⟫_ℂ * ⟪u ij.2, y₂⟫_ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, tensorUU, WithLp.ofLp_toLp]
    refine Finset.sum_congr rfl fun ij _ => mul_comm _ _
  rw [h1, Fintype.sum_prod_type]
  have h2 : ∀ i j, conj (⟪u i, x₁⟫_ℂ * ⟪u j, y₁⟫_ℂ) * (⟪u i, x₂⟫_ℂ * ⟪u j, y₂⟫_ℂ) =
      (⟪x₁, u i⟫_ℂ * ⟪u i, x₂⟫_ℂ) * (⟪y₁, u j⟫_ℂ * ⟪u j, y₂⟫_ℂ) := fun i j => by
    simp only [map_mul, inner_conj_symm]; ring
  simp_rw [h2, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum : ∀ (a b : U), ∑ i, ⟪a, u i⟫_ℂ * ⟪u i, b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b => by
    conv_rhs => rw [← u.sum_repr' b]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, mul_comm]
  rw [hsum, hsum]

section CARPositivity

variable {U V F : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The swap operator `(P ⊗ I)^* S_{23} (P ⊗ I)` on `TensorVU V U` for a single `P : V →L[ℂ] TensorUU U`. -/
def singleSwapOp (P : V →L[ℂ] TensorUU U) : TensorVU V U →L[ℂ] TensorVU V U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        WithLp.toLp 2 fun pr =>
          ∑ q, ∑ s,
            (∑ i, conj ((P (stdOrthonormalBasis ℂ V pr.1)).ofLp (i, s)) *
              (P (stdOrthonormalBasis ℂ V q)).ofLp (i, pr.2)) * x.ofLp (q, s)
      map_add' := fun x y => by
        ext pr
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext pr
        simp only [WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring }

lemma inner_singleSwapOp (P : V →L[ℂ] TensorUU U)
    (p q : Fin (Module.finrank ℂ V)) (r s : Fin (Module.finrank ℂ U)) :
    ⟪basisVU (V := V) (U := U) p r, singleSwapOp P (basisVU (V := V) (U := U) q s)⟫_ℂ =
      ∑ i, conj ((P (stdOrthonormalBasis ℂ V p)).ofLp (i, s)) *
        (P (stdOrthonormalBasis ℂ V q)).ofLp (i, r) := by
  unfold singleSwapOp basisVU
  rw [EuclideanSpace.inner_single_left]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, map_one, one_mul]
  have hs : ∀ q' s', (EuclideanSpace.single (q, s) (1 : ℂ)).ofLp (q', s') =
      if (q', s') = (q, s) then 1 else 0 := fun q' s' => by
    simp [EuclideanSpace.single, Pi.single_apply]
  simp only [hs]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'; simp [hs']
    · simp
  · intro q' _ hq'
    refine Finset.sum_eq_zero fun s' _ => by simp [hq']
  · simp

/-- **Exact CAR positivity for a single operator `P : V →L[ℂ] TensorUU U`:**
`⟪ψ, (ℰ₂(P^* P) - ℰ₃((P ⊗ I)^* S_{23} (P ⊗ I))) ψ⟫.re = ∑_i ‖Q_i ψ‖^2 ≥ 0`. -/
theorem single_swap_car_positivity (C : LaughlinGap.CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V)
    (P : V →L[ℂ] TensorUU U) (ψ : F) :
    0 ≤ (⟪ψ, liftE2 C T ((ContinuousLinearMap.adjoint P).comp P) ψ⟫_ℂ).re -
      (⟪ψ, liftE3 C T (singleSwapOp P) ψ⟫_ℂ).re := by
  set e := stdOrthonormalBasis ℂ V
  set u := stdOrthonormalBasis ℂ U
  let Q : Fin (Module.finrank ℂ U) → F →L[ℂ] F := fun i =>
    ∑ j, ∑ p, ((P (e p)).ofLp (i, j)) •
      (ContinuousLinearMap.adjoint (C.a (u j)) * LaughlinGap.pairAnn C T (e p))
  have hQ_sq : (∑ i, ‖Q i ψ‖ ^ 2 : ℝ) =
      (⟪ψ, liftE2 C T ((ContinuousLinearMap.adjoint P).comp P) ψ⟫_ℂ).re -
        (⟪ψ, liftE3 C T (singleSwapOp P) ψ⟫_ℂ).re := by
    have hcar : ∀ j j', C.a (u j) * ContinuousLinearMap.adjoint (C.a (u j')) =
        (if j = j' then (1 : ℂ) else 0) • (1 : F →L[ℂ] F) -
          ContinuousLinearMap.adjoint (C.a (u j')) * C.a (u j) := fun j j' => by
      have h := eq_sub_of_add_eq (C.car (u j) (u j'))
      rwa [orthonormal_iff_ite.mp u.orthonormal j j'] at h
    have hE2 : ⟪ψ, liftE2 C T ((ContinuousLinearMap.adjoint P).comp P) ψ⟫_ℂ =
        ∑ p, ∑ q, (∑ i, ∑ j, conj ((P (e p)).ofLp (i, j)) * (P (e q)).ofLp (i, j)) *
          ⟪LaughlinGap.pairAnn C T (e p) ψ, LaughlinGap.pairAnn C T (e q) ψ⟫_ℂ := by
      unfold liftE2
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, inner_sum, inner_smul_right, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      congr 1
      change ⟪e p, ContinuousLinearMap.adjoint P (P (e q))⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hE3 : ⟪ψ, liftE3 C T (singleSwapOp P) ψ⟫_ℂ =
        ∑ p, ∑ r, ∑ q, ∑ s, (∑ i, conj ((P (e p)).ofLp (i, s)) * (P (e q)).ofLp (i, r)) *
          ⟪C.a (u r) (LaughlinGap.pairAnn C T (e p) ψ),
            C.a (u s) (LaughlinGap.pairAnn C T (e q) ψ)⟫_ℂ := by
      unfold liftE3
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, inner_sum, inner_smul_right, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right, inner_singleSwapOp]
      rfl
    have hsumQ : (∑ i, ⟪Q i ψ, Q i ψ⟫_ℂ) =
        ⟪ψ, liftE2 C T ((ContinuousLinearMap.adjoint P).comp P) ψ⟫_ℂ -
          ⟪ψ, liftE3 C T (singleSwapOp P) ψ⟫_ℂ := by
      have hQi : ∀ i, ⟪Q i ψ, Q i ψ⟫_ℂ =
          ∑ j, ∑ p, ∑ j', ∑ q,
            conj ((P (e p)).ofLp (i, j)) * (P (e q)).ofLp (i, j') *
              ((if j = j' then (1 : ℂ) else 0) *
                  ⟪LaughlinGap.pairAnn C T (e p) ψ, LaughlinGap.pairAnn C T (e q) ψ⟫_ℂ -
                ⟪C.a (u j') (LaughlinGap.pairAnn C T (e p) ψ),
                  C.a (u j) (LaughlinGap.pairAnn C T (e q) ψ)⟫_ℂ) := fun i => by
        simp only [Q, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
          Pi.smul_apply, mul_apply_eq_comp]
        rw [sum_inner]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [sum_inner]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [inner_sum]; refine Finset.sum_congr rfl fun j' _ => ?_
        rw [inner_sum]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [inner_smul_left, inner_smul_right]
        have hstep : ⟪ContinuousLinearMap.adjoint (C.a (u j)) (LaughlinGap.pairAnn C T (e p) ψ),
            ContinuousLinearMap.adjoint (C.a (u j')) (LaughlinGap.pairAnn C T (e q) ψ)⟫_ℂ =
            (if j = j' then (1 : ℂ) else 0) *
                ⟪LaughlinGap.pairAnn C T (e p) ψ, LaughlinGap.pairAnn C T (e q) ψ⟫_ℂ -
              ⟪C.a (u j') (LaughlinGap.pairAnn C T (e p) ψ),
                C.a (u j) (LaughlinGap.pairAnn C T (e q) ψ)⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_left]
          have hc := congrArg (fun op : F →L[ℂ] F => op (LaughlinGap.pairAnn C T (e q) ψ)) (hcar j j')
          change ⟪LaughlinGap.pairAnn C T (e p) ψ,
            (C.a (u j) * ContinuousLinearMap.adjoint (C.a (u j'))) (LaughlinGap.pairAnn C T (e q) ψ)⟫_ℂ = _
          rw [hc]
          simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.one_apply, mul_apply_eq_comp, inner_sub_right, inner_smul_right,
            ContinuousLinearMap.adjoint_inner_right]
        rw [hstep]
        ring
      simp_rw [hQi, mul_sub, Finset.sum_sub_distrib]
      rw [hE2, hE3]
      congr 1
      · -- Term 1: collapses j' = j to match hE2
        have hcoll : ∀ i j p,
            ∑ j', ∑ q, conj ((P (e p)).ofLp (i, j)) * (P (e q)).ofLp (i, j') *
              ((if j = j' then (1 : ℂ) else 0) *
                ⟪LaughlinGap.pairAnn C T (e p) ψ, LaughlinGap.pairAnn C T (e q) ψ⟫_ℂ) =
            ∑ q, conj ((P (e p)).ofLp (i, j)) * (P (e q)).ofLp (i, j) *
              ⟪LaughlinGap.pairAnn C T (e p) ψ, LaughlinGap.pairAnn C T (e q) ψ⟫_ℂ := fun i j p => by
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun q _ => by simp
          · intro j' _ hj'; refine Finset.sum_eq_zero fun q _ => by simp [Ne.symm hj']
          · simp
        simp_rw [hcoll]
        simp_rw [Finset.sum_mul]
        -- Reorder ∑ i, ∑ j, ∑ p, ∑ q → ∑ p, ∑ q, ∑ i, ∑ j
        trans ∑ p, ∑ i, ∑ j, ∑ q,
            conj ((P (e p)).ofLp (i, j)) * (P (e q)).ofLp (i, j) *
              ⟪LaughlinGap.pairAnn C T (e p) ψ, LaughlinGap.pairAnn C T (e q) ψ⟫_ℂ
        · trans ∑ i, ∑ p, ∑ j, ∑ q,
              conj ((P (e p)).ofLp (i, j)) * (P (e q)).ofLp (i, j) *
                ⟪LaughlinGap.pairAnn C T (e p) ψ, LaughlinGap.pairAnn C T (e q) ψ⟫_ℂ
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun p _ => ?_
          trans ∑ i, ∑ q, ∑ j,
              conj ((P (e p)).ofLp (i, j)) * (P (e q)).ofLp (i, j) *
                ⟪LaughlinGap.pairAnn C T (e p) ψ, LaughlinGap.pairAnn C T (e q) ψ⟫_ℂ
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
      · -- Term 2: reorder ∑ i, ∑ s, ∑ p, ∑ r, ∑ q → ∑ p, ∑ r, ∑ q, ∑ s, ∑ i
        simp_rw [Finset.sum_mul]
        -- Pull i inside to the innermost sum
        trans ∑ s, ∑ p, ∑ r, ∑ q, ∑ i,
            conj ((P (e p)).ofLp (i, s)) * (P (e q)).ofLp (i, r) *
              ⟪C.a (u r) (LaughlinGap.pairAnn C T (e p) ψ),
                C.a (u s) (LaughlinGap.pairAnn C T (e q) ψ)⟫_ℂ
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
    have hre := congrArg Complex.re hsumQ
    rw [Complex.re_sum, Complex.sub_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => (inner_self_eq_norm_sq (𝕜 := ℂ) (Q i ψ)).symm
  rw [← hQ_sq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

end CARPositivity

/-! ## Part B: Uniform Finite Reference Cover & Partition of Unity -/

/-- A uniformly bounded finite cover with Lipschitz partition of unity supported inside
reference charts `S.geom.ch (k p)` on `closedBall 0 2`. -/
structure UniformCover {A : ℝ} (S : LaughlinSurface.SurfaceModel A) (N Cχ : ℝ) where
  pts : Finset S.X
  card_le : (pts.card : ℝ) ≤ N
  k : S.X → S.geom.K
  pt_mem : ∀ p ∈ pts, p ∈ (S.geom.ch (k p)).source ∧ S.geom.ch (k p) p ∈ Metric.ball 0 1
  χ : S.X → S.X → ℝ
  χ_meas : ∀ p, Measurable (χ p)
  χ_nonneg : ∀ p x, 0 ≤ χ p x
  χ_le_one : ∀ p x, χ p x ≤ 1
  χ_sum_sq : ∀ x, ∑ p ∈ pts, χ p x ^ 2 = 1
  χ_supp : ∀ p ∈ pts, ∀ x, χ p x ≠ 0 → S.geom.dist 1 x p < 1 / (2 * √A)
  χ_lip : ∀ p ∈ pts, ∀ x y, |χ p x - χ p y| ≤ Cχ * S.geom.dist 1 x y

set_option maxHeartbeats 1200000 in
/-- Every `SurfaceModel A` admits a `UniformCover` with cardinality bound `N(A)` and Lipschitz
constant `Cχ(A)` depending ONLY on `A`. -/
theorem exists_uniform_cover (A : ℝ) :
    ∃ (N Cχ : ℝ), 0 ≤ N ∧ 0 ≤ Cχ ∧
      ∀ S : LaughlinSurface.SurfaceModel A, Nonempty (UniformCover S N Cχ) := by
  classical
  by_cases hA1 : 1 ≤ A
  swap
  · exact ⟨0, 0, le_rfl, le_rfl, fun S => absurd S.geom.A_one hA1⟩
  have hA0 : 0 < A := by linarith
  have hsA : 0 < √A := Real.sqrt_pos.2 hA0
  set r₀ : ℝ := 1 / (16 * A * √A) with hr₀_def
  have hr₀_pos : 0 < r₀ := by positivity
  set v₀ : ℝ := (1 / A) * (Real.pi * r₀ ^ 2) with hv₀_def
  have hv₀_pos : 0 < v₀ := by positivity
  set N : ℝ := A / v₀ with hN_def
  have hN_nn : 0 ≤ N := by positivity
  set Cχ : ℝ := 4 * √A + 16 * A * N with hCχ_def
  have hCχ_nn : 0 ≤ Cχ := by positivity
  refine ⟨N, Cχ, hN_nn, hCχ_nn, fun S => ?_⟩
  set r_sep : ℝ := 1 / (4 * A) with hr_sep_def
  have hr_sep_pos : 0 < r_sep := by positivity
  let Sep : Finset S.X → Prop := fun s =>
    ∀ p ∈ s, ∀ q ∈ s, p ≠ q → r_sep < S.geom.dist 1 p q
  -- Any r_sep-separated finite set has card ≤ N (by area packing!)
  have hcard_le : ∀ s : Finset S.X, Sep s → (s.card : ℝ) ≤ N := by
    intro s hs
    have hcov : ∀ p : S.X, ∃ k : S.geom.K, p ∈ (S.geom.ch k).source ∧ S.geom.ch k p ∈ Metric.ball 0 1 :=
      S.geom.cover
    choose k hk_src hk_ball using hcov
    let U : S.X → Set S.X := fun p => (S.geom.ch (k p)).symm '' Metric.ball (S.geom.ch (k p) p) r₀
    have hr₀_le1 : r₀ ≤ 1 := by
      rw [hr₀_def, div_le_one (by positivity)]
      have h1 : 1 ≤ √A := Real.one_le_sqrt.2 hA1
      nlinarith
    have hsub3 : ∀ p, Metric.ball (S.geom.ch (k p) p) r₀ ⊆ Metric.closedBall 0 3 := fun p z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := Metric.mem_ball.1 (hk_ball p)
      have h2 := Metric.mem_ball.1 hz
      rw [dist_zero_right] at h1
      rw [dist_eq_norm] at h2
      have h3 := norm_add_le (z - S.geom.ch (k p) p) (S.geom.ch (k p) p)
      rw [sub_add_cancel] at h3
      linarith
    have hU_meas : ∀ p, MeasurableSet (U p) := fun p =>
      ((S.geom.ch (k p)).isOpen_image_symm_of_subset_target Metric.isOpen_ball
        ((hsub3 p).trans (S.geom.disc (k p)))).measurableSet
    have hU_dist : ∀ p, ∀ x ∈ U p, S.geom.dist 1 x p < r_sep / 2 := by
      intro p x hx
      obtain ⟨z, hz, rfl⟩ := hx
      have h1 : S.geom.D ((S.geom.ch (k p)).symm z) p ≤ A * ‖z - S.geom.ch (k p) p‖ ^ 2 := by
        have hlip := S.geom.lip (k p) z (hsub3 p hz) (S.geom.ch (k p) p)
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hk_ball p)))
        rwa [(S.geom.ch (k p)).left_inv (hk_src p)] at hlip
      have hz' : ‖z - S.geom.ch (k p) p‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hD_lt : S.geom.D ((S.geom.ch (k p)).symm z) p < (r_sep / 2) ^ 2 := by
        have hsq : ‖z - S.geom.ch (k p) p‖ ^ 2 < r₀ ^ 2 :=
          pow_lt_pow_left₀ hz' (norm_nonneg _) two_ne_zero
        have hAr : A * r₀ ^ 2 = 1 / (256 * A ^ 2) := by
          rw [hr₀_def, div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hA0.le]
          field_simp; ring
        have hrs : (r_sep / 2) ^ 2 = 1 / (64 * A ^ 2) := by
          rw [hr_sep_def]; field_simp; ring
        have hlt : 1 / (256 * A ^ 2) < 1 / (64 * A ^ 2) :=
          one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
        calc S.geom.D ((S.geom.ch (k p)).symm z) p
            ≤ A * ‖z - S.geom.ch (k p) p‖ ^ 2 := h1
          _ < A * r₀ ^ 2 := mul_lt_mul_of_pos_left hsq hA0
          _ = 1 / (256 * A ^ 2) := hAr
          _ < 1 / (64 * A ^ 2) := hlt
          _ = (r_sep / 2) ^ 2 := hrs.symm
      rw [← sq_lt_sq₀ (S.geom.dist_nonneg zero_le_one _ _) (by positivity), S.geom.dist_sq, one_pow,
        one_mul]
      exact hD_lt
    have hdisj : (s : Set S.X).PairwiseDisjoint U := by
      intro p hp q hq hpq
      rw [Function.onFun, Set.disjoint_left]
      intro x hxp hxq
      have h1 := hU_dist p x hxp
      have h2 := hU_dist q x hxq
      have h3 := S.geom.dist_tri zero_le_one p x q
      rw [S.geom.dist_comm 1 p x] at h3
      have h4 := hs p hp q hq hpq
      linarith
    have harea_p : ∀ p, ENNReal.ofReal v₀ ≤ S.area (U p) := fun p => by
      have h1 := LaughlinSurface.ChartGeom.setLIntegral_eq S.isArea (S.geom.ch_hol (k p))
        Metric.isOpen_ball ((hsub3 p).trans (S.geom.disc (k p))) (f := fun _ => (1 : ENNReal)) measurable_const
      simp only [lintegral_const, one_mul, mul_one, Measure.restrict_apply_univ] at h1
      rw [h1]
      calc ENNReal.ofReal v₀
          = ENNReal.ofReal (1 / A) * ENNReal.ofReal (Real.pi * r₀ ^ 2) := by
            rw [hv₀_def, ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (1 / A) * volume (Metric.ball (S.geom.ch (k p) p) r₀) := by
            congr 1
            rw [Complex.volume_ball, show (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi by
              rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal],
              ← ENNReal.ofReal_pow hr₀_pos.le, ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
        _ = ∫⁻ _ in Metric.ball (S.geom.ch (k p) p) r₀, ENNReal.ofReal (1 / A) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ z in Metric.ball (S.geom.ch (k p) p) r₀, ENNReal.ofReal (S.h.dens (S.geom.ch (k p)) z) := by
            refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz => ?_
            exact ENNReal.ofReal_le_ofReal (S.geom.dens_lower (k p) z (hsub3 p hz))
    haveI : IsFiniteMeasure S.area := S.h.finite_area S.isArea
    have hsum_le : ∑ p ∈ s, ENNReal.ofReal v₀ ≤ S.area univ := by
      calc ∑ p ∈ s, ENNReal.ofReal v₀
          ≤ ∑ p ∈ s, S.area (U p) := Finset.sum_le_sum fun p _ => harea_p p
        _ = S.area (⋃ p ∈ s, U p) :=
            (MeasureTheory.measure_biUnion_finset hdisj fun p _ => hU_meas p).symm
        _ ≤ S.area univ := measure_mono (subset_univ _)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum_le
    have hreal : (s.card : ℝ) * v₀ ≤ S.area.real univ := by
      rw [Measure.real, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      rwa [ENNReal.ofReal_toReal (measure_ne_top S.area univ)]
    rw [hN_def, le_div_iff₀ hv₀_pos]
    exact hreal.trans S.geom.area
  -- Pick a maximal r_sep-separated finite set using WellFounded on ℕ (bounded above by ⌊N⌋₊)
  have hmax : ∃ pts : Finset S.X, Sep pts ∧ ∀ x : S.X, ∃ p ∈ pts, S.geom.dist 1 x p ≤ r_sep := by
    let P : ℕ → Prop := fun n => ∃ s : Finset S.X, s.card = n ∧ Sep s
    have hne : ∃ n, P n := ⟨0, ∅, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
    have hbdd : ∀ n, P n → n ≤ ⌊N⌋₊ := fun n ⟨s, hsc, hsep⟩ => by
      have h1 := hcard_le s hsep
      rw [hsc] at h1
      exact Nat.le_floor h1
    let Mset : Finset ℕ := (Finset.range (⌊N⌋₊ + 1)).filter (fun n => by classical exact P n)
    have hMne : Mset.Nonempty := by
      refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos _), ?_⟩⟩
      exact ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let n₀ := Mset.max' hMne
    have hn₀_mem : n₀ ∈ Mset := Finset.max'_mem Mset hMne
    obtain ⟨pts, hpts_card, hpts_sep⟩ := (Finset.mem_filter.1 hn₀_mem).2
    refine ⟨pts, hpts_sep, fun x => ?_⟩
    by_contra hfar
    push Not at hfar
    have hxnot : x ∉ pts := fun hx => by
      have := hfar x hx
      rw [S.geom.dist_self] at this
      linarith
    have hsep' : Sep (insert x pts) := by
      intro p hp q hq hpq
      rcases Finset.mem_insert.1 hp with rfl | hp' <;> rcases Finset.mem_insert.1 hq with rfl | hq'
      · exact absurd rfl hpq
      · exact hfar q hq'
      · rw [S.geom.dist_comm]; exact hfar p hp'
      · exact hpts_sep p hp' q hq' hpq
    have hcard' : (insert x pts).card = n₀ + 1 := by rw [Finset.card_insert_of_notMem hxnot, hpts_card]
    have hle_fl : n₀ + 1 ≤ ⌊N⌋₊ := hbdd (n₀ + 1) ⟨insert x pts, hcard', hsep'⟩
    have hmem' : n₀ + 1 ∈ Mset :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hle_fl), ⟨insert x pts, hcard', hsep'⟩⟩
    have hle_max := Finset.le_max' Mset (n₀ + 1) hmem'
    omega
  obtain ⟨pts, hpts_sep, hpts_cov⟩ := hmax
  choose k hk_src hk_ball using S.geom.cover
  let η : S.X → S.X → ℝ := fun p x => max 0 (1 / (2 * √A) - S.geom.dist 1 x p)
  let denom : S.X → ℝ := fun x => √(∑ p ∈ pts, η p x ^ 2)
  have hη_nn : ∀ p x, 0 ≤ η p x := fun _ _ => le_max_left _ _
  have hη_le : ∀ p x, η p x ≤ 1 / (2 * √A) := fun p x =>
    max_le (by positivity) (by linarith [S.geom.dist_nonneg zero_le_one x p])
  have hη_lip : ∀ p x y, |η p x - η p y| ≤ S.geom.dist 1 x y := fun p x y => by
    have h1 := abs_max_sub_max_le_abs (1 / (2 * √A) - S.geom.dist 1 x p)
      (1 / (2 * √A) - S.geom.dist 1 y p) (0 : ℝ)
    rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at h1
    have h2 : |(1 / (2 * √A) - S.geom.dist 1 x p) - (1 / (2 * √A) - S.geom.dist 1 y p)| =
        |S.geom.dist 1 y p - S.geom.dist 1 x p| := by ring_nf
    rw [h2] at h1
    refine h1.trans (abs_le.2 ⟨?_, ?_⟩)
    · have := S.geom.dist_tri zero_le_one x y p
      linarith
    · have := S.geom.dist_tri zero_le_one y x p
      rw [S.geom.dist_comm 1 y x] at this
      linarith
  have hdenom_ge : ∀ x, 1 / (4 * √A) ≤ denom x := fun x => by
    obtain ⟨p, hp, hdp⟩ := hpts_cov x
    rw [hr_sep_def] at hdp
    have h1 : 1 / (4 * √A) ≤ η p x := by
      refine le_max_of_le_right ?_
      have hA_ge : √A ≤ A := by
        refine Real.sqrt_le_iff.2 ⟨hA0.le, ?_⟩
        nlinarith
      have hinv : 1 / (4 * A) ≤ 1 / (4 * √A) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h24 : 1 / (2 * √A) = 2 * (1 / (4 * √A)) := by field_simp; ring
      linarith
    have hsq : (1 / (4 * √A)) ^ 2 ≤ ∑ q ∈ pts, η q x ^ 2 :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans
        (Finset.single_le_sum (f := fun q => η q x ^ 2) (fun _ _ => sq_nonneg _) hp)
    exact Real.le_sqrt_of_sq_le hsq
  have hdenom_pos : ∀ x, 0 < denom x := fun x => lt_of_lt_of_le (by positivity) (hdenom_ge x)
  let χ : S.X → S.X → ℝ := fun p x => if p ∈ pts then η p x / denom x else 0
  have hη_meas : ∀ p, Measurable (η p) := fun p =>
    measurable_const.max (measurable_const.sub
      ((S.geom.dist_meas 1).comp (measurable_id.prodMk measurable_const)))
  have hdenom_meas : Measurable denom :=
    (Finset.measurable_sum pts fun p _ => (hη_meas p).pow_const 2).sqrt
  refine ⟨{
    pts := pts
    card_le := hcard_le pts hpts_sep
    k := k
    pt_mem := fun p _ => ⟨hk_src p, hk_ball p⟩
    χ := χ
    χ_meas := fun p => by
      by_cases hp : p ∈ pts
      · have hfun : χ p = fun x => η p x / denom x := funext fun x => if_pos hp
        rw [hfun]; exact (hη_meas p).div hdenom_meas
      · have hfun : χ p = fun _ => 0 := funext fun x => if_neg hp
        rw [hfun]; exact measurable_const
    χ_nonneg := fun p x => by
      by_cases hp : p ∈ pts
      · simp only [χ, if_pos hp]; exact div_nonneg (hη_nn p x) (hdenom_pos x).le
      · simp [χ, hp]
    χ_le_one := fun p x => by
      by_cases hp : p ∈ pts
      · simp only [χ, if_pos hp]
        rw [div_le_one (hdenom_pos x)]
        exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun q => η q x ^ 2)
          (fun _ _ => sq_nonneg _) hp)
      · simp [χ, hp]
    χ_sum_sq := fun x => by
      have h1 : ∑ p ∈ pts, χ p x ^ 2 = ∑ p ∈ pts, (η p x / denom x) ^ 2 :=
        Finset.sum_congr rfl fun p hp => by simp [χ, hp]
      rw [h1]
      simp only [div_pow, ← Finset.sum_div, denom,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact div_self (Real.sqrt_pos.1 (hdenom_pos x)).ne'
    χ_supp := fun p hp x hne => by
      by_contra hge
      push Not at hge
      have h0 : η p x = 0 := max_eq_left (by linarith)
      exact hne (by simp [χ, hp, h0])
    χ_lip := fun p hp x y => by
      -- |η_p(x)/d(x) - η_p(y)/d(y)| ≤ |η_p(x) - η_p(y)|/d(x) + η_p(y) * |d(y) - d(x)| / (d(x) d(y))
      -- and |d(y) - d(x)| = |∑ (η_q(y)^2 - η_q(x)^2)| / (d(x) + d(y)) ≤ (pts.card / √A) * dist 1 x y / (2 / (4 √A))
      have hdx := hdenom_ge x
      have hdy := hdenom_ge y
      have hdx0 := hdenom_pos x
      have hdy0 := hdenom_pos y
      have hdiff_d : |denom y - denom x| ≤ 2 * N * S.geom.dist 1 x y := by
        have hsq : |denom y ^ 2 - denom x ^ 2| ≤ (N / √A) * S.geom.dist 1 x y := by
          have h1 : denom y ^ 2 - denom x ^ 2 = ∑ q ∈ pts, (η q y - η q x) * (η q y + η q x) := by
            simp only [denom, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun q _ => by ring
          rw [h1]
          calc |∑ q ∈ pts, (η q y - η q x) * (η q y + η q x)|
              ≤ ∑ q ∈ pts, |(η q y - η q x) * (η q y + η q x)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _q ∈ pts, (S.geom.dist 1 x y * (1 / √A)) := by
                refine Finset.sum_le_sum fun q _ => ?_
                rw [abs_mul, abs_of_nonneg (add_nonneg (hη_nn q y) (hη_nn q x))]
                refine mul_le_mul (by rw [abs_sub_comm]; exact hη_lip q x y) ?_
                  (add_nonneg (hη_nn q y) (hη_nn q x)) (S.geom.dist_nonneg zero_le_one x y)
                have hhalf : 1 / (2 * √A) + 1 / (2 * √A) = 1 / √A := by field_simp; ring
                linarith [hη_le q y, hη_le q x]
            _ = (pts.card : ℝ) * (S.geom.dist 1 x y * (1 / √A)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ N * (S.geom.dist 1 x y * (1 / √A)) :=
                mul_le_mul_of_nonneg_right (hcard_le pts hpts_sep)
                  (mul_nonneg (S.geom.dist_nonneg zero_le_one x y) (by positivity))
            _ = (N / √A) * S.geom.dist 1 x y := by ring
        have hsum_d : 1 / (2 * √A) ≤ denom y + denom x := by
          have hq : 1 / (4 * √A) + 1 / (4 * √A) = 1 / (2 * √A) := by field_simp; ring
          linarith
        have hprod : |denom y - denom x| * (denom y + denom x) = |denom y ^ 2 - denom x ^ 2| := by
          rw [← abs_of_pos (add_pos hdy0 hdx0), ← abs_mul]
          congr 1; ring
        have hmul : |denom y - denom x| * (1 / (2 * √A)) ≤ (N / √A) * S.geom.dist 1 x y := by
          calc |denom y - denom x| * (1 / (2 * √A))
              ≤ |denom y - denom x| * (denom y + denom x) :=
                mul_le_mul_of_nonneg_left hsum_d (abs_nonneg _)
            _ = |denom y ^ 2 - denom x ^ 2| := hprod
            _ ≤ (N / √A) * S.geom.dist 1 x y := hsq
        rw [mul_one_div, div_le_iff₀ (by positivity)] at hmul
        calc |denom y - denom x| ≤ (N / √A) * S.geom.dist 1 x y * (2 * √A) := hmul
          _ = 2 * N * S.geom.dist 1 x y := by field_simp [hsA.ne']
      have hdecomp : χ p x - χ p y =
          (η p x - η p y) / denom x + η p y * (denom y - denom x) / (denom x * denom y) := by
        simp only [χ, if_pos hp]; field_simp [hdx0.ne', hdy0.ne']; ring
      rw [hdecomp]
      have hd1 : (denom x)⁻¹ ≤ 4 * √A := by
        have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (4 * √A)) hdx
        simpa [one_div] using this
      have hd2 : (denom x * denom y)⁻¹ ≤ 16 * A := by
        have hprod : 1 / (16 * A) ≤ denom x * denom y := by
          have := mul_le_mul hdx hdy (by positivity) (by positivity)
          have hsq : (1 / (4 * √A)) * (1 / (4 * √A)) = 1 / (16 * A) := by
            rw [div_mul_div_comm, one_mul, show (4 * √A) * (4 * √A) = 16 * (√A * √A) by ring,
              Real.mul_self_sqrt hA0.le]
          rwa [hsq] at this
        have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (16 * A)) hprod
        simpa [one_div] using this
      have h1 : |(η p x - η p y) / denom x| ≤ 4 * √A * S.geom.dist 1 x y := by
        rw [abs_div, abs_of_pos hdx0, div_eq_mul_inv]
        calc |η p x - η p y| * (denom x)⁻¹
            ≤ S.geom.dist 1 x y * (4 * √A) :=
              mul_le_mul (hη_lip p x y) hd1 (inv_nonneg.2 hdx0.le) (S.geom.dist_nonneg zero_le_one x y)
          _ = 4 * √A * S.geom.dist 1 x y := by ring
      have h2 : |η p y * (denom y - denom x) / (denom x * denom y)| ≤
          16 * A * N * S.geom.dist 1 x y := by
        rw [abs_div, abs_mul, abs_of_nonneg (hη_nn p y), abs_of_pos (mul_pos hdx0 hdy0),
          div_eq_mul_inv]
        calc η p y * |denom y - denom x| * (denom x * denom y)⁻¹
            ≤ (1 / (2 * √A)) * (2 * N * S.geom.dist 1 x y) * (16 * A) := by
              refine mul_le_mul (mul_le_mul (hη_le p y) hdiff_d (abs_nonneg _) (by positivity))
                hd2 (inv_nonneg.2 (mul_pos hdx0 hdy0).le)
                (mul_nonneg (by positivity) (mul_nonneg (by positivity) (S.geom.dist_nonneg zero_le_one x y)))
          _ = (16 * A * N / √A) * S.geom.dist 1 x y := by field_simp [hsA.ne']
          _ ≤ 16 * A * N * S.geom.dist 1 x y := by
              have h1s : 1 ≤ √A := Real.one_le_sqrt.2 hA1
              have hdiv : 16 * A * N / √A ≤ 16 * A * N := div_le_self (by positivity) h1s
              exact mul_le_mul_of_nonneg_right hdiv (S.geom.dist_nonneg zero_le_one x y)
      calc |(η p x - η p y) / denom x + η p y * (denom y - denom x) / (denom x * denom y)|
          ≤ |(η p x - η p y) / denom x| +
              |η p y * (denom y - denom x) / (denom x * denom y)| := abs_add_le _ _
        _ ≤ 4 * √A * S.geom.dist 1 x y + 16 * A * N * S.geom.dist 1 x y := add_le_add h1 h2
        _ = Cχ * S.geom.dist 1 x y := by rw [hCχ_def]; ring }⟩

/-! ## Part C: Chart Orientation `chartDir`, Coupling Kernel `phiKer`, and Uniform Constancy -/

/-- Signed rotation weight `k - 1`: `conj w` for `k = 0`, and `w ^ (k - 1)` for `k ≥ 1`. -/
def rotPow (k : ℕ) (w : ℂ) : ℂ :=
  if k = 0 then conj w else w ^ (k - 1)

lemma norm_rotPow (k : ℕ) {w : ℂ} (hw : ‖w‖ = 1) : ‖rotPow k w‖ = 1 := by
  unfold rotPow
  split_ifs
  · rw [RCLike.norm_conj, hw]
  · rw [norm_pow, hw, one_pow]

lemma rotPow_mul (k : ℕ) (a b : ℂ) : rotPow k (a * b) = rotPow k a * rotPow k b := by
  unfold rotPow
  split_ifs
  · exact map_mul _ a b
  · exact mul_pow a b (k - 1)

lemma rotPow_conj (k : ℕ) (w : ℂ) : rotPow k (conj w) = conj (rotPow k w) := by
  unfold rotPow
  split_ifs
  · rfl
  · exact (map_pow _ w (k - 1)).symm

lemma conj_rotPow_mul_conj_pow (k : ℕ) {r : ℂ} (hr : ‖r‖ = 1) :
    conj (rotPow k (conj r)) * conj r ^ k = conj r := by
  have hrr : r * conj r = 1 := by rw [mul_comm, Complex.conj_mul', hr]; simp
  cases k with
  | zero =>
    simp [rotPow]
  | succ m =>
    simp only [rotPow, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_pow, Complex.conj_conj,
      pow_succ]
    calc r ^ m * (conj r ^ m * conj r)
        = (r * conj r) ^ m * conj r := by rw [mul_pow]; ring
      _ = conj r := by rw [hrr, one_pow, one_mul]

lemma rotPow_mul_pow (k : ℕ) {r : ℂ} (hr : ‖r‖ = 1) :
    rotPow k (conj r) * r ^ k = r := by
  have h := congrArg conj (conj_rotPow_mul_conj_pow k hr)
  simpa only [map_mul, map_pow, Complex.conj_conj] using h

lemma norm_rotPow_sub_le (k : ℕ) {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ = 1) (h₂ : ‖w₂‖ = 1) :
    ‖rotPow k w₁ - rotPow k w₂‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖w₁ - w₂‖ := by
  cases k with
  | zero =>
    simp only [rotPow, ↓reduceIte, zero_add, Nat.cast_one, one_mul, ← map_sub, RCLike.norm_conj]
    exact le_rfl
  | succ m =>
    simp only [rotPow, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : ∀ n : ℕ, ‖w₁ ^ n - w₂ ^ n‖ ≤ (n : ℝ) * ‖w₁ - w₂‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : w₁ ^ (n + 1) - w₂ ^ (n + 1) = w₁ * (w₁ ^ n - w₂ ^ n) + (w₁ - w₂) * w₂ ^ n := by
          rw [pow_succ', pow_succ']; ring
        rw [e]
        calc ‖w₁ * (w₁ ^ n - w₂ ^ n) + (w₁ - w₂) * w₂ ^ n‖
            ≤ ‖w₁ * (w₁ ^ n - w₂ ^ n)‖ + ‖(w₁ - w₂) * w₂ ^ n‖ := norm_add_le _ _
          _ = ‖w₁ ^ n - w₂ ^ n‖ + ‖w₁ - w₂‖ := by rw [norm_mul, norm_mul, norm_pow, h₁, h₂, one_pow, one_mul, mul_one]
          _ ≤ (n : ℝ) * ‖w₁ - w₂‖ + ‖w₁ - w₂‖ := add_le_add ih le_rfl
          _ = ((n + 1 : ℕ) : ℝ) * ‖w₁ - w₂‖ := by push_cast; ring
    exact (hpow m).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ m + 1 + 1 by omega)) (norm_nonneg _))

open Classical in
/-- Unit direction of chart `c` relative to the jet frame `D.Q (D.κ x)` at `x`. -/
def chartDir {A : ℝ} (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) (c : OpenPartialHomeomorph S.X ℂ) (x : S.X) : ℂ :=
  if x ∈ c.source then
    let d := deriv (fun w => c ((D.Q (D.κ x)).c.symm w)) ((D.Q (D.κ x)).c x)
    if d = 0 then 1 else d / (‖d‖ : ℂ)
  else 1

lemma norm_chartDir {A : ℝ} (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) (c : OpenPartialHomeomorph S.X ℂ) (x : S.X) :
    ‖chartDir S D c x‖ = 1 := by
  unfold chartDir
  by_cases hx : x ∈ c.source
  · simp only [if_pos hx]
    set d := deriv (fun w => c ((D.Q (D.κ x)).c.symm w)) ((D.Q (D.κ x)).c x)
    by_cases hd : d = 0
    · simp [hd]
    · simp only [if_neg hd, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hd)]
  · simp [hx]

lemma chartDir_eq {A : ℝ} (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (hR : 1 ≤ R)
    (D : LaughlinSurface.JetData S R δ) {c : OpenPartialHomeomorph S.X ℂ}
    (hc : LaughlinSurface.HolChart c) {x : S.X} (hx : x ∈ c.source) :
    chartDir S D c x =
      deriv (fun w => c ((D.Q (D.κ x)).c.symm w)) ((D.Q (D.κ x)).c x) /
        (‖deriv (fun w => c ((D.Q (D.κ x)).c.symm w)) ((D.Q (D.κ x)).c x)‖ : ℂ) := by
  have hxQ : x ∈ (D.Q (D.κ x)).c.source := by
    have hmem := (D.Q (D.κ x)).pt_mem (D.ζ_lt_R hR x)
    rwa [D.pt_eq x] at hmem
  have hne := LaughlinSurface.deriv_trans_ne_zero (D.Q (D.κ x)).c_hol hc hxQ hx
  simp only [chartDir, if_pos hx, if_neg hne]

lemma measurable_chartDir {A : ℝ} (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (hR : 1 ≤ R)
    (D : LaughlinSurface.JetData S R δ) {c : OpenPartialHomeomorph S.X ℂ}
    (hc : LaughlinSurface.HolChart c) : Measurable (chartDir S D c) := by
  classical
  refine LaughlinSurface.JetAux.measurable_pieces D.κ_meas
    (fun j x => if x ∈ (D.Q j).c.source ∩ c.source then
      let d := deriv (fun w => c ((D.Q j).c.symm w)) ((D.Q j).c x)
      if d = 0 then (1 : ℂ) else d / (‖d‖ : ℂ)
    else 1) (fun j => ?_) fun x => ?_
  · let U : Set S.X := (D.Q j).c.source ∩ c.source
    have hUo : IsOpen U := (D.Q j).c.open_source.inter c.open_source
    have hcont : ContinuousOn (fun x => deriv (fun w => c ((D.Q j).c.symm w)) ((D.Q j).c x)) U := by
      have hd : DifferentiableOn ℂ (fun w => c ((D.Q j).c.symm w)) ((D.Q j).c.symm.trans c).source :=
        LaughlinSurface.trans_hol (D.Q j).c_hol hc
      have hderiv_cont : ContinuousOn (deriv fun w => c ((D.Q j).c.symm w))
          ((D.Q j).c.symm.trans c).source :=
        (hd.deriv ((D.Q j).c.symm.trans c).open_source).continuousOn
      exact hderiv_cont.comp ((D.Q j).c.continuousOn.mono inter_subset_left) fun x hx =>
        LaughlinSurface.mem_trans_source hx.1 hx.2
    have hmeas_d : Measurable (U.piecewise (fun x => deriv (fun w => c ((D.Q j).c.symm w)) ((D.Q j).c x))
        (fun _ => (0 : ℂ))) :=
      hcont.measurable_piecewise continuousOn_const hUo.measurableSet
    have hfn : (fun x => if x ∈ U then
        let d := deriv (fun w => c ((D.Q j).c.symm w)) ((D.Q j).c x)
        if d = 0 then (1 : ℂ) else d / (‖d‖ : ℂ)
      else 1) =
      (fun d : ℂ => if d = 0 then (1 : ℂ) else d / (‖d‖ : ℂ)) ∘
        U.piecewise (fun x => deriv (fun w => c ((D.Q j).c.symm w)) ((D.Q j).c x)) (fun _ => 0) := by
      funext x
      simp only [Function.comp_apply, Set.piecewise]
      split_ifs <;> simp_all
    rw [hfn]
    have hunit_meas : Measurable (fun d : ℂ => if d = 0 then (1 : ℂ) else d / (‖d‖ : ℂ)) :=
      Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
        (measurable_id.div (Complex.measurable_ofReal.comp continuous_norm.measurable))
    exact hunit_meas.comp hmeas_d
  · have hxQ : x ∈ (D.Q (D.κ x)).c.source := by
      have hmem := (D.Q (D.κ x)).pt_mem (D.ζ_lt_R hR x)
      rwa [D.pt_eq x] at hmem
    unfold chartDir
    by_cases hxc : x ∈ c.source
    · simp [hxc, hxQ]
    · simp [hxc]

/-- Chart-coupling kernel `Φ_k(x, y) = ∑_{p ∈ cov.pts} χ_p(x) χ_p(y) conj(rotPow k (θ_p x)) rotPow k (θ_p y)`. -/
def phiKer {A : ℝ} (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) {N Cχ : ℝ} (cov : UniformCover S N Cχ)
    (k : ℕ) (x y : S.X) : ℂ :=
  ∑ p ∈ cov.pts, ((cov.χ p x * cov.χ p y : ℝ) : ℂ) *
    conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) x)) *
    rotPow k (chartDir S D (S.geom.ch (cov.k p)) y)

lemma norm_phiKer_le_one {A : ℝ} (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) {N Cχ : ℝ} (cov : UniformCover S N Cχ)
    (k : ℕ) (x y : S.X) : ‖phiKer S D cov k x y‖ ≤ 1 := by
  unfold phiKer
  have h1 : ‖∑ p ∈ cov.pts, ((cov.χ p x * cov.χ p y : ℝ) : ℂ) *
      conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) x)) *
      rotPow k (chartDir S D (S.geom.ch (cov.k p)) y)‖ ≤
      ∑ p ∈ cov.pts, cov.χ p x * cov.χ p y := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj,
      norm_rotPow k (norm_chartDir S D _ x), norm_rotPow k (norm_chartDir S D _ y),
      mul_one, mul_one, Real.norm_of_nonneg (mul_nonneg (cov.χ_nonneg p x) (cov.χ_nonneg p y))]
  refine h1.trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq cov.pts (fun p => cov.χ p x) (fun p => cov.χ p y)
  rw [cov.χ_sum_sq x, cov.χ_sum_sq y, one_mul] at hcs
  have hnn : 0 ≤ ∑ p ∈ cov.pts, cov.χ p x * cov.χ p y :=
    Finset.sum_nonneg fun p _ => mul_nonneg (cov.χ_nonneg p x) (cov.χ_nonneg p y)
  nlinarith

lemma measurable_phiKer {A : ℝ} (S : LaughlinSurface.SurfaceModel A) {R δ : ℝ} (hR : 1 ≤ R)
    (D : LaughlinSurface.JetData S R δ) {N Cχ : ℝ} (cov : UniformCover S N Cχ) (k : ℕ) :
    Measurable fun q : Fin 2 → S.X => phiKer S D cov k (q 0) (q 1) := by
  unfold phiKer
  refine Finset.measurable_sum cov.pts fun p _ => ?_
  have hχ0 : Measurable fun q : Fin 2 → S.X => (cov.χ p (q 0) : ℂ) :=
    Complex.measurable_ofReal.comp ((cov.χ_meas p).comp (measurable_pi_apply 0))
  have hχ1 : Measurable fun q : Fin 2 → S.X => (cov.χ p (q 1) : ℂ) :=
    Complex.measurable_ofReal.comp ((cov.χ_meas p).comp (measurable_pi_apply 1))
  have hrot_m : Measurable (rotPow k) := by
    unfold rotPow
    split_ifs
    · exact Complex.continuous_conj.measurable
    · exact (continuous_pow (k - 1)).measurable
  have hθ0 : Measurable fun q : Fin 2 → S.X =>
      conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) (q 0))) :=
    Complex.continuous_conj.measurable.comp
      (hrot_m.comp ((measurable_chartDir S hR D (S.geom.ch_hol (cov.k p))).comp (measurable_pi_apply 0)))
  have hθ1 : Measurable fun q : Fin 2 → S.X =>
      rotPow k (chartDir S D (S.geom.ch (cov.k p)) (q 1)) :=
    hrot_m.comp ((measurable_chartDir S hR D (S.geom.ch_hol (cov.k p))).comp (measurable_pi_apply 1))
  have heq : (fun q : Fin 2 → S.X => ((cov.χ p (q 0) * cov.χ p (q 1) : ℝ) : ℂ) *
      conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) (q 0))) *
      rotPow k (chartDir S D (S.geom.ch (cov.k p)) (q 1))) =
      fun q : Fin 2 → S.X => ((cov.χ p (q 0) : ℂ) * (cov.χ p (q 1) : ℂ)) *
        conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) (q 0))) *
        rotPow k (chartDir S D (S.geom.ch (cov.k p)) (q 1)) := by
    funext q; push_cast; rfl
  rw [heq]
  exact ((hχ0.mul hχ1).mul hθ0).mul hθ1

set_option maxHeartbeats 400000 in
/-- **Uniform constancy of `chartDir * P.rot` on bounded physical balls** via `S.h.change`,
`S.geom.dens_lip`, and `HolLine.near_const`. -/
lemma physFrame_chartDir_near_const (A : ℝ) {R₀ η : ℝ} (hR₀ : 1 ≤ R₀) (hη : 0 < η) :
    ∃ (L_min δ_max : ℝ), 1 ≤ L_min ∧ 0 < δ_max ∧
      ∀ (S : LaughlinSurface.SurfaceModel A), L_min ≤ S.L →
      ∀ (R δ : ℝ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 4), 2 * R₀ + 1 ≤ R → δ ≤ δ_max →
      ∀ (D : LaughlinSurface.JetData S R δ) (o : S.X)
        (P : LaughlinSurface.HolLine.PhysFrame S.w S.h S.L 1 R δ o)
        (p : S.X) (α : S.geom.K),
        p ∈ (S.geom.ch α).source → S.geom.ch α p ∈ Metric.ball 0 1 →
        (∃ z₀ : ℂ, ‖z₀‖ < R₀ ∧ S.geom.dist 1 (P.pt z₀) p < 1 / (2 * √A)) →
        ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < R₀ →
          ‖chartDir S D (S.geom.ch α) (P.pt z) *
            P.rot (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z)) - ω‖ ≤ η := by
  by_cases hA1 : 1 ≤ A
  swap
  · exact ⟨1, 1, le_rfl, one_pos, fun S => absurd S.geom.A_one hA1⟩
  have hA0 : 0 < A := by linarith
  have hsA : 0 < √A := Real.sqrt_pos.2 hA0
  obtain ⟨Cd, hCd0, hCd⟩ := LaughlinSurface.dist_pt_le A
  obtain ⟨δ_nc, hδ_nc, H_nc⟩ := LaughlinSurface.HolLine.near_const (ρ := R₀) (ε := min (η / 2) (1 / 2))
    (by linarith) (lt_min (half_pos hη) (by norm_num))
  -- Need 1 + δ_nc to dominate (P.r ζ / P.r 0) * √(dens 0 / dens ζ)
  set δ₁ : ℝ := min (1 / 8) (δ_nc / 8) with hδ₁_def
  have hδ₁ : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  set L_min : ℝ := max 1 (max (16 * √A * Cd * R₀) (16 * A ^ 2 * √A * R₀ / δ₁)) with hL_def
  refine ⟨L_min, δ₁, le_max_left _ _, hδ₁, fun S hL R δ hR hδ hR_big hδ_le D o P p α hp_src hp_ball hclose => ?_⟩
  have hL1 : 1 ≤ S.L := (le_max_left _ _).trans hL
  have hL0 : 0 < S.L := by linarith
  have hL_dist : 16 * √A * Cd * R₀ ≤ S.L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL_lip : 16 * A ^ 2 * √A * R₀ / δ₁ ≤ S.L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨z₀, hz₀, hdist_z₀⟩ := hclose
  set c := S.geom.ch α with hc_def
  have hhc : LaughlinSurface.HolChart c := S.geom.ch_hol α
  -- Every ζ with ‖ζ‖ < 2 * R₀ lies in c.source with c (P.pt ζ) ∈ closedBall 0 2!
  have hmem_c : ∀ ζ : ℂ, ‖ζ‖ < 2 * R₀ →
      P.pt ζ ∈ c.source ∧ c (P.pt ζ) ∈ Metric.closedBall 0 2 := by
    intro ζ hζ
    have hζR : ‖ζ‖ < R := by linarith
    have hz₀R : ‖z₀‖ < R := by linarith
    have hd_step : ∀ a b : ℂ, ‖a‖ < R → ‖b‖ < R →
        S.geom.dist 1 (P.pt a) (P.pt b) ≤ Cd * ‖a - b‖ / S.L := fun a b ha hb => by
      have h1 := hCd S.X S.h S.area S.geom S.L hL0 S.E S.w 1 R δ o P (by linarith) a b ha hb
      have h2 : S.geom.dist S.L (P.pt a) (P.pt b) = S.L * S.geom.dist 1 (P.pt a) (P.pt b) := by
        simp only [LaughlinSurface.BoundedGeom.dist_eq_norm_Φ, one_mul]
      rw [h2] at h1
      rw [le_div_iff₀ hL0, mul_comm]
      exact h1
    have hnorm_sub : ‖ζ - z₀‖ ≤ 3 * R₀ := by
      calc ‖ζ - z₀‖ ≤ ‖ζ‖ + ‖z₀‖ := norm_sub_le _ _
        _ ≤ 2 * R₀ + R₀ := by linarith
        _ = 3 * R₀ := by ring
    have hstep1 : S.geom.dist 1 (P.pt ζ) (P.pt z₀) ≤ 1 / (4 * √A) := by
      have h1 := hd_step ζ z₀ hζR hz₀R
      have h2 : Cd * ‖ζ - z₀‖ ≤ Cd * (3 * R₀) := mul_le_mul_of_nonneg_left hnorm_sub hCd0.le
      have h3 : Cd * (3 * R₀) / S.L ≤ 1 / (4 * √A) := by
        rw [div_le_div_iff₀ hL0 (by positivity)]
        nlinarith
      exact h1.trans ((div_le_div_of_nonneg_right h2 hL0.le).trans h3)
    have hdist_p : S.geom.dist 1 (P.pt ζ) p < 3 / (4 * √A) := by
      have htri := S.geom.dist_tri zero_le_one (P.pt ζ) (P.pt z₀) p
      have hadd : 1 / (4 * √A) + 1 / (2 * √A) = 3 / (4 * √A) := by field_simp; ring
      linarith
    have hD_p : S.geom.D p (P.pt ζ) ≤ 1 / A := by
      have h1 : S.geom.dist 1 p (P.pt ζ) ≤ 3 / (4 * √A) := by
        rw [S.geom.dist_comm]; exact hdist_p.le
      have h2 := pow_le_pow_left₀ (S.geom.dist_nonneg zero_le_one _ _) h1 2
      rw [S.geom.dist_sq, one_pow, one_mul, div_pow, mul_pow, Real.sq_sqrt hA0.le] at h2
      refine h2.trans ?_
      rw [div_le_div_iff₀ (by positivity) hA0]
      linarith
    obtain ⟨hsrc, hball, _⟩ := S.geom.near α p hp_src (Metric.ball_subset_closedBall hp_ball) (P.pt ζ) hD_p
    exact ⟨hsrc, hball⟩
  -- Define ψ(ζ) := c (P.pt ζ) on ball 0 (2 * R₀), compute its derivative and modulus via S.h.change
  let ψ : ℂ → ℂ := fun ζ => c (P.pt ζ)
  have hψ_deriv : ∀ ζ ∈ Metric.ball (0 : ℂ) (2 * R₀),
      HasDerivAt ψ (deriv (fun w => c (P.c.symm w)) (P.c (P.pt ζ)) / P.lam) ζ ∧
      ‖deriv ψ ζ‖ ^ 2 = 2 * P.r ζ ^ 2 / (S.L ^ 2 * S.h.dens c (ψ ζ)) := by
    intro ζ hζ
    have hζ' : ‖ζ‖ < 2 * R₀ := mem_ball_zero_iff.1 hζ
    have hζR : ‖ζ‖ < R := by linarith
    have hP_mem := P.pt_mem hζR
    have hc_mem := (hmem_c ζ hζ').1
    set D_c := deriv (fun w => c (P.c.symm w)) (P.c (P.pt ζ)) with hDc_def
    have h1 : HasDerivAt (fun w => c (P.c.symm w)) D_c (P.c o + ζ / P.lam) := by
      rw [hDc_def, ← P.c_pt hζR]
      exact (LaughlinSurface.trans_analyticAt P.c_hol hhc hP_mem hc_mem).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun ξ : ℂ => P.c o + ξ / P.lam) (1 / P.lam) ζ :=
      ((hasDerivAt_id ζ).div_const _).const_add _
    have h3 : HasDerivAt ψ (D_c * (1 / P.lam)) ζ :=
      HasDerivAt.comp (h := fun ξ : ℂ => P.c o + ξ / P.lam) (h₂ := fun w => c (P.c.symm w)) ζ h1 h2
    have h3' : HasDerivAt ψ (D_c / P.lam) ζ := by rwa [← div_eq_mul_one_div] at h3
    refine ⟨h3', ?_⟩
    rw [h3'.deriv]
    have hch := S.h.change P.c c P.c_hol hhc (P.pt ζ) ⟨hP_mem, hc_mem⟩
    have hd_pos : 0 < S.h.dens c (ψ ζ) := S.h.pos c hhc _ (c.map_source hc_mem)
    have hP0_pos : 0 < S.h.dens P.c (P.c o) := P.dens_pos
    have hPl_pos : 0 < P.lam := P.lam_pos
    have hr_sq := P.r_sq hζR
    rw [← P.c_pt hζR, hch, ← hDc_def] at hr_sq
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hPl_pos.le, P.lam_sq, hr_sq]
    change _ = 2 * (S.h.dens c (ψ ζ) * ‖D_c‖ ^ 2 / S.h.dens P.c (P.c o)) / (S.L ^ 2 * S.h.dens c (ψ ζ))
    have hL2_ne : S.L ^ 2 ≠ 0 := S.L_pos.ne'
    field_simp [hd_pos.ne', hP0_pos.ne', hL2_ne]
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 (2 * R₀)) := fun ζ hζ =>
    (hψ_deriv ζ hζ).1.differentiableAt.differentiableWithinAt
  have hψ_norm_le : ∀ ζ ∈ Metric.ball (0 : ℂ) (2 * R₀), ‖deriv ψ ζ‖ ≤ 4 * √A / S.L := by
    intro ζ hζ
    have hζ' : ‖ζ‖ < 2 * R₀ := mem_ball_zero_iff.1 hζ
    have hζR : ‖ζ‖ < R := by linarith
    have hsq := (hψ_deriv ζ hζ).2
    have hr_le : P.r ζ ≤ 2 := by
      have := (abs_le.1 (P.r_near hζR)).2; linarith
    have hr_nn : 0 ≤ P.r ζ := P.r_nonneg ζ
    have hdens_ge : 1 / A ≤ S.h.dens c (ψ ζ) :=
      S.geom.dens_lower α (ψ ζ) (Metric.closedBall_subset_closedBall (by norm_num) (hmem_c ζ hζ').2)
    have hdens_pos : 0 < S.h.dens c (ψ ζ) := lt_of_lt_of_le (by positivity) hdens_ge
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsq, div_pow, mul_pow, Real.sq_sqrt hA0.le]
    have h1 : 2 * P.r ζ ^ 2 ≤ 8 := by nlinarith
    have h2 : S.L ^ 2 * (1 / A) ≤ S.L ^ 2 * S.h.dens c (ψ ζ) :=
      mul_le_mul_of_nonneg_left hdens_ge S.L_pos.le
    calc 2 * P.r ζ ^ 2 / (S.L ^ 2 * S.h.dens c (ψ ζ))
        ≤ 8 / (S.L ^ 2 * (1 / A)) := div_le_div₀ (by norm_num) h1 (by positivity) h2
      _ = 8 * A / S.L ^ 2 := by field_simp [S.L_pos.ne', hA0.ne']
      _ ≤ 16 * A / S.L ^ 2 := by gcongr; norm_num
      _ = 4 ^ 2 * A / S.L ^ 2 := by norm_num
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * R₀) := Metric.mem_ball_self (by linarith)
  have hψ_mv : ∀ ζ ∈ Metric.ball (0 : ℂ) (2 * R₀), ‖ψ ζ - ψ 0‖ ≤ 8 * √A * R₀ / S.L := fun ζ hζ => by
    have hmv := (convex_ball (0 : ℂ) (2 * R₀)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun ξ hξ => (hψ_deriv ξ hξ).1.differentiableAt) hψ_norm_le h0_mem hζ
    have hζ' : ‖ζ‖ ≤ 2 * R₀ := (mem_ball_zero_iff.1 hζ).le
    rw [sub_zero] at hmv
    calc ‖ψ ζ - ψ 0‖ ≤ 4 * √A / S.L * ‖ζ‖ := hmv
      _ ≤ 4 * √A / S.L * (2 * R₀) := mul_le_mul_of_nonneg_left hζ' (by positivity)
      _ = 8 * √A * R₀ / S.L := by ring
  -- Bound ‖deriv ψ 0‖ > 0 and define G(ζ) := deriv ψ ζ / ‖deriv ψ 0‖
  have hd0_pos : 0 < ‖deriv ψ 0‖ := by
    have hsq := (hψ_deriv 0 h0_mem).2
    have hr0 : 0 < P.r 0 := by
      have h0R : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; linarith
      linarith [(abs_le.1 (P.r_near h0R)).1]
    have hdens0 : 0 < S.h.dens c (ψ 0) := S.h.pos c hhc _ (c.map_source (hmem_c 0 (by simp; linarith)).1)
    have hpos_sq : 0 < ‖deriv ψ 0‖ ^ 2 := by rw [hsq]; positivity
    exact norm_pos_iff.2 fun h0 => by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hpos_sq
      exact lt_irrefl 0 hpos_sq
  let G : ℂ → ℂ := fun ζ => deriv ψ ζ / (‖deriv ψ 0‖ : ℂ)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 (2 * R₀)) :=
    (hψ_diff.deriv Metric.isOpen_ball).div_const _
  have hG0_norm : ‖G 0‖ = 1 := by
    simp only [G, norm_div, Complex.norm_real, norm_norm, div_self hd0_pos.ne']
  have hG_bound : ∀ ζ ∈ Metric.ball (0 : ℂ) (2 * R₀), ‖G ζ‖ ≤ 1 + δ_nc := by
    intro ζ hζ
    have hζ' : ‖ζ‖ < 2 * R₀ := mem_ball_zero_iff.1 hζ
    have hζR : ‖ζ‖ < R := by linarith
    have h0R : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; linarith
    have hsqζ := (hψ_deriv ζ hζ).2
    have hsq0 := (hψ_deriv 0 h0_mem).2
    have hdensζ_ge : 1 / A ≤ S.h.dens c (ψ ζ) :=
      S.geom.dens_lower α (ψ ζ) (Metric.closedBall_subset_closedBall (by norm_num) (hmem_c ζ hζ').2)
    have hdensζ_pos : 0 < S.h.dens c (ψ ζ) := lt_of_lt_of_le (by positivity) hdensζ_ge
    have hdens0_pos : 0 < S.h.dens c (ψ 0) :=
      lt_of_lt_of_le (by positivity) (S.geom.dens_lower α (ψ 0)
        (Metric.closedBall_subset_closedBall (by norm_num) (hmem_c 0 (by simp; linarith)).2))
    have hlip := S.geom.dens_lip α (ψ 0)
      (Metric.closedBall_subset_closedBall (by norm_num) (hmem_c 0 (by simp; linarith)).2)
      (ψ ζ) (Metric.closedBall_subset_closedBall (by norm_num) (hmem_c ζ hζ').2)
    have hdens_diff : S.h.dens c (ψ 0) - S.h.dens c (ψ ζ) ≤ 8 * A * √A * R₀ / S.L := by
      have h1 := (abs_le.1 hlip).2
      rw [norm_sub_rev] at h1
      have h2 := mul_le_mul_of_nonneg_left (hψ_mv ζ hζ) hA0.le
      calc S.h.dens c (ψ 0) - S.h.dens c (ψ ζ) ≤ A * ‖ψ ζ - ψ 0‖ := h1
        _ ≤ A * (8 * √A * R₀ / S.L) := h2
        _ = 8 * A * √A * R₀ / S.L := by ring
    have hCd_ok : 8 * A ^ 2 * √A * R₀ / S.L ≤ δ₁ := by
      rw [div_le_iff₀ hL0]
      have h2 := (div_le_iff₀ hδ₁).1 hL_lip
      nlinarith
    have hdens_ratio : S.h.dens c (ψ 0) / S.h.dens c (ψ ζ) ≤ 1 + δ₁ := by
      rw [div_le_iff₀ hdensζ_pos]
      have h1 : 8 * A * √A * R₀ / S.L ≤ δ₁ * (1 / A) := by
        rw [div_le_iff₀ hL0, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hA0]
        have h2 := (div_le_iff₀ hL0).1 hCd_ok
        nlinarith
      have h2 : δ₁ * (1 / A) ≤ δ₁ * S.h.dens c (ψ ζ) := mul_le_mul_of_nonneg_left hdensζ_ge hδ₁.le
      linarith
    have hr_ratio : P.r ζ / P.r 0 ≤ 1 + 3 * δ₁ := by
      have h1 := (abs_le.1 (P.r_near hζR)).2
      have h2 := (abs_le.1 (P.r_near h0R)).1
      have hδ1_8 : δ₁ ≤ 1 / 8 := min_le_left _ _
      have hr0_pos : 0 < P.r 0 := by linarith
      rw [div_le_iff₀ hr0_pos]
      nlinarith
    have hG_sq : ‖G ζ‖ ^ 2 = (P.r ζ / P.r 0) ^ 2 * (S.h.dens c (ψ 0) / S.h.dens c (ψ ζ)) := by
      simp only [G, norm_div, Complex.norm_real, norm_norm, div_pow, hsqζ, hsq0]
      have hL2_ne : S.L ^ 2 ≠ 0 := S.L_pos.ne'
      have hr0_ne : P.r 0 ≠ 0 := by
        have := (abs_le.1 (P.r_near h0R)).1
        have : δ₁ ≤ 1 / 8 := min_le_left _ _
        linarith
      field_simp [hdensζ_pos.ne', hdens0_pos.ne', hL2_ne, hr0_ne]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hG_sq]
    have hδ1_le : δ₁ ≤ δ_nc / 8 := min_le_right _ _
    have hδ1_8 : δ₁ ≤ 1 / 8 := min_le_left _ _
    have hrr_nn : 0 ≤ P.r ζ / P.r 0 := div_nonneg (P.r_nonneg ζ) (P.r_nonneg 0)
    have h1 : (P.r ζ / P.r 0) ^ 2 * (S.h.dens c (ψ 0) / S.h.dens c (ψ ζ)) ≤
        (1 + 3 * δ₁) ^ 2 * (1 + δ₁) :=
      mul_le_mul (pow_le_pow_left₀ hrr_nn hr_ratio 2) hdens_ratio (by positivity) (by positivity)
    have h2 : (1 + 3 * δ₁) ^ 2 * (1 + δ₁) ≤ (1 + 8 * δ₁) ^ 2 := by
      have hsub : (1 + 8 * δ₁) ^ 2 - (1 + 3 * δ₁) ^ 2 * (1 + δ₁) =
          δ₁ * (9 + 49 * δ₁ - 9 * δ₁ ^ 2) := by ring
      have hpos : 0 ≤ 9 + 49 * δ₁ - 9 * δ₁ ^ 2 := by nlinarith only [hδ₁, hδ1_8]
      have hmul : 0 ≤ δ₁ * (9 + 49 * δ₁ - 9 * δ₁ ^ 2) := mul_nonneg hδ₁.le hpos
      linarith only [hsub, hmul]
    have h3 : (1 + 8 * δ₁) ^ 2 ≤ (1 + δ_nc) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact h1.trans (h2.trans h3)
  have hnc := H_nc G hG_diff hG_bound (by rw [hG0_norm]; linarith)
  set ω : ℂ := G 0 / (‖G 0‖ : ℂ) with hω_def
  have hω_norm : ‖ω‖ = 1 := by simp [hω_def, hG0_norm]
  refine ⟨ω, hω_norm, fun z hz => ?_⟩
  have hGz_close : ‖G z - ω‖ ≤ min (η / 2) (1 / 2) :=
    hnc z (mem_closedBall_zero_iff.2 hz.le)
  have hGz_half : ‖G z - ω‖ ≤ η / 2 := hGz_close.trans (min_le_left _ _)
  have hGz_pos : 0 < ‖G z‖ := by
    have h1 := norm_sub_norm_le ω (G z)
    rw [norm_sub_rev, hω_norm] at h1
    have h2 : ‖G z - ω‖ ≤ 1 / 2 := hGz_close.trans (min_le_right _ _)
    linarith
  have hunit_close : ‖G z / (‖G z‖ : ℂ) - ω‖ ≤ η := by
    have h1 : ‖G z / (‖G z‖ : ℂ) - G z‖ = |1 - ‖G z‖| := by
      generalize G z = g at hGz_pos ⊢
      have heq : g / (‖g‖ : ℂ) - g = ((1 - ‖g‖ : ℝ) : ℂ) * (g / (‖g‖ : ℂ)) := by
        have hne : ((‖g‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hGz_pos.ne'
        push_cast; field_simp [hne]
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real,
        norm_norm, div_self hGz_pos.ne', mul_one]
    have h2 : |1 - ‖G z‖| ≤ η / 2 := by
      rw [← hω_norm]
      exact (abs_norm_sub_norm_le ω (G z)).trans (by rw [norm_sub_rev]; exact hGz_half)
    calc ‖G z / (‖G z‖ : ℂ) - ω‖
        = ‖(G z / (‖G z‖ : ℂ) - G z) + (G z - ω)‖ := by ring_nf
      _ ≤ ‖G z / (‖G z‖ : ℂ) - G z‖ + ‖G z - ω‖ := norm_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add (by rw [h1]; exact h2) hGz_half
      _ = η := by ring
  -- Identify G z / ‖G z‖ = chartDir S D c (P.pt z) * P.rot Q z ζ' via deriv_trans_trans!
  have hident : chartDir S D c (P.pt z) *
      P.rot (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z)) = G z / (‖G z‖ : ℂ) := by
    set Q := D.Q (D.κ (P.pt z))
    set ζ' := D.ζ (P.pt z)
    have hz2 : z ∈ Metric.ball (0 : ℂ) (2 * R₀) := mem_ball_zero_iff.2 (by linarith)
    have hzR : ‖z‖ < R := by linarith
    have hζ'R : ‖ζ'‖ < R := D.ζ_lt_R hR (P.pt z)
    have hP_mem := P.pt_mem hzR
    have hc_mem := (hmem_c z (by linarith)).1
    have hQ_mem : P.pt z ∈ Q.c.source := by
      have h := Q.pt_mem hζ'R
      rwa [D.pt_eq (P.pt z)] at h
    have htrans_eq : P.trans Q z = ζ' := by
      have h := Q.coord_pt hζ'R
      rwa [D.pt_eq (P.pt z)] at h
    obtain ⟨-, hd_tr, hn_tr⟩ := P.trans_deriv Q S.L_pos hzR hQ_mem (htrans_eq ▸ hζ'R)
    have hchain := LaughlinSurface.deriv_trans_trans P.c_hol Q.c_hol hhc hP_mem hQ_mem hc_mem
    have hne1 := LaughlinSurface.deriv_trans_ne_zero P.c_hol Q.c_hol hP_mem hQ_mem
    have hne2 := LaughlinSurface.deriv_trans_ne_zero Q.c_hol hhc hQ_mem hc_mem
    have hne3 := LaughlinSurface.deriv_trans_ne_zero P.c_hol hhc hP_mem hc_mem
    have hrP_pos : 0 < P.r z := by linarith [(abs_le.1 (P.r_near hzR)).1]
    have hrQ_pos : 0 < Q.r ζ' := by linarith [(abs_le.1 (Q.r_near hζ'R)).1]
    have hrot_eq : P.rot Q z ζ' =
        deriv (fun w => Q.c (P.c.symm w)) (P.c (P.pt z)) /
          (‖deriv (fun w => Q.c (P.c.symm w)) (P.c (P.pt z))‖ : ℂ) := by
      rw [LaughlinSurface.HolLine.PhysFrame.rot, hd_tr]
      have hnorm_d : ‖deriv (fun w => Q.c (P.c.symm w)) (P.c (P.pt z))‖ =
          P.lam / Q.lam * (P.r z / Q.r ζ') := by
        rw [htrans_eq] at hn_tr
        rw [hd_tr, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg Q.lam_pos.le, Real.norm_of_nonneg P.lam_pos.le] at hn_tr
        have hQl : Q.lam ≠ 0 := Q.lam_pos.ne'
        have hPl : P.lam ≠ 0 := P.lam_pos.ne'
        have hrQ : Q.r ζ' ≠ 0 := hrQ_pos.ne'
        field_simp [hQl, hPl, hrQ] at hn_tr ⊢
        linarith
      rw [hnorm_d]
      have hQl : (Q.lam : ℂ) ≠ 0 := Q.lam_ne
      have hPl : (P.lam : ℂ) ≠ 0 := P.lam_ne
      have hrP : (P.r z : ℂ) ≠ 0 := by exact_mod_cast hrP_pos.ne'
      have hrQ : (Q.r ζ' : ℂ) ≠ 0 := by exact_mod_cast hrQ_pos.ne'
      push_cast
      field_simp [hQl, hPl, hrP, hrQ]
    have hGz_eq : G z / (‖G z‖ : ℂ) =
        deriv (fun w => c (P.c.symm w)) (P.c (P.pt z)) /
          (‖deriv (fun w => c (P.c.symm w)) (P.c (P.pt z))‖ : ℂ) := by
      have hdψ := (hψ_deriv z hz2).1.deriv
      simp only [G, hdψ]
      have hPl : (P.lam : ℂ) ≠ 0 := P.lam_ne
      have hd0c : ((‖deriv ψ 0‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd0_pos.ne'
      have hne3n : ((‖deriv (fun w => c (P.c.symm w)) (P.c (P.pt z))‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.2 hne3
      rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
        Real.norm_of_nonneg P.lam_pos.le]
      push_cast
      field_simp [hPl, hd0c, hne3n]
    rw [chartDir_eq S hR D hhc hc_mem, hrot_eq, hGz_eq, div_mul_div_comm, ← hchain,
      ← Complex.ofReal_mul, ← norm_mul, ← hchain]
  rw [hident]
  exact hunit_close

/-- **Uniform convergence of `phiKer` in any `PhysFrame`:** on `‖z‖, ‖z'‖ < R₀`,
`phiKer S D cov k (P.pt z) (P.pt z')` is within `ε` of
`conj (rotPow k (conj (P.rot z))) * rotPow k (conj (P.rot z'))`. -/
lemma physFrame_phiKer_limit (A N Cχ : ℝ) (hN : 0 ≤ N) (hCχ : 0 ≤ Cχ) (k : ℕ)
    {R₀ ε : ℝ} (hR₀ : 1 ≤ R₀) (hε : 0 < ε) :
    ∃ (L_min δ_max : ℝ), 1 ≤ L_min ∧ 0 < δ_max ∧
      ∀ (S : LaughlinSurface.SurfaceModel A), L_min ≤ S.L →
      ∀ (R δ : ℝ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 4), 2 * R₀ + 1 ≤ R → δ ≤ δ_max →
      ∀ (D : LaughlinSurface.JetData S R δ) (cov : UniformCover S N Cχ) (o : S.X)
        (P : LaughlinSurface.HolLine.PhysFrame S.w S.h S.L 1 R δ o) (z z' : ℂ),
        ‖z‖ < R₀ → ‖z'‖ < R₀ →
        ‖phiKer S D cov k (P.pt z) (P.pt z') -
          conj (rotPow k (conj (P.rot (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z))))) *
            rotPow k (conj (P.rot (D.Q (D.κ (P.pt z'))) z' (D.ζ (P.pt z'))))‖ ≤ ε := by
  obtain ⟨Cd, hCd0, hCd⟩ := LaughlinSurface.dist_pt_le A
  set η : ℝ := ε / (4 * (N + 1) * ((k + 1 : ℕ) : ℝ)) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨L₁, δ₁, hL₁, hδ₁, Hconst⟩ := physFrame_chartDir_near_const A hR₀ hη
  set L_min : ℝ := max L₁ (8 * (N + 1) * (Cχ + 1) * Cd * R₀ / ε) with hL_def
  refine ⟨L_min, δ₁, hL₁.trans (le_max_left _ _), hδ₁,
    fun S hL R δ hR hδ hR_big hδ_le D cov o P z z' hz hz' => ?_⟩
  have hL1 : L₁ ≤ S.L := (le_max_left _ _).trans hL
  have hL_lip : 8 * (N + 1) * (Cχ + 1) * Cd * R₀ / ε ≤ S.L := (le_max_right _ _).trans hL
  have hL0 : 0 < S.L := by linarith
  have hP0 : P.pt 0 = o := by rw [← P.chi_of_lt (by rw [norm_zero]; linarith), P.chi_zero]
  have hdist_o : ∀ ζ : ℂ, ‖ζ‖ < R₀ → S.geom.dist 1 (P.pt ζ) o ≤ Cd * R₀ / S.L := fun ζ hζ => by
    have h1 := hCd S.X S.h S.area S.geom S.L hL0 S.E S.w 1 R δ o P (by linarith) ζ 0
      (by linarith) (by rw [norm_zero]; linarith)
    rw [hP0, sub_zero] at h1
    have h2 : S.geom.dist S.L (P.pt ζ) o = S.L * S.geom.dist 1 (P.pt ζ) o := by
      simp only [LaughlinSurface.BoundedGeom.dist_eq_norm_Φ, one_mul]
    rw [h2] at h1
    rw [le_div_iff₀ hL0, mul_comm]
    exact h1.trans (mul_le_mul_of_nonneg_left hζ.le hCd0.le)
  have hχ_close : ∀ p ∈ cov.pts, ∀ ζ : ℂ, ‖ζ‖ < R₀ →
      |cov.χ p (P.pt ζ) - cov.χ p o| ≤ ε / (8 * (N + 1)) := fun p hp ζ hζ => by
    have h1 := (cov.χ_lip p hp (P.pt ζ) o).trans (mul_le_mul_of_nonneg_left (hdist_o ζ hζ) hCχ)
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ hL0 (by positivity)]
    have h2 := (div_le_iff₀ hε).1 hL_lip
    nlinarith [mul_le_mul_of_nonneg_right (show Cχ ≤ Cχ + 1 by linarith) (by positivity : (0 : ℝ) ≤ Cd * R₀)]
  set rz : ℂ := P.rot (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z)) with hrz_def
  set rz' : ℂ := P.rot (D.Q (D.κ (P.pt z'))) z' (D.ζ (P.pt z')) with hrz'_def
  have hrot_norm : ∀ ζ : ℂ, ‖ζ‖ < R₀ →
      ‖P.rot (D.Q (D.κ (P.pt ζ))) ζ (D.ζ (P.pt ζ))‖ = 1 := fun ζ hζ => by
    set Q := D.Q (D.κ (P.pt ζ))
    set ζ' := D.ζ (P.pt ζ)
    have hζR : ‖ζ‖ < R := by linarith
    have hζ'R : ‖ζ'‖ < R := D.ζ_lt_R hR (P.pt ζ)
    have hQ_mem : P.pt ζ ∈ Q.c.source := by
      have h := Q.pt_mem hζ'R
      rwa [D.pt_eq (P.pt ζ)] at h
    have htr : P.trans Q ζ = ζ' := by
      have h := Q.coord_pt hζ'R
      rwa [D.pt_eq (P.pt ζ)] at h
    obtain ⟨-, -, hn⟩ := P.trans_deriv Q S.L_pos hζR hQ_mem (htr ▸ hζ'R)
    rw [htr] at hn
    have hrP : 0 < P.r ζ := by linarith [(abs_le.1 (P.r_near hζR)).1]
    have hrQ : 0 < Q.r ζ' := by linarith [(abs_le.1 (Q.r_near hζ'R)).1]
    rw [LaughlinSurface.HolLine.PhysFrame.rot, norm_mul, hn, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hrQ.le hrP.le)]
    field_simp [hrP.ne', hrQ.ne']
  have hrz_n : ‖rz‖ = 1 := hrot_norm z hz
  have hrz'_n : ‖rz'‖ = 1 := hrot_norm z' hz'
  set target : ℂ := conj (rotPow k (conj rz)) * rotPow k (conj rz') with htarget_def
  have htarget_n : ‖target‖ = 1 := by
    rw [htarget_def, norm_mul, RCLike.norm_conj,
      norm_rotPow k (by rw [RCLike.norm_conj, hrz_n]),
      norm_rotPow k (by rw [RCLike.norm_conj, hrz'_n]), mul_one]
  -- Write target = ∑ p ∈ cov.pts, ((cov.χ p o * cov.χ p o : ℝ) : ℂ) * target
  have hsum_t : target = ∑ p ∈ cov.pts, ((cov.χ p o * cov.χ p o : ℝ) : ℂ) * target := by
    rw [← Finset.sum_mul]
    have h1 : ∑ p ∈ cov.pts, ((cov.χ p o * cov.χ p o : ℝ) : ℂ) = 1 := by
      have h2 := cov.χ_sum_sq o
      simp_rw [sq] at h2
      exact_mod_cast h2
    rw [h1, one_mul]
  rw [phiKer, hsum_t, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ cov.pts,
      ‖((cov.χ p (P.pt z) * cov.χ p (P.pt z') : ℝ) : ℂ) *
          conj (rotPow k (chartDir S D (S.geom.ch (cov.k p)) (P.pt z))) *
          rotPow k (chartDir S D (S.geom.ch (cov.k p)) (P.pt z')) -
        ((cov.χ p o * cov.χ p o : ℝ) : ℂ) * target‖ ≤
      ε / (N + 1) := by
    intro p hp
    have hχ_prod : |cov.χ p (P.pt z) * cov.χ p (P.pt z') - cov.χ p o * cov.χ p o| ≤ ε / (4 * (N + 1)) := by
      have e : cov.χ p (P.pt z) * cov.χ p (P.pt z') - cov.χ p o * cov.χ p o =
          (cov.χ p (P.pt z) - cov.χ p o) * cov.χ p (P.pt z') +
            cov.χ p o * (cov.χ p (P.pt z') - cov.χ p o) := by ring
      rw [e]
      calc _ ≤ |(cov.χ p (P.pt z) - cov.χ p o) * cov.χ p (P.pt z')| +
              |cov.χ p o * (cov.χ p (P.pt z') - cov.χ p o)| := abs_add_le _ _
        _ = |cov.χ p (P.pt z) - cov.χ p o| * cov.χ p (P.pt z') +
              cov.χ p o * |cov.χ p (P.pt z') - cov.χ p o| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (cov.χ_nonneg p _), abs_of_nonneg (cov.χ_nonneg p _)]
        _ ≤ ε / (8 * (N + 1)) * 1 + 1 * (ε / (8 * (N + 1))) :=
            add_le_add
              (mul_le_mul (hχ_close p hp z hz) (cov.χ_le_one p _) (cov.χ_nonneg p _) (by positivity))
              (mul_le_mul (cov.χ_le_one p _) (hχ_close p hp z' hz') (abs_nonneg _) zero_le_one)
        _ = ε / (4 * (N + 1)) := by field_simp; ring
    by_cases hzero : cov.χ p (P.pt z) = 0 ∧ cov.χ p (P.pt z') = 0
    · rw [hzero.1, hzero.2, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, zero_sub, norm_neg,
        norm_mul, htarget_n, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [hzero.1, zero_mul, zero_sub, abs_neg] at hχ_prod
      have h4 : ε / (4 * (N + 1)) ≤ ε / (N + 1) :=
        div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
      exact hχ_prod.trans h4
    · -- At least one of χ p (P.pt z), χ p (P.pt z') is nonzero, so physFrame_chartDir_near_const applies!
      have hclose_p : ∃ z₀ : ℂ, ‖z₀‖ < R₀ ∧ S.geom.dist 1 (P.pt z₀) p < 1 / (2 * √A) := by
        by_cases hz1 : cov.χ p (P.pt z) ≠ 0
        · exact ⟨z, hz, cov.χ_supp p hp (P.pt z) hz1⟩
        · push Not at hz1
          have hz2 : cov.χ p (P.pt z') ≠ 0 := fun h => hzero ⟨hz1, h⟩
          exact ⟨z', hz', cov.χ_supp p hp (P.pt z') hz2⟩
      obtain ⟨ω, hω_n, hω⟩ := Hconst S hL1 R δ hR hδ hR_big hδ_le D o P p (cov.k p)
        (cov.pt_mem p hp).1 (cov.pt_mem p hp).2 hclose_p
      set θz := chartDir S D (S.geom.ch (cov.k p)) (P.pt z)
      set θz' := chartDir S D (S.geom.ch (cov.k p)) (P.pt z')
      have hθz_n : ‖θz‖ = 1 := norm_chartDir S D _ _
      have hθz'_n : ‖θz'‖ = 1 := norm_chartDir S D _ _
      have h1 : ‖θz - ω * conj rz‖ ≤ η := by
        have hrr : rz * conj rz = 1 := by rw [mul_comm, Complex.conj_mul', hrz_n]; simp
        have e : θz - ω * conj rz = (θz * rz - ω) * conj rz := by
          linear_combination θz * hrr.symm
        rw [e, norm_mul, RCLike.norm_conj, hrz_n, mul_one]
        exact hω z hz
      have h2 : ‖θz' - ω * conj rz'‖ ≤ η := by
        have hrr : rz' * conj rz' = 1 := by rw [mul_comm, Complex.conj_mul', hrz'_n]; simp
        have e : θz' - ω * conj rz' = (θz' * rz' - ω) * conj rz' := by
          linear_combination θz' * hrr.symm
        rw [e, norm_mul, RCLike.norm_conj, hrz'_n, mul_one]
        exact hω z' hz'
      have hphase_close : ‖conj (rotPow k θz) * rotPow k θz' - target‖ ≤ 2 * ((k + 1 : ℕ) : ℝ) * η := by
        have hω_cancel : conj (rotPow k (ω * conj rz)) * rotPow k (ω * conj rz') = target := by
          rw [rotPow_mul, rotPow_mul, map_mul, htarget_def]
          have hω1 : conj (rotPow k ω) * rotPow k ω = 1 := by
            rw [Complex.conj_mul', norm_rotPow k hω_n]; simp
          linear_combination (conj (rotPow k (conj rz)) * rotPow k (conj rz')) * hω1
        rw [← hω_cancel]
        set a₁ := conj (rotPow k θz)
        set a₂ := conj (rotPow k (ω * conj rz))
        set b₁ := rotPow k θz'
        set b₂ := rotPow k (ω * conj rz')
        have ha1 : ‖a₁‖ = 1 := by rw [RCLike.norm_conj, norm_rotPow k hθz_n]
        have hb2 : ‖b₂‖ = 1 := norm_rotPow k (by rw [norm_mul, hω_n, RCLike.norm_conj, hrz'_n, mul_one])
        have e : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
        rw [e]
        have hb_le : ‖b₁ - b₂‖ ≤ ((k + 1 : ℕ) : ℝ) * η :=
          (norm_rotPow_sub_le k hθz'_n (by rw [norm_mul, hω_n, RCLike.norm_conj, hrz'_n, mul_one])).trans
            (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        have ha_le : ‖a₁ - a₂‖ ≤ ((k + 1 : ℕ) : ℝ) * η := by
          rw [← map_sub, RCLike.norm_conj]
          exact (norm_rotPow_sub_le k hθz_n (by rw [norm_mul, hω_n, RCLike.norm_conj, hrz_n, mul_one])).trans
            (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        calc ‖a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂‖
            ≤ ‖a₁ * (b₁ - b₂)‖ + ‖(a₁ - a₂) * b₂‖ := norm_add_le _ _
          _ = ‖b₁ - b₂‖ + ‖a₁ - a₂‖ := by rw [norm_mul, norm_mul, ha1, hb2, one_mul, mul_one]
          _ ≤ ((k + 1 : ℕ) : ℝ) * η + ((k + 1 : ℕ) : ℝ) * η := add_le_add hb_le ha_le
          _ = 2 * ((k + 1 : ℕ) : ℝ) * η := by ring
      have hphase_le : 2 * ((k + 1 : ℕ) : ℝ) * η = ε / (2 * (N + 1)) := by
        rw [hη_def]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hN1 : N + 1 ≠ 0 := by positivity
        field_simp [hk1, hN1]; ring
      have hsplit : ((cov.χ p (P.pt z) * cov.χ p (P.pt z') : ℝ) : ℂ) *
            conj (rotPow k θz) * rotPow k θz' -
          ((cov.χ p o * cov.χ p o : ℝ) : ℂ) * target =
          ((cov.χ p (P.pt z) * cov.χ p (P.pt z') : ℝ) : ℂ) *
            (conj (rotPow k θz) * rotPow k θz' - target) +
          ((cov.χ p (P.pt z) * cov.χ p (P.pt z') - cov.χ p o * cov.χ p o : ℝ) : ℂ) * target := by
        push_cast; ring
      rw [hsplit]
      have hχ_le1 : |cov.χ p (P.pt z) * cov.χ p (P.pt z')| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (cov.χ_nonneg p _) (cov.χ_nonneg p _))]
        exact mul_le_one₀ (cov.χ_le_one p _) (cov.χ_nonneg p _) (cov.χ_le_one p _)
      calc _ ≤ ‖((cov.χ p (P.pt z) * cov.χ p (P.pt z') : ℝ) : ℂ) *
                (conj (rotPow k θz) * rotPow k θz' - target)‖ +
              ‖((cov.χ p (P.pt z) * cov.χ p (P.pt z') - cov.χ p o * cov.χ p o : ℝ) : ℂ) * target‖ :=
            norm_add_le _ _
        _ ≤ 1 * (ε / (2 * (N + 1))) + ε / (4 * (N + 1)) * 1 := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, htarget_n]
            exact add_le_add
              (mul_le_mul hχ_le1 (hphase_close.trans_eq hphase_le) (norm_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_right hχ_prod zero_le_one)
        _ ≤ ε / (N + 1) := by
            have h34 : 1 * (ε / (2 * (N + 1))) + ε / (4 * (N + 1)) * 1 = 3 / 4 * (ε / (N + 1)) := by
              field_simp; ring
            rw [h34]
            have : 0 ≤ ε / (N + 1) := by positivity
            linarith
  calc _ ≤ ∑ _p ∈ cov.pts, (ε / (N + 1)) := Finset.sum_le_sum hterm
    _ = (cov.pts.card : ℝ) * (ε / (N + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * (ε / (N + 1)) := mul_le_mul_of_nonneg_right cov.card_le (by positivity)
    _ ≤ (N + 1) * (ε / (N + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

end SeidelTang

