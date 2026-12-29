-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SeidelTangDefs
public import LaughlinSurface.System
public import LaughlinGap.Fock

@[expose] public section

/-!
# Exact Algebraic Identities for `H`, `D`, `ℰ₂`, `ℰ₃`, and Corollary 2

Proves:
* `disjointPairs_eq_double_sum`: basis independence and `D = ∑_{p,r} (B_r B_p)^* (B_r B_p)`.
* `surface_normal_ordering`: `S.H * S.H = S.E2 S.Gop + S.E3C + S.D` on any `SurfaceModel A`.
* `system_D_eq_T4`, `system_E2G_eq_T2`, `system_E3C_eq_T3`: exact equality between surface
  operator forms and `JetSystem` forms `T4`, `T2`, `T3`.
* `corollary_2_of_gap`: the algebraic deduction of Corollary 2 from `H² ≥ c H + (1/14) D`.
-/

open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Complex Finset

noncomputable section

namespace SeidelTang

section Operators

variable {U V F : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma sum_swap22 {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → α → β → β → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : α × α, ∑ q : β × β, f p.1 p.2 q.1 q.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ a, ∑ b, f a b c d = ∑ q : β × β, ∑ p : α × α, f p.1 p.2 q.1 q.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]

/-- Any two pair annihilators commute because each is quadratic in fermionic annihilators. -/
theorem pairAnn_comm (C : LaughlinGap.CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (v w : V) :
    LaughlinGap.pairAnn C T v * LaughlinGap.pairAnn C T w =
      LaughlinGap.pairAnn C T w * LaughlinGap.pairAnn C T v := by
  have ha_comm : ∀ x₁ x₂ y₁ y₂ : U,
      (C.a x₁ * C.a x₂) * (C.a y₁ * C.a y₂) = (C.a y₁ * C.a y₂) * (C.a x₁ * C.a x₂) := by
    intro x₁ x₂ y₁ y₂
    have anti : ∀ x y : U, C.a x * C.a y = -(C.a y * C.a x) := fun x y =>
      eq_neg_of_add_eq_zero_left (C.anti x y)
    calc (C.a x₁ * C.a x₂) * (C.a y₁ * C.a y₂)
        = C.a x₁ * (C.a x₂ * C.a y₁) * C.a y₂ := by simp only [mul_assoc]
      _ = -(C.a x₁ * C.a y₁ * C.a x₂ * C.a y₂) := by rw [anti x₂ y₁]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = C.a y₁ * C.a x₁ * (C.a x₂ * C.a y₂) := by rw [anti x₁ y₁]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(C.a y₁ * (C.a x₁ * C.a y₂) * C.a x₂) := by rw [anti x₂ y₂]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = (C.a y₁ * C.a y₂) * (C.a x₁ * C.a x₂) := by rw [anti x₁ y₂]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  unfold LaughlinGap.pairAnn
  have hexp : ∀ (a b : V),
      (∑ k, ∑ l, ((1 / 2 : ℂ) * ⟪a, T (stdOrthonormalBasis ℂ U k) (stdOrthonormalBasis ℂ U l)⟫_ℂ) •
        (C.a (stdOrthonormalBasis ℂ U l) * C.a (stdOrthonormalBasis ℂ U k))) *
      (∑ k', ∑ l', ((1 / 2 : ℂ) * ⟪b, T (stdOrthonormalBasis ℂ U k') (stdOrthonormalBasis ℂ U l')⟫_ℂ) •
        (C.a (stdOrthonormalBasis ℂ U l') * C.a (stdOrthonormalBasis ℂ U k'))) =
      ∑ k, ∑ l, ∑ k', ∑ l',
        (((1 / 2 : ℂ) * ⟪a, T (stdOrthonormalBasis ℂ U k) (stdOrthonormalBasis ℂ U l)⟫_ℂ) *
          ((1 / 2 : ℂ) * ⟪b, T (stdOrthonormalBasis ℂ U k') (stdOrthonormalBasis ℂ U l')⟫_ℂ)) •
        ((C.a (stdOrthonormalBasis ℂ U l) * C.a (stdOrthonormalBasis ℂ U k)) *
          (C.a (stdOrthonormalBasis ℂ U l') * C.a (stdOrthonormalBasis ℂ U k'))) := by
    intro a b
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hexp v w, hexp w v, sum_swap22]
  refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, ha_comm]

/-- The sesquilinear form `(s, t) ↦ B(s)^* H B(t)` for basis independence of `D`. -/
private def disjointForm (C : LaughlinGap.CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) :
    V →ₗ[ℂ] V →ₗ⋆[ℂ] (F →L[ℂ] F) :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun s t => ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T s) *
      LaughlinGap.hamiltonian C T * LaughlinGap.pairAnn C T t)
    (fun s s' t => by rw [LaughlinGap.pairAnn_add, map_add, add_mul, add_mul])
    (fun z s t => by
      rw [LaughlinGap.pairAnn_smul, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_conj,
        smul_mul_assoc, smul_mul_assoc]; rfl)
    (fun s t t' => by rw [LaughlinGap.pairAnn_add, mul_add])
    (fun z s t => by rw [LaughlinGap.pairAnn_smul, mul_smul_comm])

/-- Basis independence and double-sum identity `D = ∑_{p,r} (B_r B_p)^* (B_r B_p)`. -/
theorem disjointPairs_eq_double_sum_proof {ι : Type} [Fintype ι]
    (C : LaughlinGap.CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (e : OrthonormalBasis ι ℂ V) :
    disjointPairs C T =
      ∑ p, ∑ r,
        ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T (e r) * LaughlinGap.pairAnn C T (e p)) *
          (LaughlinGap.pairAnn C T (e r) * LaughlinGap.pairAnn C T (e p)) := by
  have h1 : disjointPairs C T = ∑ p,
      ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T (e p)) *
        LaughlinGap.hamiltonian C T * LaughlinGap.pairAnn C T (e p) :=
    LaughlinGap.PairAux.trace_basis (stdOrthonormalBasis ℂ V) e (disjointForm C T)
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LaughlinGap.hamiltonian_eq C T e, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hadj : ContinuousLinearMap.adjoint
      (LaughlinGap.pairAnn C T (e r) * LaughlinGap.pairAnn C T (e p)) =
      ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T (e p)) *
        ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T (e r)) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]; rfl
  rw [hadj]
  simp only [mul_assoc]

/-! ## CAR normal ordering of `(a_j a_i) (a_k^* a_l^*)` and `B(v) B(w)^*` -/

private lemma car_pair_normal (C : LaughlinGap.CAR U F) (u₁ u₂ v₁ v₂ : U) :
    (C.a u₂ * C.a u₁) *
      (ContinuousLinearMap.adjoint (C.a v₁) * ContinuousLinearMap.adjoint (C.a v₂)) =
    (⟪u₁, v₁⟫_ℂ * ⟪u₂, v₂⟫_ℂ - ⟪u₁, v₂⟫_ℂ * ⟪u₂, v₁⟫_ℂ) • (1 : F →L[ℂ] F)
    + (-(⟪u₁, v₁⟫_ℂ • (ContinuousLinearMap.adjoint (C.a v₂) * C.a u₂))
       + ⟪u₁, v₂⟫_ℂ • (ContinuousLinearMap.adjoint (C.a v₁) * C.a u₂)
       + ⟪u₂, v₁⟫_ℂ • (ContinuousLinearMap.adjoint (C.a v₂) * C.a u₁)
       - ⟪u₂, v₂⟫_ℂ • (ContinuousLinearMap.adjoint (C.a v₁) * C.a u₁))
    + (ContinuousLinearMap.adjoint (C.a v₁) * ContinuousLinearMap.adjoint (C.a v₂)) *
      (C.a u₂ * C.a u₁) := by
  have hcar : ∀ x y : U, C.a x * ContinuousLinearMap.adjoint (C.a y) =
      ⟪x, y⟫_ℂ • (1 : F →L[ℂ] F) - ContinuousLinearMap.adjoint (C.a y) * C.a x := fun x y =>
    eq_sub_of_add_eq (C.car x y)
  have h1 : C.a u₁ * (ContinuousLinearMap.adjoint (C.a v₁) * ContinuousLinearMap.adjoint (C.a v₂)) =
      ⟪u₁, v₁⟫_ℂ • ContinuousLinearMap.adjoint (C.a v₂) -
      ⟪u₁, v₂⟫_ℂ • ContinuousLinearMap.adjoint (C.a v₁) +
      ContinuousLinearMap.adjoint (C.a v₁) * ContinuousLinearMap.adjoint (C.a v₂) * C.a u₁ := by
    calc C.a u₁ * (ContinuousLinearMap.adjoint (C.a v₁) * ContinuousLinearMap.adjoint (C.a v₂))
        = (C.a u₁ * ContinuousLinearMap.adjoint (C.a v₁)) * ContinuousLinearMap.adjoint (C.a v₂) := by
          rw [mul_assoc]
      _ = ⟪u₁, v₁⟫_ℂ • ContinuousLinearMap.adjoint (C.a v₂) -
          ContinuousLinearMap.adjoint (C.a v₁) * (C.a u₁ * ContinuousLinearMap.adjoint (C.a v₂)) := by
          rw [hcar u₁ v₁, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
      _ = _ := by
          rw [hcar u₁ v₂, mul_sub, mul_smul_comm, mul_one, mul_assoc]
          abel
  have h2 : C.a u₂ * (ContinuousLinearMap.adjoint (C.a v₁) * ContinuousLinearMap.adjoint (C.a v₂)) =
      ⟪u₂, v₁⟫_ℂ • ContinuousLinearMap.adjoint (C.a v₂) -
      ⟪u₂, v₂⟫_ℂ • ContinuousLinearMap.adjoint (C.a v₁) +
      ContinuousLinearMap.adjoint (C.a v₁) * ContinuousLinearMap.adjoint (C.a v₂) * C.a u₂ := by
    calc C.a u₂ * (ContinuousLinearMap.adjoint (C.a v₁) * ContinuousLinearMap.adjoint (C.a v₂))
        = (C.a u₂ * ContinuousLinearMap.adjoint (C.a v₁)) * ContinuousLinearMap.adjoint (C.a v₂) := by
          rw [mul_assoc]
      _ = ⟪u₂, v₁⟫_ℂ • ContinuousLinearMap.adjoint (C.a v₂) -
          ContinuousLinearMap.adjoint (C.a v₁) * (C.a u₂ * ContinuousLinearMap.adjoint (C.a v₂)) := by
          rw [hcar u₂ v₁, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
      _ = _ := by
          rw [hcar u₂ v₂, mul_sub, mul_smul_comm, mul_one, mul_assoc]
          abel
  calc (C.a u₂ * C.a u₁) *
        (ContinuousLinearMap.adjoint (C.a v₁) * ContinuousLinearMap.adjoint (C.a v₂))
      = C.a u₂ * (C.a u₁ * (ContinuousLinearMap.adjoint (C.a v₁) *
          ContinuousLinearMap.adjoint (C.a v₂))) := by rw [mul_assoc]
    _ = ⟪u₁, v₁⟫_ℂ • (C.a u₂ * ContinuousLinearMap.adjoint (C.a v₂)) -
        ⟪u₁, v₂⟫_ℂ • (C.a u₂ * ContinuousLinearMap.adjoint (C.a v₁)) +
        (C.a u₂ * (ContinuousLinearMap.adjoint (C.a v₁) * ContinuousLinearMap.adjoint (C.a v₂))) *
          C.a u₁ := by
        rw [h1, mul_add, mul_sub, mul_smul_comm, mul_smul_comm]
        simp only [mul_assoc]
    _ = _ := by
        rw [hcar u₂ v₂, hcar u₂ v₁, h2]
        simp only [smul_sub, sub_mul, add_mul, smul_mul_assoc, smul_smul, sub_smul, mul_assoc]
        abel

/-- Matrix entries of `pairGramOp T`. -/
lemma inner_pairGramOp (T : U →ₗ[ℂ] U →ₗ[ℂ] V)
    (p q : Fin (Module.finrank ℂ V)) :
    ⟪stdOrthonormalBasis ℂ V p, pairGramOp T (stdOrthonormalBasis ℂ V q)⟫_ℂ =
      (1 / 2 : ℂ) * ∑ i, ∑ j,
        ⟪stdOrthonormalBasis ℂ V p, T (stdOrthonormalBasis ℂ U i) (stdOrthonormalBasis ℂ U j)⟫_ℂ *
        ⟪T (stdOrthonormalBasis ℂ U i) (stdOrthonormalBasis ℂ U j), stdOrthonormalBasis ℂ V q⟫_ℂ := by
  unfold pairGramOp
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    inner_sum, inner_smul_right]
  have h1 : ∀ m, ⟪stdOrthonormalBasis ℂ V p, stdOrthonormalBasis ℂ V m⟫_ℂ =
      if p = m then 1 else 0 := fun m => orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ V).orthonormal p m
  have h2 : ∀ n, ⟪stdOrthonormalBasis ℂ V n, stdOrthonormalBasis ℂ V q⟫_ℂ =
      if n = q then 1 else 0 := fun n => orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ V).orthonormal n q
  simp only [h1, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Matrix entries of `exchangeOpC T`. -/
lemma inner_exchangeOpC (T : U →ₗ[ℂ] U →ₗ[ℂ] V)
    (p q : Fin (Module.finrank ℂ V)) (r s : Fin (Module.finrank ℂ U)) :
    ⟪basisVU (V := V) (U := U) p r, exchangeOpC T (basisVU (V := V) (U := U) q s)⟫_ℂ =
      -(∑ k,
        ⟪stdOrthonormalBasis ℂ V p, T (stdOrthonormalBasis ℂ U k) (stdOrthonormalBasis ℂ U s)⟫_ℂ *
        ⟪T (stdOrthonormalBasis ℂ U k) (stdOrthonormalBasis ℂ U r), stdOrthonormalBasis ℂ V q⟫_ℂ) := by
  unfold exchangeOpC basisVU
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
    refine Finset.sum_eq_zero fun s' _ => ?_
    simp [hq']
  · simp

set_option maxHeartbeats 800000 in
/-- Exact normal ordering of `pairAnn C T v * (pairAnn C T w)^*` for an alternating pair map `T`. -/
theorem pairAnn_mul_adjoint (C : LaughlinGap.CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V)
    (hT : ∀ s t, T t s = -T s t) (v w : V) :
    LaughlinGap.pairAnn C T v * ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T w) =
      ((1 / 2 : ℂ) * ∑ i, ∑ j,
        ⟪v, T (stdOrthonormalBasis ℂ U i) (stdOrthonormalBasis ℂ U j)⟫_ℂ *
        ⟪T (stdOrthonormalBasis ℂ U i) (stdOrthonormalBasis ℂ U j), w⟫_ℂ) • (1 : F →L[ℂ] F)
      - ∑ r, ∑ s,
        (∑ k,
          ⟪v, T (stdOrthonormalBasis ℂ U k) (stdOrthonormalBasis ℂ U s)⟫_ℂ *
          ⟪T (stdOrthonormalBasis ℂ U k) (stdOrthonormalBasis ℂ U r), w⟫_ℂ) •
        (ContinuousLinearMap.adjoint (C.a (stdOrthonormalBasis ℂ U r)) *
          C.a (stdOrthonormalBasis ℂ U s))
      + ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T w) * LaughlinGap.pairAnn C T v := by
  set u := stdOrthonormalBasis ℂ U with hu
  have hadj : ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T w) =
      ∑ k, ∑ l, ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) •
        (ContinuousLinearMap.adjoint (C.a (u k)) * ContinuousLinearMap.adjoint (C.a (u l))) := by
    unfold LaughlinGap.pairAnn
    simp only [map_sum, LinearIsometryEquiv.map_smulₛₗ, RingHom.id_apply, map_mul,
      inner_conj_symm, ← hu]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hmul : ContinuousLinearMap.adjoint (C.a (u l) * C.a (u k)) =
        ContinuousLinearMap.adjoint (C.a (u k)) * ContinuousLinearMap.adjoint (C.a (u l)) := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]; rfl
    have hhalf : conj (1 / 2 : ℂ) = 1 / 2 := by simp only [map_div₀, map_one, map_ofNat]
    rw [hmul, hhalf]
  have h1 : LaughlinGap.pairAnn C T v * ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T w) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ) * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ)) •
        ((C.a (u j) * C.a (u i)) *
          (ContinuousLinearMap.adjoint (C.a (u k)) * ContinuousLinearMap.adjoint (C.a (u l)))) := by
    conv_lhs => rw [LaughlinGap.pairAnn, hadj]
    simp only [← hu]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h4 : ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T w) * LaughlinGap.pairAnn C T v =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ) * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ)) •
        ((ContinuousLinearMap.adjoint (C.a (u k)) * ContinuousLinearMap.adjoint (C.a (u l))) *
          (C.a (u j) * C.a (u i))) := by
    conv_lhs => rw [hadj, LaughlinGap.pairAnn]
    simp only [← hu]
    have h4a : (∑ k, ∑ l, ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) •
          (ContinuousLinearMap.adjoint (C.a (u k)) * ContinuousLinearMap.adjoint (C.a (u l)))) *
        (∑ i, ∑ j, ((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ) • (C.a (u j) * C.a (u i))) =
        ∑ k, ∑ l, ∑ i, ∑ j,
          (((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) * ((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ)) •
          ((ContinuousLinearMap.adjoint (C.a (u k)) * ContinuousLinearMap.adjoint (C.a (u l))) *
            (C.a (u j) * C.a (u i))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [h4a, sum_swap22]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
  rw [h1]
  simp_rw [car_pair_normal C (u _) (u _) (u _) (u _), smul_add, Finset.sum_add_distrib]
  rw [← h4]
  congr 1
  have hkr : ∀ a b, ⟪u a, u b⟫_ℂ = if a = b then 1 else 0 :=
    fun a b => orthonormal_iff_ite.mp u.orthonormal a b
  have hanti1 : ∀ a b, ⟪v, T (u b) (u a)⟫_ℂ = -⟪v, T (u a) (u b)⟫_ℂ := fun a b => by
    rw [hT, inner_neg_right]
  have hanti2 : ∀ a b, ⟪T (u b) (u a), w⟫_ℂ = -⟪T (u a) (u b), w⟫_ℂ := fun a b => by
    rw [hT, inner_neg_left]
  -- Identify the scalar term and the one-body term
  have hscalar : ∑ i, ∑ j, ∑ k, ∑ l,
      (((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ) * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ)) •
      ((⟪u i, u k⟫_ℂ * ⟪u j, u l⟫_ℂ - ⟪u i, u l⟫_ℂ * ⟪u j, u k⟫_ℂ) • (1 : F →L[ℂ] F)) =
      ((1 / 2 : ℂ) * ∑ i, ∑ j, ⟪v, T (u i) (u j)⟫_ℂ * ⟪T (u i) (u j), w⟫_ℂ) • (1 : F →L[ℂ] F) := by
    simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    simp only [hkr, mul_sub, Finset.sum_sub_distrib]
    have s1 : ∑ i, ∑ j, ∑ k, ∑ l,
        (1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) *
        ((if i = k then (1 : ℂ) else 0) * (if j = l then 1 else 0)) =
        (1 / 4 : ℂ) * ∑ i, ∑ j, ⟪v, T (u i) (u j)⟫_ℂ * ⟪T (u i) (u j), w⟫_ℂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp; ring
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
      · simp
    have s2 : ∑ i, ∑ j, ∑ k, ∑ l,
        (1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) *
        ((if i = l then (1 : ℂ) else 0) * (if j = k then 1 else 0)) =
        -(1 / 4 : ℂ) * ∑ i, ∑ j, ⟪v, T (u i) (u j)⟫_ℂ * ⟪T (u i) (u j), w⟫_ℂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · rw [if_pos rfl, if_pos rfl, hanti2 i j]; ring
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
      · simp
    rw [s1, s2]; ring
  have hone : ∑ i, ∑ j, ∑ k, ∑ l,
      (((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ) * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ)) •
      (-(⟪u i, u k⟫_ℂ • (ContinuousLinearMap.adjoint (C.a (u l)) * C.a (u j)))
       + ⟪u i, u l⟫_ℂ • (ContinuousLinearMap.adjoint (C.a (u k)) * C.a (u j))
       + ⟪u j, u k⟫_ℂ • (ContinuousLinearMap.adjoint (C.a (u l)) * C.a (u i))
       - ⟪u j, u l⟫_ℂ • (ContinuousLinearMap.adjoint (C.a (u k)) * C.a (u i))) =
      -∑ r, ∑ s,
        (∑ k, ⟪v, T (u k) (u s)⟫_ℂ * ⟪T (u k) (u r), w⟫_ℂ) •
        (ContinuousLinearMap.adjoint (C.a (u r)) * C.a (u s)) := by
    simp only [smul_sub, smul_add, smul_neg, smul_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, hkr]
    -- Each of the 4 quadruple sums equals (1/4) * ∑ r, ∑ s, (∑ k, ...) • (a_r^* a_s) (with signs -,-,-,-)
    let target : F →L[ℂ] F := ∑ r, ∑ s,
      (∑ k, ⟪v, T (u k) (u s)⟫_ℂ * ⟪T (u k) (u r), w⟫_ℂ) •
      (ContinuousLinearMap.adjoint (C.a (u r)) * C.a (u s))
    have t1 : ∑ i, ∑ j, ∑ k, ∑ l,
        ((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) *
          if i = k then 1 else 0) •
        (ContinuousLinearMap.adjoint (C.a (u l)) * C.a (u j)) = (1 / 4 : ℂ) • target := by
      have hcollapse : ∀ i j, ∑ k, ∑ l,
          ((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) *
            if i = k then 1 else 0) •
          (ContinuousLinearMap.adjoint (C.a (u l)) * C.a (u j)) =
          ∑ l, ((1 / 4 : ℂ) * (⟪v, T (u i) (u j)⟫_ℂ * ⟪T (u i) (u l), w⟫_ℂ)) •
            (ContinuousLinearMap.adjoint (C.a (u l)) * C.a (u j)) := fun i j => by
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun l _ => by congr 1; simp; ring
        · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
        · simp
      simp_rw [hcollapse]
      simp only [target, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      trans ∑ s, ∑ r, ∑ k,
          ((1 / 4 : ℂ) * (⟪v, T (u k) (u s)⟫_ℂ * ⟪T (u k) (u r), w⟫_ℂ)) •
            (ContinuousLinearMap.adjoint (C.a (u r)) * C.a (u s))
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · exact Finset.sum_comm
    have t2 : ∑ i, ∑ j, ∑ k, ∑ l,
        ((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) *
          if i = l then 1 else 0) •
        (ContinuousLinearMap.adjoint (C.a (u k)) * C.a (u j)) = -(1 / 4 : ℂ) • target := by
      have hcollapse : ∀ i j, ∑ k, ∑ l,
          ((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) *
            if i = l then 1 else 0) •
          (ContinuousLinearMap.adjoint (C.a (u k)) * C.a (u j)) =
          ∑ k, (-(1 / 4 : ℂ) * (⟪v, T (u i) (u j)⟫_ℂ * ⟪T (u i) (u k), w⟫_ℂ)) •
            (ContinuousLinearMap.adjoint (C.a (u k)) * C.a (u j)) := fun i j => by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl, hanti2 i k]; congr 1; ring
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      simp_rw [hcollapse]
      simp only [target, neg_smul, Finset.smul_sum, Finset.sum_smul, smul_smul,
        ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      trans ∑ s, ∑ r, ∑ k,
          (-(1 / 4 : ℂ) * (⟪v, T (u k) (u s)⟫_ℂ * ⟪T (u k) (u r), w⟫_ℂ)) •
            (ContinuousLinearMap.adjoint (C.a (u r)) * C.a (u s))
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · exact Finset.sum_comm
    have t3 : ∑ i, ∑ j, ∑ k, ∑ l,
        ((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) *
          if j = k then 1 else 0) •
        (ContinuousLinearMap.adjoint (C.a (u l)) * C.a (u i)) = -(1 / 4 : ℂ) • target := by
      have hcollapse : ∀ i j, ∑ k, ∑ l,
          ((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) *
            if j = k then 1 else 0) •
          (ContinuousLinearMap.adjoint (C.a (u l)) * C.a (u i)) =
          ∑ l, (-(1 / 4 : ℂ) * (⟪v, T (u j) (u i)⟫_ℂ * ⟪T (u j) (u l), w⟫_ℂ)) •
            (ContinuousLinearMap.adjoint (C.a (u l)) * C.a (u i)) := fun i j => by
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [if_pos rfl, hanti1 j i]; congr 1; ring
        · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
        · simp
      simp_rw [hcollapse]
      simp only [target, neg_smul, Finset.smul_sum, Finset.sum_smul, smul_smul,
        ← Finset.sum_neg_distrib]
      trans ∑ s, ∑ r, ∑ k,
          (-(1 / 4 : ℂ) * (⟪v, T (u k) (u s)⟫_ℂ * ⟪T (u k) (u r), w⟫_ℂ)) •
            (ContinuousLinearMap.adjoint (C.a (u r)) * C.a (u s))
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    have t4 : ∑ i, ∑ j, ∑ k, ∑ l,
        ((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) *
          if j = l then 1 else 0) •
        (ContinuousLinearMap.adjoint (C.a (u k)) * C.a (u i)) = (1 / 4 : ℂ) • target := by
      have hcollapse : ∀ i j, ∑ k, ∑ l,
          ((1 / 2 : ℂ) * ⟪v, T (u i) (u j)⟫_ℂ * ((1 / 2 : ℂ) * ⟪T (u k) (u l), w⟫_ℂ) *
            if j = l then 1 else 0) •
          (ContinuousLinearMap.adjoint (C.a (u k)) * C.a (u i)) =
          ∑ k, ((1 / 4 : ℂ) * (⟪v, T (u j) (u i)⟫_ℂ * ⟪T (u j) (u k), w⟫_ℂ)) •
            (ContinuousLinearMap.adjoint (C.a (u k)) * C.a (u i)) := fun i j => by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [if_pos rfl, hanti1 j i, hanti2 j k]; congr 1; ring
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      simp_rw [hcollapse]
      simp only [target, Finset.smul_sum, Finset.sum_smul, smul_smul]
      trans ∑ s, ∑ r, ∑ k,
          ((1 / 4 : ℂ) * (⟪v, T (u k) (u s)⟫_ℂ * ⟪T (u k) (u r), w⟫_ℂ)) •
            (ContinuousLinearMap.adjoint (C.a (u r)) * C.a (u s))
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    have hfin : -((1 / 4 : ℂ) • target) + -(1 / 4 : ℂ) • target + -(1 / 4 : ℂ) • target -
        (1 / 4 : ℂ) • target = -target := by
      have h1 : (-(1 / 4 : ℂ)) + (-(1 / 4 : ℂ)) + (-(1 / 4 : ℂ)) - (1 / 4 : ℂ) = (-1 : ℂ) := by norm_num
      calc -((1 / 4 : ℂ) • target) + -(1 / 4 : ℂ) • target + -(1 / 4 : ℂ) • target -
              (1 / 4 : ℂ) • target
          = (-(1 / 4 : ℂ)) • target + (-(1 / 4 : ℂ)) • target + (-(1 / 4 : ℂ)) • target -
              (1 / 4 : ℂ) • target := by rw [← neg_smul]
        _ = ((-(1 / 4 : ℂ)) + (-(1 / 4 : ℂ)) + (-(1 / 4 : ℂ)) - (1 / 4 : ℂ)) • target := by
              rw [← add_smul, ← add_smul, ← sub_smul]
        _ = -target := by rw [h1, neg_one_smul]
    rw [t1, t2, t3, t4]
    exact hfin
  rw [hscalar, hone, sub_eq_add_neg]

end Operators

/-! ## Surface-model normal ordering `(2.1)` and `JetSystem` bridges -/

section Surface

variable {A : ℝ}

/-- The pair map `S.T` on a `SurfaceModel A` is alternating (`S.T t s = -S.T s t`). -/
theorem surface_T_alternating (S : LaughlinSurface.SurfaceModel A) (s t : S.U) :
    S.T t s = -S.T s t := by
  apply S.toV.injective
  apply Subtype.ext
  rw [map_neg]
  change (S.toV (S.T t s)).val = -(S.toV (S.T s t)).val
  rw [S.T_eq, S.T_eq]
  funext i x
  change LaughlinSurface.HolLine.wronskian (S.toU t).val (S.toU s).val i x =
    -LaughlinSurface.HolLine.wronskian (S.toU s).val (S.toU t).val i x
  unfold LaughlinSurface.HolLine.wronskian
  split_ifs <;> ring

/-- **Normal ordering identity `(2.1)`:** `S.H * S.H = S.E2 S.Gop + S.E3C + S.D`. -/
theorem surface_normal_ordering_proof (S : LaughlinSurface.SurfaceModel A) :
    S.H * S.H = S.E2 S.Gop + S.E3C + S.D := by
  set e := stdOrthonormalBasis ℂ S.V
  set u := stdOrthonormalBasis ℂ S.U
  have hH : S.H = ∑ p, ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
      LaughlinGap.pairAnn S.car S.T (e p) := rfl
  have hD : S.D = ∑ p, ∑ q,
      ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
      (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e q)) *
        LaughlinGap.pairAnn S.car S.T (e p)) *
      LaughlinGap.pairAnn S.car S.T (e q) := by
    rw [LaughlinSurface.SurfaceModel.D, disjointPairs_eq_double_sum_proof S.car S.T e]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hadj : ContinuousLinearMap.adjoint
        (LaughlinGap.pairAnn S.car S.T (e q) * LaughlinGap.pairAnn S.car S.T (e p)) =
        ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
          ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e q)) := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]; rfl
    rw [hadj, pairAnn_comm S.car S.T (e q) (e p)]
    simp only [mul_assoc]
  conv_lhs => rw [hH]
  have hstep : ∀ p q,
      ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
        LaughlinGap.pairAnn S.car S.T (e p) *
      (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e q)) *
        LaughlinGap.pairAnn S.car S.T (e q)) =
      ⟪e p, S.Gop (e q)⟫_ℂ •
        (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
          LaughlinGap.pairAnn S.car S.T (e q))
      + ∑ r, ∑ s, ⟪basisVU (V := S.V) (U := S.U) p r, S.Cop (basisVU (V := S.V) (U := S.U) q s)⟫_ℂ •
        (ContinuousLinearMap.adjoint (S.car.a (u r) * LaughlinGap.pairAnn S.car S.T (e p)) *
          (S.car.a (u s) * LaughlinGap.pairAnn S.car S.T (e q)))
      + ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
        (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e q)) *
          LaughlinGap.pairAnn S.car S.T (e p)) *
        LaughlinGap.pairAnn S.car S.T (e q) := by
    intro p q
    have hmid := pairAnn_mul_adjoint S.car S.T (surface_T_alternating S) (e p) (e q)
    have hmul : ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
        LaughlinGap.pairAnn S.car S.T (e p) *
      (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e q)) *
        LaughlinGap.pairAnn S.car S.T (e q)) =
      ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
        (LaughlinGap.pairAnn S.car S.T (e p) *
          ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e q))) *
        LaughlinGap.pairAnn S.car S.T (e q) := by simp only [mul_assoc]
    rw [hmul, hmid, mul_add, mul_sub, add_mul, sub_mul]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, Finset.mul_sum, Finset.sum_mul,
      inner_pairGramOp, inner_exchangeOpC]
    have h3 : -(∑ r, ∑ s,
        (∑ k, ⟪e p, S.T (u k) (u s)⟫_ℂ * ⟪S.T (u k) (u r), e q⟫_ℂ) •
          (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
            (ContinuousLinearMap.adjoint (S.car.a (u r)) * S.car.a (u s)) *
            LaughlinGap.pairAnn S.car S.T (e q))) =
      ∑ r, ∑ s, (-(∑ k, ⟪e p, S.T (u k) (u s)⟫_ℂ * ⟪S.T (u k) (u r), e q⟫_ℂ)) •
        (ContinuousLinearMap.adjoint (S.car.a (u r) * LaughlinGap.pairAnn S.car S.T (e p)) *
          (S.car.a (u s) * LaughlinGap.pairAnn S.car S.T (e q))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hadj : ContinuousLinearMap.adjoint
          (S.car.a (u r) * LaughlinGap.pairAnn S.car S.T (e p)) =
          ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
            ContinuousLinearMap.adjoint (S.car.a (u r)) := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]; rfl
      rw [hadj, ← neg_smul]
      simp only [mul_assoc]
    rw [sub_eq_add_neg, h3]
    congr 1
    congr 1
    · congr 1
      simp only [← Finset.mul_sum]
      exact (inner_pairGramOp S.T p q).symm
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [LaughlinSurface.SurfaceModel.Cop, inner_exchangeOpC]
  have hH2 : ∑ p, ∑ q,
      ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
        LaughlinGap.pairAnn S.car S.T (e p) *
      (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e q)) *
        LaughlinGap.pairAnn S.car S.T (e q)) =
      (∑ p, ∑ q, ⟪e p, S.Gop (e q)⟫_ℂ •
        (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
          LaughlinGap.pairAnn S.car S.T (e q))) +
      (∑ p, ∑ q, ∑ r, ∑ s,
        ⟪basisVU (V := S.V) (U := S.U) p r, S.Cop (basisVU (V := S.V) (U := S.U) q s)⟫_ℂ •
          (ContinuousLinearMap.adjoint (S.car.a (u r) * LaughlinGap.pairAnn S.car S.T (e p)) *
            (S.car.a (u s) * LaughlinGap.pairAnn S.car S.T (e q)))) +
      (∑ p, ∑ q,
        ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
          (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e q)) *
            LaughlinGap.pairAnn S.car S.T (e p)) *
          LaughlinGap.pairAnn S.car S.T (e q)) := by
    simp_rw [hstep, Finset.sum_add_distrib]
  have hHmul : (∑ p, ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
        LaughlinGap.pairAnn S.car S.T (e p)) *
      (∑ q, ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e q)) *
        LaughlinGap.pairAnn S.car S.T (e q)) =
      ∑ p, ∑ q,
        ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e p)) *
          LaughlinGap.pairAnn S.car S.T (e p) *
        (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn S.car S.T (e q)) *
          LaughlinGap.pairAnn S.car S.T (e q)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
  rw [hHmul, hH2, ← hD]
  congr 1
  congr 1
  -- Swap sum order for E3C: ∑ p, ∑ q, ∑ r, ∑ s → ∑ p, ∑ r, ∑ q, ∑ s
  unfold LaughlinSurface.SurfaceModel.E3C LaughlinSurface.SurfaceModel.E3 liftE3
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

/-- General trace-to-integral identity via a resolution of the identity on `V` (`2 ∫ |v_0 x⟩⟨v_0 x| = 1`). -/
theorem trace_eq_integral_resV {V M X : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (v : X → V) (hv : StronglyMeasurable v) (hb : ∃ K, ∀ x, ‖v x‖ ≤ K)
    (hres : ∀ w w', 2 * ∫ x, ⟪w, v x⟫_ℂ * ⟪v x, w'⟫_ℂ ∂μ = ⟪w, w'⟫_ℂ)
    (β : V →ₗ[ℂ] V →ₗ⋆[ℂ] M) :
    ∑ p, β (stdOrthonormalBasis ℂ V p) (stdOrthonormalBasis ℂ V p) =
      (2 : ℂ) • ∫ x, β (v x) (v x) ∂μ := by
  classical
  obtain ⟨K, hK⟩ := hb
  set e := stdOrthonormalBasis ℂ V
  have hint : ∀ j k, Integrable (fun x => ⟪v x, e k⟫_ℂ * ⟪e j, v x⟫_ℂ) μ := fun j k => by
    refine Integrable.of_bound
      ((hv.inner stronglyMeasurable_const).mul (stronglyMeasurable_const.inner hv)).aestronglyMeasurable
      (K * K) (Filter.Eventually.of_forall fun x => ?_)
    have h1 : ‖⟪v x, e k⟫_ℂ‖ ≤ K := (norm_inner_le_norm _ _).trans (by
      rw [e.norm_eq_one, mul_one]; exact hK x)
    have h2 : ‖⟪e j, v x⟫_ℂ‖ ≤ K := (norm_inner_le_norm _ _).trans (by
      rw [e.norm_eq_one, one_mul]; exact hK x)
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have hval : ∀ j k, (2 : ℂ) * ∫ x, ⟪v x, e k⟫_ℂ * ⟪e j, v x⟫_ℂ ∂μ = if j = k then 1 else 0 :=
    fun j k => by
      rw [← orthonormal_iff_ite.mp e.orthonormal j k, ← hres (e j) (e k)]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hexp : ∀ x, β (v x) (v x) =
      ∑ j, ∑ k, (⟪v x, e k⟫_ℂ * ⟪e j, v x⟫_ℂ) • β (e j) (e k) := fun x =>
    LaughlinGap.PairAux.form_expand e β (v x) (v x)
  simp only [hexp]
  rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => (hint j k).smul_const _,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun k _ => (hint j k).smul_const _, Finset.smul_sum]
  have hk : ∀ k, (2 : ℂ) • ∫ x, (⟪v x, e k⟫_ℂ * ⟪e j, v x⟫_ℂ) • β (e j) (e k) ∂μ =
      if j = k then β (e j) (e k) else 0 := fun k => by
    rw [integral_smul_const, smul_smul, hval j k, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_ite_eq, if_pos (Finset.mem_univ j)]

/-- Exact bridge: `⟪ψ, S.D ψ⟫.re = (D.system hR hδ).T4 ψ`. -/
theorem system_D_eq_T4 {S : LaughlinSurface.SurfaceModel A} {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2) (ψ : S.F) :
    (⟪ψ, S.D ψ⟫_ℂ).re = (D.system hR hδ).T4 ψ := by
  set μ : Measure S.X := ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area
  haveI : IsFiniteMeasure μ := LaughlinSurface.JetData.isFiniteMeasure_area S _
  set b0 : S.X → S.F →L[ℂ] S.F := fun x => LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x)
  have hD_int : S.D = (2 : ℂ) • ∫ x, ContinuousLinearMap.adjoint (b0 x) * S.H * b0 x ∂μ :=
    trace_eq_integral_resV μ (D.v hR.le hδ 0) (D.v_meas hR.le hδ 0)
      (D.v_bdd hR hδ 0) (D.resV hR.le hδ) (disjointForm S.car S.T)
  have hb0_bm : LaughlinGap.BddSM b0 :=
    LaughlinGap.BddSM.conjLinear (LaughlinGap.pairAnnL S.car S.T)
      ⟨D.v_meas hR.le hδ 0, D.v_bdd hR hδ 0⟩
  have hB : LaughlinGap.BddSM fun x : S.X => ContinuousLinearMap.adjoint (b0 x) * S.H * b0 x :=
    (hb0_bm.adjoint.opMul (LaughlinGap.BddSM.const S.H)).opMul hb0_bm
  have hBψ : LaughlinGap.BddSM fun x : S.X => (ContinuousLinearMap.adjoint (b0 x) * S.H * b0 x) ψ :=
    hB.apply (LaughlinGap.BddSM.const ψ)
  have happly : S.D ψ = (2 : ℂ) • ∫ x, (ContinuousLinearMap.adjoint (b0 x) * S.H * b0 x) ψ ∂μ := by
    rw [hD_int]
    change (2 : ℂ) • ((∫ x, ContinuousLinearMap.adjoint (b0 x) * S.H * b0 x ∂μ) ψ) = _
    rw [ContinuousLinearMap.integral_apply (hB.integrable μ)]
  have h2 : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z => by simp
  rw [happly, inner_smul_right, h2, ← integral_inner (hBψ.integrable μ) ψ,
    LaughlinGap.re_integral (((LaughlinGap.BddSM.const ψ).inner hBψ).integrable μ)]
  have hterm : ∀ x : S.X, (⟪ψ, (ContinuousLinearMap.adjoint (b0 x) * S.H * b0 x) ψ⟫_ℂ).re =
      2 * ∫ y, ‖b0 y (b0 x ψ)‖ ^ 2 ∂μ := fun x => by
    change (⟪ψ, ContinuousLinearMap.adjoint (b0 x) (S.H (b0 x ψ))⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right, ← D.system_h hR hδ (b0 x ψ)]
    rfl
  simp_rw [hterm, integral_const_mul]
  change 2 * (2 * ∫ x, ∫ y, ‖b0 y (b0 x ψ)‖ ^ 2 ∂μ ∂μ) = 4 * ∫ x, ∫ y, ‖b0 y (b0 x ψ)‖ ^ 2 ∂μ ∂μ
  ring

/-- Coherent-vector integral formula for ANY two-body lift `S.E2 G` on a `JetSystem`. -/
theorem inner_E2_eq_integral {S : LaughlinSurface.SurfaceModel A} {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2)
    (G : S.V →L[ℂ] S.V) (ψ : S.F) :
    ⟪ψ, S.E2 G ψ⟫_ℂ =
      4 * ∫ x, ∫ y, ⟪D.v hR.le hδ 0 x, G (D.v hR.le hδ 0 y)⟫_ℂ *
        ⟪LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ,
          LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ⟫_ℂ
        ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area)
        ∂(ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area) := by
  set μ : Measure S.X := ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area
  haveI : IsFiniteMeasure μ := LaughlinSurface.JetData.isFiniteMeasure_area S _
  set e := stdOrthonormalBasis ℂ S.V
  set b0 : S.X → S.F →L[ℂ] S.F := fun x => LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x)
  have hker : ∀ x y : S.X, ⟪D.v hR.le hδ 0 x, G (D.v hR.le hδ 0 y)⟫_ℂ =
      ∑ p, ∑ q, ⟪D.v hR.le hδ 0 x, e p⟫_ℂ * ⟪e p, G (e q)⟫_ℂ * ⟪e q, D.v hR.le hδ 0 y⟫_ℂ := fun x y => by
    conv_lhs => rw [← e.sum_repr' (D.v hR.le hδ 0 x), ← e.sum_repr' (D.v hR.le hδ 0 y)]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  have hb : ∀ x : S.X, b0 x ψ =
      ∑ p, ⟪D.v hR.le hδ 0 x, e p⟫_ℂ • LaughlinGap.pairAnn S.car S.T (e p) ψ := fun x => by
    have h1 := LaughlinGap.PairAux.sum_inner_smul e (LaughlinGap.pairAnnL S.car S.T) (D.v hR.le hδ 0 x)
    have h2 := congrArg (fun op : S.F →L[ℂ] S.F => op ψ) h1
    simp only [FunLike.coe_sum, ContinuousLinearMap.coe_smul', Finset.sum_apply,
      Pi.smul_apply] at h2
    exact h2.symm
  have hinner : ∀ x y : S.X, ⟪b0 x ψ, b0 y ψ⟫_ℂ =
      ∑ p', ∑ q', ⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 y, e q'⟫_ℂ *
        ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q') ψ⟫_ℂ := fun x y => by
    rw [hb x, hb y, sum_inner]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  have hv_bdd : LaughlinGap.BddSM (D.v hR.le hδ 0) := ⟨D.v_meas hR.le hδ 0, D.v_bdd hR hδ 0⟩
  have hint_v : ∀ a b, Integrable (fun x : S.X => ⟪e a, D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, e b⟫_ℂ)
      μ := fun a b =>
    (((LaughlinGap.BddSM.const (e a)).inner hv_bdd).mul
      (hv_bdd.inner (LaughlinGap.BddSM.const (e b)))).integrable μ
  have hres_e : ∀ a b, 2 * ∫ x, ⟪e a, D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, e b⟫_ℂ ∂μ =
      if a = b then 1 else 0 := fun a b => by
    rw [D.resV hR.le hδ (e a) (e b), orthonormal_iff_ite.mp e.orthonormal a b]
  have hinner_y : ∀ x : S.X,
      ∫ y, ⟪D.v hR.le hδ 0 x, G (D.v hR.le hδ 0 y)⟫_ℂ * ⟪b0 x ψ, b0 y ψ⟫_ℂ ∂μ =
      (1 / 2 : ℂ) * ∑ p, ∑ q, ∑ p',
        (⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, e p⟫_ℂ) *
        (⟪e p, G (e q)⟫_ℂ *
          ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q) ψ⟫_ℂ) := by
    intro x
    have hprod : ∀ y : S.X,
        ⟪D.v hR.le hδ 0 x, G (D.v hR.le hδ 0 y)⟫_ℂ * ⟪b0 x ψ, b0 y ψ⟫_ℂ =
        ∑ p, ∑ q, ∑ p', ∑ q',
          ⟪D.v hR.le hδ 0 x, e p⟫_ℂ * ⟪e p, G (e q)⟫_ℂ * ⟪e q, D.v hR.le hδ 0 y⟫_ℂ *
          (⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 y, e q'⟫_ℂ *
            ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q') ψ⟫_ℂ) := by
      intro y
      rw [hker x y, hinner x y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => Finset.mul_sum _ _ _
    simp_rw [hprod]
    have hi : ∀ p q p' q', Integrable (fun y : S.X =>
        ⟪D.v hR.le hδ 0 x, e p⟫_ℂ * ⟪e p, G (e q)⟫_ℂ * ⟪e q, D.v hR.le hδ 0 y⟫_ℂ *
        (⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 y, e q'⟫_ℂ *
          ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q') ψ⟫_ℂ)) μ :=
      fun p q p' q' => by
        refine ((hint_v q q').const_mul (⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, e p⟫_ℂ *
          ⟪e p, G (e q)⟫_ℂ *
          ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q') ψ⟫_ℂ)).congr
          (Filter.Eventually.of_forall fun y => by ring)
    rw [integral_finset_sum _ fun p _ => integrable_finsetSum _ fun q _ =>
          integrable_finsetSum _ fun p' _ => integrable_finsetSum _ fun q' _ => hi p q p' q']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finset_sum _ fun q _ => integrable_finsetSum _ fun p' _ =>
          integrable_finsetSum _ fun q' _ => hi p q p' q', Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_finset_sum _ fun p' _ => integrable_finsetSum _ fun q' _ => hi p q p' q',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [integral_finset_sum _ fun q' _ => hi p q p' q']
    have hq' : ∀ q', ∫ y,
        ⟪D.v hR.le hδ 0 x, e p⟫_ℂ * ⟪e p, G (e q)⟫_ℂ * ⟪e q, D.v hR.le hδ 0 y⟫_ℂ *
        (⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 y, e q'⟫_ℂ *
          ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q') ψ⟫_ℂ) ∂μ =
        if q = q' then (1 / 2 : ℂ) * ((⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, e p⟫_ℂ) *
          (⟪e p, G (e q)⟫_ℂ *
            ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q') ψ⟫_ℂ))
        else 0 := fun q' => by
      have hrw : (fun y => ⟪D.v hR.le hδ 0 x, e p⟫_ℂ * ⟪e p, G (e q)⟫_ℂ * ⟪e q, D.v hR.le hδ 0 y⟫_ℂ *
          (⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 y, e q'⟫_ℂ *
            ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q') ψ⟫_ℂ)) =
          fun y => ((⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, e p⟫_ℂ) *
            (⟪e p, G (e q)⟫_ℂ *
              ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q') ψ⟫_ℂ)) *
            (⟪e q, D.v hR.le hδ 0 y⟫_ℂ * ⟪D.v hR.le hδ 0 y, e q'⟫_ℂ) := funext fun y => by ring
      rw [hrw, integral_const_mul]
      have hval := hres_e q q'
      split_ifs with hqq
      · rw [if_pos hqq] at hval
        linear_combination ((1 / 2 : ℂ) * ((⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, e p⟫_ℂ) *
          (⟪e p, G (e q)⟫_ℂ *
            ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q') ψ⟫_ℂ))) * hval
      · rw [if_neg hqq] at hval
        have hz : ∫ y, ⟪e q, D.v hR.le hδ 0 y⟫_ℂ * ⟪D.v hR.le hδ 0 y, e q'⟫_ℂ ∂μ = 0 := by
          linear_combination (1 / 2 : ℂ) * hval
        rw [hz, mul_zero]
    simp_rw [hq']
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ q)]
  have hinner_y' : ∀ x : S.X,
      ∫ y, ⟪D.v hR.le hδ 0 x, G (D.v hR.le hδ 0 y)⟫_ℂ *
        ⟪LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ,
          LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ⟫_ℂ ∂μ =
      (1 / 2 : ℂ) * ∑ p, ∑ q, ∑ p',
        (⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, e p⟫_ℂ) *
        (⟪e p, G (e q)⟫_ℂ *
          ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q) ψ⟫_ℂ) := hinner_y
  simp_rw [hinner_y']
  rw [integral_const_mul]
  have hix : ∀ p q p', Integrable (fun x : S.X =>
      (⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, e p⟫_ℂ) *
      (⟪e p, G (e q)⟫_ℂ *
        ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q) ψ⟫_ℂ)) μ :=
    fun p q p' => (hint_v p' p).mul_const _
  rw [integral_finset_sum _ fun p _ => integrable_finsetSum _ fun q _ =>
        integrable_finsetSum _ fun p' _ => hix p q p']
  have hLHS : ⟪ψ, S.E2 G ψ⟫_ℂ = ∑ p, ∑ q, ⟪e p, G (e q)⟫_ℂ *
      ⟪LaughlinGap.pairAnn S.car S.T (e p) ψ, LaughlinGap.pairAnn S.car S.T (e q) ψ⟫_ℂ := by
    unfold LaughlinSurface.SurfaceModel.E2 liftE2
    simp only [FunLike.coe_sum, ContinuousLinearMap.coe_smul', Finset.sum_apply,
      Pi.smul_apply, inner_sum, inner_smul_right, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hLHS, ← mul_assoc, show (4 : ℂ) * (1 / 2 : ℂ) = 2 by norm_num, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finset_sum _ fun q _ => integrable_finsetSum _ fun p' _ => hix p q p',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_finset_sum _ fun p' _ => hix p q p', Finset.mul_sum]
  have hp' : ∀ p', (2 : ℂ) * ∫ x,
      (⟪e p', D.v hR.le hδ 0 x⟫_ℂ * ⟪D.v hR.le hδ 0 x, e p⟫_ℂ) *
      (⟪e p, G (e q)⟫_ℂ *
        ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q) ψ⟫_ℂ) ∂μ =
      if p' = p then ⟪e p, G (e q)⟫_ℂ *
        ⟪LaughlinGap.pairAnn S.car S.T (e p') ψ, LaughlinGap.pairAnn S.car S.T (e q) ψ⟫_ℂ
      else 0 := fun p' => by
    rw [integral_mul_const, ← mul_assoc, hres_e p' p]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
  simp_rw [hp']
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ p)]

/-- Matrix element of `S.Gop` between two coherent pair vectors `v_0(x)` and `v_0(y)`. -/
lemma inner_v0_Gop_v0 {S : LaughlinSurface.SurfaceModel A} {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2) (x y : S.X) :
    ⟪D.v hR.le hδ 0 x, S.Gop (D.v hR.le hδ 0 y)⟫_ℂ =
      ⟪D.u hR.le 0 x, D.u hR.le 0 y⟫_ℂ * ⟪D.u hR.le 1 x, D.u hR.le 1 y⟫_ℂ -
        ⟪D.u hR.le 0 x, D.u hR.le 1 y⟫_ℂ * ⟪D.u hR.le 1 x, D.u hR.le 0 y⟫_ℂ := by
  set e := stdOrthonormalBasis ℂ S.V
  set u := stdOrthonormalBasis ℂ S.U
  have hG : ∀ w w' : S.V, ⟪w, S.Gop w'⟫_ℂ = (1 / 2 : ℂ) * ∑ i, ∑ j,
      ⟪w, S.T (u i) (u j)⟫_ℂ * ⟪S.T (u i) (u j), w'⟫_ℂ := fun w w' => by
    conv_lhs => rw [← e.sum_repr' w, ← e.sum_repr' w']
    rw [map_sum, sum_inner]
    have hG_mat : ∀ p q, ⟪e p, S.Gop (e q)⟫_ℂ = (1 / 2 : ℂ) * ∑ i, ∑ j,
        ⟪e p, S.T (u i) (u j)⟫_ℂ * ⟪S.T (u i) (u j), e q⟫_ℂ := fun p q => inner_pairGramOp S.T p q
    simp_rw [inner_sum, map_smul, inner_smul_left, inner_smul_right, inner_conj_symm, hG_mat]
    have hexp : ∀ i j, ⟪w, S.T (u i) (u j)⟫_ℂ * ⟪S.T (u i) (u j), w'⟫_ℂ =
        ∑ p, ∑ q, ⟪w, e p⟫_ℂ * ⟪e q, w'⟫_ℂ *
          (⟪e p, S.T (u i) (u j)⟫_ℂ * ⟪S.T (u i) (u j), e q⟫_ℂ) := fun i j => by
      have h1 : ⟪w, S.T (u i) (u j)⟫_ℂ = ∑ p, ⟪w, e p⟫_ℂ * ⟪e p, S.T (u i) (u j)⟫_ℂ := by
        conv_lhs => rw [← e.sum_repr' w]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun p _ => by rw [inner_smul_left, inner_conj_symm]
      have h2 : ⟪S.T (u i) (u j), w'⟫_ℂ = ∑ q, ⟪e q, w'⟫_ℂ * ⟪S.T (u i) (u j), e q⟫_ℂ := by
        conv_lhs => rw [← e.sum_repr' w']
        rw [inner_sum]
        refine Finset.sum_congr rfl fun q _ => by rw [inner_smul_right, mul_comm]
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hexp, Finset.mul_sum]
    rw [sum_swap22]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hG]
  have hwron : ∀ z (s t : S.U), ⟪D.v hR.le hδ 0 z, S.T s t⟫_ℂ =
      ⟪D.u hR.le 0 z, s⟫_ℂ * ⟪D.u hR.le 1 z, t⟫_ℂ -
        ⟪D.u hR.le 1 z, s⟫_ℂ * ⟪D.u hR.le 0 z, t⟫_ℂ := fun z s t => by
    rw [D.inner_v hR.le hδ, S.T_eq]
    have h1 := (D.Q (D.κ z)).jet_wronskian S.L_pos hδ (D.ζ_lt_R hR.le z)
      (S.toU s).hol (S.toU t).hol 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
      zero_lt_one, ↓reduceIte, zero_add, LaughlinGap.pairCoeff, Nat.cast_one, Nat.cast_zero,
      sub_zero, Nat.factorial_zero, Nat.factorial_one, pow_zero, mul_one, div_one,
      Real.sqrt_one, Complex.ofReal_one, one_mul, Nat.not_lt_zero, add_zero] at h1
    simp only [D.inner_u hR.le]
    exact h1
  have hwron' : ∀ z (s t : S.U), ⟪S.T s t, D.v hR.le hδ 0 z⟫_ℂ =
      ⟪s, D.u hR.le 0 z⟫_ℂ * ⟪t, D.u hR.le 1 z⟫_ℂ -
        ⟪s, D.u hR.le 1 z⟫_ℂ * ⟪t, D.u hR.le 0 z⟫_ℂ := fun z s t => by
    rw [← inner_conj_symm, hwron]
    simp only [map_sub, map_mul, inner_conj_symm]
  have hsum_u : ∀ (a b : S.U), ∑ i, ⟪a, u i⟫_ℂ * ⟪u i, b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b => by
    conv_rhs => rw [← u.sum_repr' b]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, mul_comm]
  simp_rw [hwron x, hwron' y]
  have hexp : ∀ i j,
      (⟪D.u hR.le 0 x, u i⟫_ℂ * ⟪D.u hR.le 1 x, u j⟫_ℂ -
        ⟪D.u hR.le 1 x, u i⟫_ℂ * ⟪D.u hR.le 0 x, u j⟫_ℂ) *
      (⟪u i, D.u hR.le 0 y⟫_ℂ * ⟪u j, D.u hR.le 1 y⟫_ℂ -
        ⟪u i, D.u hR.le 1 y⟫_ℂ * ⟪u j, D.u hR.le 0 y⟫_ℂ) =
      (⟪D.u hR.le 0 x, u i⟫_ℂ * ⟪u i, D.u hR.le 0 y⟫_ℂ) *
        (⟪D.u hR.le 1 x, u j⟫_ℂ * ⟪u j, D.u hR.le 1 y⟫_ℂ)
      - (⟪D.u hR.le 0 x, u i⟫_ℂ * ⟪u i, D.u hR.le 1 y⟫_ℂ) *
        (⟪D.u hR.le 1 x, u j⟫_ℂ * ⟪u j, D.u hR.le 0 y⟫_ℂ)
      - (⟪D.u hR.le 1 x, u i⟫_ℂ * ⟪u i, D.u hR.le 0 y⟫_ℂ) *
        (⟪D.u hR.le 0 x, u j⟫_ℂ * ⟪u j, D.u hR.le 1 y⟫_ℂ)
      + (⟪D.u hR.le 1 x, u i⟫_ℂ * ⟪u i, D.u hR.le 1 y⟫_ℂ) *
        (⟪D.u hR.le 0 x, u j⟫_ℂ * ⟪u j, D.u hR.le 0 y⟫_ℂ) :=
    fun i j => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hsum_u]
  ring

/-- Exact bridge: `⟪ψ, S.E2 S.Gop ψ⟫.re = (D.system hR hδ).T2 ψ`. -/
theorem system_E2G_eq_T2 {S : LaughlinSurface.SurfaceModel A} {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2) (ψ : S.F) :
    (⟪ψ, S.E2 S.Gop ψ⟫_ℂ).re = (D.system hR hδ).T2 ψ := by
  set μ : Measure S.X := ENNReal.ofReal (S.L ^ 2 / (2 * Real.pi)) • S.area
  haveI : IsFiniteMeasure μ := LaughlinSurface.JetData.isFiniteMeasure_area S _
  rw [inner_E2_eq_integral D hR hδ S.Gop ψ]
  simp_rw [inner_v0_Gop_v0 D hR hδ]
  have hfst : Measurable (Prod.fst : S.X × S.X → S.X) := measurable_fst
  have hsnd : Measurable (Prod.snd : S.X × S.X → S.X) := measurable_snd
  have hu : ∀ j, LaughlinGap.BddSM (D.u hR.le j) := fun j => ⟨D.u_meas hR.le j, D.u_bdd hR j⟩
  have hK : ∀ i j, LaughlinGap.BddSM fun p : S.X × S.X => ⟪D.u hR.le i p.1, D.u hR.le j p.2⟫_ℂ :=
    fun i j => ((hu i).comp hfst).inner ((hu j).comp hsnd)
  have hb : LaughlinGap.BddSM fun x : S.X => LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ :=
    (LaughlinGap.BddSM.conjLinear (LaughlinGap.pairAnnL S.car S.T)
      ⟨D.v_meas hR.le hδ 0, D.v_bdd hR hδ 0⟩).apply (LaughlinGap.BddSM.const ψ)
  have hF : LaughlinGap.BddSM fun p : S.X × S.X =>
      (⟪D.u hR.le 0 p.1, D.u hR.le 0 p.2⟫_ℂ * ⟪D.u hR.le 1 p.1, D.u hR.le 1 p.2⟫_ℂ -
        ⟪D.u hR.le 0 p.1, D.u hR.le 1 p.2⟫_ℂ * ⟪D.u hR.le 1 p.1, D.u hR.le 0 p.2⟫_ℂ) *
        ⟪LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 p.1) ψ,
          LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 p.2) ψ⟫_ℂ :=
    (((hK 0 0).mul (hK 1 1)).sub ((hK 0 1).mul (hK 1 0))).mul
      ((hb.comp hfst).inner (hb.comp hsnd))
  have hint_y : ∀ x : S.X, Integrable (fun y : S.X =>
      (⟪D.u hR.le 0 x, D.u hR.le 0 y⟫_ℂ * ⟪D.u hR.le 1 x, D.u hR.le 1 y⟫_ℂ -
        ⟪D.u hR.le 0 x, D.u hR.le 1 y⟫_ℂ * ⟪D.u hR.le 1 x, D.u hR.le 0 y⟫_ℂ) *
        ⟪LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ,
          LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ⟫_ℂ) μ := fun x =>
    (hF.comp (g := fun y => (x, y)) measurable_prodMk_left).integrable μ
  have hint_x : Integrable (fun x : S.X => ∫ y,
      (⟪D.u hR.le 0 x, D.u hR.le 0 y⟫_ℂ * ⟪D.u hR.le 1 x, D.u hR.le 1 y⟫_ℂ -
        ⟪D.u hR.le 0 x, D.u hR.le 1 y⟫_ℂ * ⟪D.u hR.le 1 x, D.u hR.le 0 y⟫_ℂ) *
        ⟪LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ,
          LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ⟫_ℂ ∂μ) μ :=
    (hF.integrable (μ.prod μ)).integral_prod_left
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    LaughlinGap.re_integral hint_x]
  have heq : ∫ x, (∫ y,
      (⟪D.u hR.le 0 x, D.u hR.le 0 y⟫_ℂ * ⟪D.u hR.le 1 x, D.u hR.le 1 y⟫_ℂ -
        ⟪D.u hR.le 0 x, D.u hR.le 1 y⟫_ℂ * ⟪D.u hR.le 1 x, D.u hR.le 0 y⟫_ℂ) *
        ⟪LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ,
          LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ⟫_ℂ ∂μ).re ∂μ =
      ∫ x, ∫ y,
        ((⟪D.u hR.le 0 x, D.u hR.le 0 y⟫_ℂ * ⟪D.u hR.le 1 x, D.u hR.le 1 y⟫_ℂ -
          ⟪D.u hR.le 0 x, D.u hR.le 1 y⟫_ℂ * ⟪D.u hR.le 1 x, D.u hR.le 0 y⟫_ℂ) *
          ⟪LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 x) ψ,
            LaughlinGap.pairAnn S.car S.T (D.v hR.le hδ 0 y) ψ⟫_ℂ).re ∂μ ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => LaughlinGap.re_integral (hint_y x))
  rw [heq]
  rfl

/-- `S.H` is self-adjoint, so `(⟪ψ, (S.H * S.H) ψ⟫_ℂ).re = ‖S.H ψ‖ ^ 2`. -/
lemma re_inner_H_sq (S : LaughlinSurface.SurfaceModel A) (ψ : S.F) :
    (⟪ψ, (S.H * S.H) ψ⟫_ℂ).re = ‖S.H ψ‖ ^ 2 := by
  have hH_sa : ContinuousLinearMap.adjoint S.H = S.H := by
    unfold LaughlinSurface.SurfaceModel.H LaughlinGap.hamiltonian
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  change (⟪ψ, S.H (S.H ψ)⟫_ℂ).re = _
  rw [← ContinuousLinearMap.adjoint_inner_left, hH_sa]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (S.H ψ)

/-- Exact bridge: `⟪ψ, S.E3C ψ⟫.re = (D.system hR hδ).T3 ψ`. -/
theorem system_E3C_eq_T3 {S : LaughlinSurface.SurfaceModel A} {R δ : ℝ}
    (D : LaughlinSurface.JetData S R δ) (hR : 1 < R) (hδ : δ ≤ 1 / 2) (ψ : S.F) :
    (⟪ψ, S.E3C ψ⟫_ℂ).re = (D.system hR hδ).T3 ψ := by
  have h1 := congrArg (fun op : S.F →L[ℂ] S.F => (⟪ψ, op ψ⟫_ℂ).re) (surface_normal_ordering_proof S)
  simp only [add_apply, inner_add_right, Complex.add_re] at h1
  rw [re_inner_H_sq S ψ, system_E2G_eq_T2 D hR hδ ψ, system_D_eq_T4 D hR hδ ψ] at h1
  have h2 : ‖S.H ψ‖ ^ 2 = (D.system hR hδ).T2 ψ + (D.system hR hδ).T3 ψ + (D.system hR hδ).T4 ψ := by
    have h2' := (D.system hR hδ).normSq_H ψ
    rwa [D.system_H hR hδ] at h2'
  linarith

open Classical in
/-- Pointwise algebraic Corollary 2 (`cor:pair`): any gap bound `c H + (1/14) D ≤ H²`
gives the pair-removal probability identity, mean energy identity, and `≤ 14 (E - c)` bound. -/
theorem corollary_2_of_gap {S : LaughlinSurface.SurfaceModel A} {c : ℝ}
    (hgap : ∀ ψ : S.F, c * (⟪ψ, S.H ψ⟫_ℂ).re + (1 / 14 : ℝ) * (⟪ψ, S.D ψ⟫_ℂ).re ≤ ‖S.H ψ‖ ^ 2)
    {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℂ S.V)
    (ψ : S.F) (E : ℝ) (hψ : ‖ψ‖ = 1) (hE : 0 < E) (heig : S.H ψ = (E : ℂ) • ψ) :
    let B := fun m : ι => LaughlinGap.pairAnn S.car S.T (e m)
    let prob := fun m : ι => ‖B m ψ‖ ^ 2 / E
    let remE := fun m : ι =>
      if B m ψ = 0 then (0 : ℝ)
      else (⟪((‖B m ψ‖⁻¹ : ℝ) : ℂ) • B m ψ,
              S.H (((‖B m ψ‖⁻¹ : ℝ) : ℂ) • B m ψ)⟫_ℂ).re
    (∑ m, prob m = 1) ∧
    (∑ m, prob m * remE m = (⟪ψ, S.D ψ⟫_ℂ).re / E) ∧
    (∑ m, prob m * remE m ≤ 14 * (E - c)) := by
  intro B prob remE
  have hH_re : (⟪ψ, S.H ψ⟫_ℂ).re = E := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    simp
  have hH_norm : ‖S.H ψ‖ ^ 2 = E ^ 2 := by
    rw [heig, norm_smul, Complex.norm_real, Real.norm_of_nonneg hE.le, hψ, mul_one]
  have hsum_B : ∑ m, ‖B m ψ‖ ^ 2 = E := by
    have hH := LaughlinGap.hamiltonian_eq S.car S.T e
    have h2 : (⟪ψ, S.H ψ⟫_ℂ).re = ∑ m, ‖B m ψ‖ ^ 2 := by
      change (⟪ψ, LaughlinGap.hamiltonian S.car S.T ψ⟫_ℂ).re = _
      rw [hH]
      simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum,
        mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
      exact Finset.sum_congr rfl fun m _ => inner_self_eq_norm_sq (𝕜 := ℂ) (B m ψ)
    linarith
  have hprob : ∑ m, prob m = 1 := by
    simp only [prob, ← Finset.sum_div, hsum_B, div_self hE.ne']
  have hmean_term : ∀ m, prob m * remE m =
      (⟪B m ψ, S.H (B m ψ)⟫_ℂ).re / E := by
    intro m
    simp only [prob, remE]
    split_ifs with h0
    · simp [h0]
    · have hn : 0 < ‖B m ψ‖ := norm_pos_iff.2 h0
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      field_simp [hn.ne', hE.ne']
  have hD_re : (⟪ψ, S.D ψ⟫_ℂ).re = ∑ m, (⟪B m ψ, S.H (B m ψ)⟫_ℂ).re := by
    have hD : S.D = ∑ m, ContinuousLinearMap.adjoint (B m) * S.H * B m :=
      LaughlinGap.PairAux.trace_basis (stdOrthonormalBasis ℂ S.V) e (disjointForm S.car S.T)
    rw [hD]
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum,
      mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
  have hmean : ∑ m, prob m * remE m = (⟪ψ, S.D ψ⟫_ℂ).re / E := by
    simp_rw [hmean_term]
    rw [← Finset.sum_div, hD_re]
  refine ⟨hprob, hmean, ?_⟩
  have hg := hgap ψ
  rw [hH_re, hH_norm] at hg
  rw [hmean, div_le_iff₀ hE]
  nlinarith

end Surface

end SeidelTang
