-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LaughlinDefs
public import LaughlinGap.Setup
public import LaughlinGap.Coeff
public import LaughlinGap.Forms
public import LaughlinGap.FockSpace
public import LaughlinSurface.FamilyGeom

@[expose] public section

/-!
# Definitions for The Seidel--Tang Exchange Estimates on Closed Surfaces

All new definitions and typed Named Input structures for the theorems, corollary, and lemmas
of *The Seidel--Tang exchange estimates on closed surfaces* (version 1).

* `cT`: the two-field gap constant `8292073 / 774918144` (`> 1 / 94`).
* `ell k a`: the Seidel--Tang exchange coefficients `[z^a] (z + 1/2)^k / (1 + z/2)^(k+1)`.
* `disjointPairs` / `SurfaceModel.D`: the disjoint-pair operator `D = ∑_p B_p^* H B_p`.
* `TensorVU`, `liftE2`, `liftE3`, `pairGramOp`, `exchangeOpC`: the exact lifts `ℰ₂`, `ℰ₃`
  and normal-ordering operators `G`, `C` on `V` and `V ⊗ U`.
* `TwoFieldData`, `TwoFieldPlanarInput`, `SeidelTangTwoFieldInput`: typed Named Input
  structures for the quoted planar two-field inputs `(4.1)–(4.4)` of Seidel--Tang
  (v0.3-draft, §1 and Appendices A, C).
-/

open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Complex Finset

noncomputable section

namespace SeidelTang

/-- The two-field planar gap constant `c_T = 8292073 / 774918144`. -/
def cT : ℝ := 8292073 / 774918144

/-- The exchange coefficients `ℓ_{k,a} = [z^a] (z + 1/2)^k / (1 + z/2)^(k+1)` of `(3.1)`. -/
def ell (k a : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min k a + 1),
    (Nat.choose k j : ℝ) * (Nat.choose (k + a - j) k : ℝ) *
      (1 / 2 : ℝ) ^ (k - j) * (-1 / 2 : ℝ) ^ (a - j)

/-- The planar relative-level-`k` pair coefficient `(-1)^(k-i) √(k! / (2^k i! (k-i)!))`. -/
def swapCoeff (k i : ℕ) : ℝ :=
  if i ≤ k then
    (-1 : ℝ) ^ (k - i) *
      √((k.factorial : ℝ) / ((2 : ℝ) ^ k * (i.factorial : ℝ) * ((k - i).factorial : ℝ)))
  else 0

/-! ## Disjoint-pair operator `D` and exact lifts `ℰ₂`, `ℰ₃` -/

section Operators

variable {U V F : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The disjoint-pair operator `D = ∑_p B_p^* H B_p = ∑_{p,r} (B_r B_p)^* (B_r B_p)`. -/
def disjointPairs (C : LaughlinGap.CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) : F →L[ℂ] F :=
  ∑ m, ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T (stdOrthonormalBasis ℂ V m)) *
    LaughlinGap.hamiltonian C T * LaughlinGap.pairAnn C T (stdOrthonormalBasis ℂ V m)

/-- Concrete Hilbert-space model of `V ⊗ U` in the standard orthonormal bases of `V` and `U`. -/
abbrev TensorVU (V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] : Type :=
  EuclideanSpace ℂ (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ U))

/-- The standard basis vector `e_p ⊗ e_r` in `TensorVU V U`. -/
def basisVU (p : Fin (Module.finrank ℂ V)) (r : Fin (Module.finrank ℂ U)) : TensorVU V U :=
  EuclideanSpace.single (p, r) (1 : ℂ)

/-- The two-body lift `ℰ₂(G) = ∑_{p,q} ⟪e_p, G e_q⟫ B_p^* B_q` for `G : V →L[ℂ] V`. -/
def liftE2 (C : LaughlinGap.CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V) (G : V →L[ℂ] V) : F →L[ℂ] F :=
  ∑ p, ∑ q, ⟪stdOrthonormalBasis ℂ V p, G (stdOrthonormalBasis ℂ V q)⟫_ℂ •
    (ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T (stdOrthonormalBasis ℂ V p)) *
      LaughlinGap.pairAnn C T (stdOrthonormalBasis ℂ V q))

/-- The three-body lift `ℰ₃(M) = ∑_{p,r,q,s} ⟪e_p ⊗ e_r, M (e_q ⊗ e_s)⟫ (a_r B_p)^* (a_s B_q)`
for `M : TensorVU V U →L[ℂ] TensorVU V U`. -/
def liftE3 (C : LaughlinGap.CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V)
    (M : TensorVU V U →L[ℂ] TensorVU V U) : F →L[ℂ] F :=
  ∑ p, ∑ r, ∑ q, ∑ s,
    ⟪basisVU (V := V) (U := U) p r, M (basisVU (V := V) (U := U) q s)⟫_ℂ •
      (ContinuousLinearMap.adjoint
          (C.a (stdOrthonormalBasis ℂ U r) * LaughlinGap.pairAnn C T (stdOrthonormalBasis ℂ V p)) *
        (C.a (stdOrthonormalBasis ℂ U s) * LaughlinGap.pairAnn C T (stdOrthonormalBasis ℂ V q)))

/-- The Gram operator `G = J^* J = T T^*` on `V`, with matrix entries
`⟪e_p, G e_q⟫ = ½ ∑_{i,j} ⟪e_p, T e_i e_j⟫ ⟪T e_i e_j, e_q⟫`. -/
def pairGramOp (T : U →ₗ[ℂ] U →ₗ[ℂ] V) : V →L[ℂ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        ∑ p, (∑ q, ((1 / 2 : ℂ) * ∑ i, ∑ j,
          ⟪stdOrthonormalBasis ℂ V p, T (stdOrthonormalBasis ℂ U i) (stdOrthonormalBasis ℂ U j)⟫_ℂ *
          ⟪T (stdOrthonormalBasis ℂ U i) (stdOrthonormalBasis ℂ U j), stdOrthonormalBasis ℂ V q⟫_ℂ) *
          ⟪stdOrthonormalBasis ℂ V q, v⟫_ℂ) • stdOrthonormalBasis ℂ V p
      map_add' := fun v w => by
        simp only [inner_add_right, mul_add, Finset.sum_add_distrib, add_smul]
      map_smul' := fun c v => by
        simp only [inner_smul_right, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        ring }

/-- The three-body normal-ordering operator `C = W_3^* W_3 - G ⊗ I` on `TensorVU V U`,
with matrix entries `- ∑_k ⟪e_p, T e_k e_s⟫ ⟪T e_k e_r, e_q⟫`. -/
def exchangeOpC (T : U →ₗ[ℂ] U →ₗ[ℂ] V) : TensorVU V U →L[ℂ] TensorVU V U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        WithLp.toLp 2 fun pr =>
          ∑ q, ∑ s,
            (-(∑ k,
              ⟪stdOrthonormalBasis ℂ V pr.1,
                T (stdOrthonormalBasis ℂ U k) (stdOrthonormalBasis ℂ U s)⟫_ℂ *
              ⟪T (stdOrthonormalBasis ℂ U k) (stdOrthonormalBasis ℂ U pr.2),
                stdOrthonormalBasis ℂ V q⟫_ℂ)) * x.ofLp (q, s)
      map_add' := fun x y => by
        ext pr
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext pr
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring }

end Operators

/-! ## Surface-model shorthand -/

section SurfaceOps

variable {A : ℝ}

/-- The disjoint-pair operator `D = ∑_p B_p^* H B_p` on a `SurfaceModel A`. -/
def _root_.LaughlinSurface.SurfaceModel.D (S : LaughlinSurface.SurfaceModel A) : S.F →L[ℂ] S.F :=
  disjointPairs S.car S.T

/-- The two-body lift `ℰ₂(G)` on a `SurfaceModel A`. -/
def _root_.LaughlinSurface.SurfaceModel.E2 (S : LaughlinSurface.SurfaceModel A) (G : S.V →L[ℂ] S.V) : S.F →L[ℂ] S.F :=
  liftE2 S.car S.T G

/-- The three-body lift `ℰ₃(M)` on a `SurfaceModel A`. -/
def _root_.LaughlinSurface.SurfaceModel.E3 (S : LaughlinSurface.SurfaceModel A)
    (M : TensorVU S.V S.U →L[ℂ] TensorVU S.V S.U) : S.F →L[ℂ] S.F :=
  liftE3 S.car S.T M

/-- The Gram operator `G = J^* J` on `S.V`. -/
def _root_.LaughlinSurface.SurfaceModel.Gop (S : LaughlinSurface.SurfaceModel A) : S.V →L[ℂ] S.V :=
  pairGramOp S.T

/-- The three-body normal-ordering operator `C = W_3^* W_3 - G ⊗ I` on `V ⊗ U`. -/
def _root_.LaughlinSurface.SurfaceModel.Cop (S : LaughlinSurface.SurfaceModel A) :
    TensorVU S.V S.U →L[ℂ] TensorVU S.V S.U :=
  exchangeOpC S.T

/-- The three-body lifted operator `ℰ₃(C)` on `S.F`. -/
def _root_.LaughlinSurface.SurfaceModel.E3C (S : LaughlinSurface.SurfaceModel A) : S.F →L[ℂ] S.F :=
  S.E3 S.Cop

end SurfaceOps

/-! ## Jet-system four-body form -/

section JetOps

/-- The four-body truncated disjoint-pair form `P = ∑_{d=1}^{16} ℰ₄(R_d[χ])` on a `JetSystem`. -/
def fourBodyP (S : LaughlinGap.JetSystem) (ψ : S.F) : ℝ :=
  ∑ d ∈ Finset.Icc 1 16, 4 * ∫ x, ‖S.Om d d 1 x ψ‖ ^ 2 ∂S.μ

end JetOps

/-! ## Two-field planar data and typed Named Input for Seidel--Tang `[3]` -/

/-- Finite-jet structure `(4.1)` of the two fields `Q_0, Q_2` (`t = 0, 2`) from Seidel--Tang
`[3, (T.1), (T.4)]`, with `t + j + m ≤ 16` for all `j, m ∈ I_t`. -/
structure TwoFieldData where
  b : Bool → ℝ
  I : Bool → Finset ℕ
  α : Bool → ℕ → ℕ → ℝ
  deg_le : ∀ t, ∀ j ∈ I t, ∀ m ∈ I t, (if t then 2 else 0) + j + m ≤ 16

namespace TwoFieldData

/-- Field index `t ∈ {0, 2}`. -/
def tval (t : Bool) : ℕ := if t then 2 else 0

/-- Padded coefficient `α_{t,j,p}` (zero outside `j ∈ I_t` and `p ≤ t + j`). -/
def al (d : TwoFieldData) (t : Bool) (j p : ℕ) : ℝ :=
  if j ∈ d.I t ∧ p ≤ tval t + j then d.α t j p else 0

/-- Three-body coupling projection `X_t(z, T) = ∑_{p ≤ T} α_{t, T-t, p} s_3(z, T, p)`. -/
def Xcoeff (d : TwoFieldData) (t : Bool) (z T : ℕ) : ℝ :=
  if tval t ≤ T then
    ∑ p ∈ Finset.range (T + 1), d.al t (T - tval t) p * LaughlinGap.s3 z T p
  else 0

/-- Planar center-averaged three-body coefficient at relative level `a` (with factor `2/3`). -/
def planarTrimer (d : TwoFieldData) (a : ℕ) : ℝ :=
  (2 / 3 : ℝ) * ∑ t : Bool, ∑ T ∈ Finset.range 17,
    (2 * d.b t * LaughlinGap.s3 a T (tval t) * d.Xcoeff t a T + d.Xcoeff t a T ^ 2)

/-- Planar four-body matrix `M_D(r, s)` (with center partial trace factor `2/4 = 1/2`). -/
def M (d : TwoFieldData) (D r s : ℕ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ t : Bool, ∑ j ∈ d.I t, ∑ m ∈ d.I t,
    ∑ p ∈ Finset.range (tval t + j + 1), ∑ q ∈ Finset.range (tval t + m + 1),
      d.al t j p * d.al t m q *
        (LaughlinGap.s4 D r p (tval t + j - p) m * LaughlinGap.s4 D s q (tval t + m - q) j)

/-- Surface field operator `Q_t(x)` on a `JetSystem`. -/
def field (d : TwoFieldData) (S : LaughlinGap.JetSystem) (t : Bool) (x : S.X) : S.F →L[ℂ] S.F :=
  (d.b t : ℂ) • S.b (tval t) x +
    ∑ j ∈ d.I t, ∑ p ∈ Finset.range (tval t + j + 1),
      (d.al t j p : ℂ) •
        (ContinuousLinearMap.adjoint (S.c j x) * S.c (tval t + j - p) x * S.b p x)

/-- Surface sum-of-squares form `S_X = 2 ∫ (‖Q_0(x) ψ‖² + ‖Q_2(x) ψ‖²) dμ(x)`. -/
def SX (d : TwoFieldData) (S : LaughlinGap.JetSystem) (ψ : S.F) : ℝ :=
  2 * ∑ t : Bool, ∫ x, ‖d.field S t x ψ‖ ^ 2 ∂S.μ

/-- Surface four-body form `R_X = ∑_{D=1}^{16} ℰ₄(R_D[M_D])`. -/
def RX (d : TwoFieldData) (S : LaughlinGap.JetSystem) (ψ : S.F) : ℝ :=
  ∑ D ∈ Finset.Icc 1 16, 4 * ∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
    d.M D r s * ∫ x, (⟪S.Om D D r x ψ, S.Om D D s x ψ⟫_ℂ).re ∂S.μ

/-- Planar four-body inequality `(4.3)`: `𝒲_D (c4 · χ - M_D) 𝒲_D^* ≥ 0` on alternating quartets
for every `1 ≤ D ≤ 16`. -/
def PlanarFourBody (d : TwoFieldData) (c4 : ℝ) : Prop :=
  ∀ D ∈ Finset.Icc 1 16, ∀ v : ℕ × ℕ × ℕ × ℕ → ℂ,
    0 ≤ (∑ r ∈ LaughlinGap.odds D, ∑ s ∈ LaughlinGap.odds D,
      (((if r = 1 ∧ s = 1 then c4 else 0) - d.M D r s : ℝ) : ℂ) *
        conj (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D r A : ℂ) * v A) *
        (∑ A ∈ LaughlinGap.quads D, (LaughlinGap.W4 D s A : ℂ) * v A)).re

end TwoFieldData

/-- Typed Named Input structure for the planar two-field inputs of
Seidel and Tang (`v0.3-draft`, §1 and Appendices A, C; `doi:10.5281/zenodo.24770781`),
with `(4.3)` stated in the block-matrix form `PlanarFourBody c4_val` from the Proof of Lemma 5
and the `[ST, §1.3]` exchange weight decay `t_decay` (from which weighted summability
`∑ (k+1)^2 t_k < ∞` is proved in Lean as `TwoFieldPlanarInput.t_summable`). -/
structure TwoFieldPlanarInput (h_val c4_val B_val : ℝ) where
  data : TwoFieldData
  h_eq : data.b false ^ 2 + data.b true ^ 2 = h_val
  σ : ℕ → ℝ
  σ_vanish : ∀ a, 9 < a → σ a = 0
  trimer_planar : ∀ a, data.planarTrimer a = -σ a
  quartet_planar : data.PlanarFourBody c4_val
  t_w : ℕ → ℝ
  t_nonneg : ∀ k, 0 ≤ t_w k
  t_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, t_w k ≤ C * ((k : ℝ) + 1) ^ 10 * (1 / 2 : ℝ) ^ k
  B_eq : ∑' k : ℕ, t_w k = B_val
  scalar_budget : ∀ a : ℕ, a ≠ 0 → a ≠ 1 → a ≠ 3 →
    0 ≤ LaughlinGap.q3 a + σ a + ∑' k : ℕ, t_w k * ell k a

/-- The exact Seidel--Tang two-field planar inputs `(4.2)–(4.4)` with
`h = 3691/4096`, four-body constant `13/14`, and exchange budget `B = 16682/189189`
(`1 - h - B = c_T = 8292073/774918144`). -/
abbrev SeidelTangTwoFieldInput : Type :=
  TwoFieldPlanarInput (3691 / 4096) (13 / 14) (16682 / 189189)

end SeidelTang
