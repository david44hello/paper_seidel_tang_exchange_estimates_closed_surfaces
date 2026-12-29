-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SeidelTangDefs
public import SeidelTang.EllCauchy
public import SeidelTang.Algebra
public import SeidelTang.SurfaceBridge
public import SeidelTang.Exchange
public import SeidelTang.TwoField
public import SeidelTang.ChartSwapMain

@[expose] public section

/-!
# Statements for The Seidel–Tang Exchange Estimates on Closed Surfaces

Every numbered theorem, corollary, and lemma of version 1 of
*The Seidel–Tang exchange estimates on closed surfaces*:

* `theorem_1_magnetic_gap` / `theorem_1_gap_one_over_94` / `theorem_1_compact_family` /
  `theorem_1_eventual_gap`: Theorem 1 (`thm:gap`) and the auxiliary sequence remark (`b_L → 1`).
* `corollary_2_pair_removal` (together with pointwise `corollary_2_of_gap` from
  `SeidelTang.Algebra`): Corollary 2 (`cor:pair`).
* `theorem_3_exchange`, `ell_generating_hasSum`, `q3_eq_neg_two_mul_ell_one`, and
  `cauchy_ell_sum_bound`: Theorem 3 (`thm:exchange`), `(3.1)`, and its Cauchy contour estimate.
* `lemma_4_swap`: Lemma 4 (`lem:swap`).
* `lemma_5_four_body_P_le_D` and `lemma_5_four`: Lemma 5 (`lem:four`) and its pure
  curved-surface passage from `P` to `D`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex Filter

noncomputable section

namespace SeidelTang

/-! ## Arithmetic & Generating Function Statements -/

/-- Exact rational identity `1 - h - B = c_T` from Section 4 (no extra hypotheses). -/
theorem one_sub_h_sub_B_eq_cT :
    (1 : ℝ) - 3691 / 4096 - 16682 / 189189 = cT := by
  unfold cT; norm_num

/-- In particular `c = 1 / 94` satisfies `1 / 94 < c_T` (no extra hypotheses). -/
theorem one_over_94_lt_cT : (1 / 94 : ℝ) < cT := by
  unfold cT; norm_num

/-- Generating function `(3.1)` for the exchange coefficients `ℓ_{k,a}` for every `k : ℕ` and
`z : ℂ` with `‖z‖ < 2`. -/
theorem ell_generating_hasSum (k : ℕ) {z : ℂ} (hz : ‖z‖ < 2) :
    HasSum (fun a : ℕ => (ell k a : ℂ) * z ^ a)
      ((z + 1 / 2) ^ k / (1 + z / 2) ^ (k + 1)) :=
  ell_generating_hasSum_proof k hz

/-- Relation `q_a = -2 ℓ_{1,a}` (`(T.3)`) for every `a : ℕ`. -/
theorem q3_eq_neg_two_mul_ell_one (a : ℕ) :
    LaughlinGap.q3 a = -2 * ell 1 a :=
  q3_eq_neg_two_mul_ell_one_proof a

/-- Cauchy contour estimate from the proof of Theorem 3 for every `k : ℕ`:
`∑_{a ≥ 0} (a + 1) |ℓ_{k,a}| ≤ 4 e^3 (k + 3)^2`. -/
theorem cauchy_ell_sum_bound (k : ℕ) :
    Summable (fun a : ℕ => ((a : ℝ) + 1) * |ell k a|) ∧
      ∑' a : ℕ, ((a : ℝ) + 1) * |ell k a| ≤ 4 * Real.exp 3 * ((k : ℝ) + 3) ^ 2 :=
  cauchy_ell_sum_bound_proof k

/-! ## Exact Algebraic Identities for `H`, `D`, `ℰ₂`, `ℰ₃` -/

/-- Basis independence and double-sum identity `D = ∑_{p,r} (B_r B_p)^* (B_r B_p)` for any
finite-dimensional complex inner product spaces `U`, `V`, complete Hilbert space `F`,
`CAR` representation `C : LaughlinGap.CAR U F`, pair map `T : U →ₗ[ℂ] U →ₗ[ℂ] V`,
finite index type `ι`, and orthonormal basis `e : OrthonormalBasis ι ℂ V`. -/
theorem disjointPairs_eq_double_sum {U V F ι : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [Fintype ι] (C : LaughlinGap.CAR U F) (T : U →ₗ[ℂ] U →ₗ[ℂ] V)
    (e : OrthonormalBasis ι ℂ V) :
    disjointPairs C T =
      ∑ p, ∑ r,
        ContinuousLinearMap.adjoint (LaughlinGap.pairAnn C T (e r) * LaughlinGap.pairAnn C T (e p)) *
          (LaughlinGap.pairAnn C T (e r) * LaughlinGap.pairAnn C T (e p)) :=
  disjointPairs_eq_double_sum_proof C T e

/-- Normal ordering identity `(2.1)`: `H² = ℰ₂(G) + ℰ₃(C) + D` on any `S : SurfaceModel A`. -/
theorem surface_normal_ordering {A : ℝ} (S : LaughlinSurface.SurfaceModel A) :
    S.H * S.H = S.E2 S.Gop + S.E3C + S.D :=
  surface_normal_ordering_proof S

/-! ## Lemma 4 (`lem:swap`) -/

/-- **Lemma 4 (`lem:swap`).** Given the `L²` `∂̄`-estimate `F2 : LaughlinSurface.DbarL2Estimate`
(Demailly VIII, Theorem 4.5), geometry bound `A : ℝ`, and relative level `k : ℕ`, constructs a
fixed (`ε, m`-independent) family of operators `Gk` on `S.V` and `Mk` on `TensorVU S.V S.U`
(for every `S : SurfaceModel A` and jet data `D : JetData S R δ` with `1 < R`, `δ ≤ 1/2`)
satisfying unconditional positivity `ℰ₂(Gk) - ℰ₃(Mk) ≥ 0` on all `ψ : S.F`, such that for every
`ε > 0` there is `m₀ : ℕ` so that for every `m ≥ m₀` there exist `R > 1`, `δ ≤ 1/2`, `L₀ ≥ 1`,
`δ₀ > 0` for which every `S : SurfaceModel A` with `L₀ ≤ S.L` and `S.Near δ₀` admits `JetData`
with `‖Gk - 1‖ ≤ ε` and `|⟨ψ, ℰ₃(Mk) ψ⟩.re - ∑_{a ≤ m} ℓ_{k,a} J_a^X(ψ)| ≤ ε ⟨ψ, H ψ⟩.re`. -/
theorem lemma_4_swap (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ) (k : ℕ) :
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
                      ε * (⟪ψ, S.H ψ⟫_ℂ).re) :=
  lemma_4_swap_proof F2 A k

/-! ## Theorem 3 (`thm:exchange`) -/

/-- **Theorem 3 (`thm:exchange`).** Given `F2 : LaughlinSurface.DbarL2Estimate`, geometry bound
`A : ℝ`, nonnegative weights `t : ℕ → ℝ` (`ht0 : ∀ k, 0 ≤ t k`) with weighted summability
`ht_sum : Summable (fun k => ((k : ℝ) + 1) ^ 2 * t k)`, `u : ℝ`, finitely supported `f : ℕ →₀ ℝ`
satisfying `hpos : ∀ a, a ≠ 0 → a ≠ 1 → a ≠ 3 → 0 ≤ u * q3 a + f a + ∑' k, t k * ell k a`,
and `hε : 0 < ε`, produces `R > 1`, `δ ≤ 1/2`, `L₀ ≥ 1`, `δ₀ > 0` such that on every
`S : SurfaceModel A` with `L₀ ≤ S.L` and `S.Near δ₀`, `JetData S R δ` is nonempty and
`-((∑' k, t k) + ε) ⟨ψ, H ψ⟩.re ≤ u ⟨ψ, ℰ₃(C) ψ⟩.re + ∑_{a ∈ f.support} f a * r3 a ψ`. -/
theorem theorem_3_exchange (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ)
    (t : ℕ → ℝ) (ht0 : ∀ k, 0 ≤ t k)
    (ht_sum : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * t k)
    (u : ℝ) (f : ℕ →₀ ℝ)
    (hpos : ∀ a : ℕ, a ≠ 0 → a ≠ 1 → a ≠ 3 →
      0 ≤ u * LaughlinGap.q3 a + f a + ∑' k : ℕ, t k * ell k a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R δ L₀ δ₀ : ℝ) (hR : 1 < R) (hδ : δ ≤ 1 / 2),
      1 ≤ L₀ ∧ 0 < δ₀ ∧
      ∀ S : LaughlinSurface.SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
        Nonempty (LaughlinSurface.JetData S R δ) ∧
        ∀ D : LaughlinSurface.JetData S R δ, ∀ ψ : S.F,
          -((∑' k : ℕ, t k) + ε) * (⟪ψ, S.H ψ⟫_ℂ).re ≤
            u * (⟪ψ, S.E3C ψ⟫_ℂ).re +
              ∑ a ∈ f.support, f a * (D.system hR hδ).r3 a ψ := by
  let PF := mkPlanarFamily F2 A
  obtain ⟨q, hq⟩ := (theorem_3_exchange_at_pf PF (fun k {η} hη => lemma_4_swap_at_pf PF k hη)
    t ht0 ht_sum u f hpos hε).exists
  exact ⟨PF.R q, PF.δ q, PF.L₀ q, PF.δ₀ q, PF.hR q, PF.hδ q, PF.hL₀ q, PF.hδ₀ q,
    fun S hL hS => ⟨PF.nonempty_jetData q S hL hS, hq S hL hS⟩⟩

/-! ## Lemma 5 (`lem:four`) -/

/-- **Lemma 5, pure curved-surface step (`P ≤ D + ε H`).** Given
`F2 : LaughlinSurface.DbarL2Estimate`, `A : ℝ`, and `hε : 0 < ε`, produces `R > 1`, `δ ≤ 1/2`,
`L₀ ≥ 1`, `δ₀ > 0` such that on every `S : SurfaceModel A` with `L₀ ≤ S.L` and `S.Near δ₀`,
`JetData S R δ` is nonempty and `fourBodyP (D.system hR hδ) ψ ≤ ⟨ψ, S.D ψ⟩.re + ε ⟨ψ, S.H ψ⟩.re`.
Uses no Seidel–Tang planar inputs. -/
theorem lemma_5_four_body_P_le_D (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R δ L₀ δ₀ : ℝ) (hR : 1 < R) (hδ : δ ≤ 1 / 2),
      1 ≤ L₀ ∧ 0 < δ₀ ∧
      ∀ S : LaughlinSurface.SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
        Nonempty (LaughlinSurface.JetData S R δ) ∧
        ∀ D : LaughlinSurface.JetData S R δ, ∀ ψ : S.F,
          fourBodyP (D.system hR hδ) ψ ≤ (⟪ψ, S.D ψ⟫_ℂ).re + ε * (⟪ψ, S.H ψ⟫_ℂ).re :=
  lemma_5_four_body_P_le_D_proof F2 A hε

/-- **Lemma 5 (`lem:four`).** Given `F2 : LaughlinSurface.DbarL2Estimate`, `A : ℝ`,
finite-jet two-field data `d : TwoFieldData`, `hc4 : 0 ≤ c4`, the planar four-body block-matrix
hypothesis `hplan : d.PlanarFourBody c4` (`W_d (c4 χ - M_d) W_d^* ≥ 0` for `1 ≤ d ≤ 16`,
corresponding to the block reduction of `(4.3)` in the Proof of Lemma 5), and `hε : 0 < ε`,
produces `R > 1`, `δ ≤ 1/2`, `L₀ ≥ 1`, `δ₀ > 0` such that on every `S : SurfaceModel A` with
`L₀ ≤ S.L` and `S.Near δ₀`, `d.RX (D.system hR hδ) ψ ≤ c4 ⟨ψ, S.D ψ⟩.re + ε ⟨ψ, S.H ψ⟩.re`. -/
theorem lemma_5_four (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ)
    (d : TwoFieldData) {c4 : ℝ} (hc4 : 0 ≤ c4) (hplan : d.PlanarFourBody c4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R δ L₀ δ₀ : ℝ) (hR : 1 < R) (hδ : δ ≤ 1 / 2),
      1 ≤ L₀ ∧ 0 < δ₀ ∧
      ∀ S : LaughlinSurface.SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
        Nonempty (LaughlinSurface.JetData S R δ) ∧
        ∀ D : LaughlinSurface.JetData S R δ, ∀ ψ : S.F,
          d.RX (D.system hR hδ) ψ ≤ c4 * (⟪ψ, S.D ψ⟫_ℂ).re + ε * (⟪ψ, S.H ψ⟫_ℂ).re :=
  lemma_5_four_proof F2 A d hc4 hplan hε

/-! ## Theorem 1 (`thm:gap`) and Auxiliary-Sequence / Compact-Family Statements -/

/-- **Theorem 1 (`thm:gap`), magnetic lines and bounded geometry.**
Given `F2 : LaughlinSurface.DbarL2Estimate`, `ST : SeidelTangTwoFieldInput`, `A : ℝ`,
`_hc0 : 0 < c`, and `hc : c < cT`, produces `L₀ ≥ 1` such that
`c ⟨ψ, S.H ψ⟩.re + (1/14) ⟨ψ, S.D ψ⟩.re ≤ ‖S.H ψ‖^2` for every `S : SurfaceModel A`
with `L₀ ≤ S.L` and `S.Near 0` (uniformly over flat unitary twists) and every `ψ : S.F`. -/
theorem theorem_1_magnetic_gap (F2 : LaughlinSurface.DbarL2Estimate)
    (ST : SeidelTangTwoFieldInput) (A : ℝ) {c : ℝ} (_hc0 : 0 < c) (hc : c < cT) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ S : LaughlinSurface.SurfaceModel A, L₀ ≤ S.L → S.Near 0 →
        ∀ ψ : S.F,
          c * (⟪ψ, S.H ψ⟫_ℂ).re + (1 / 14 : ℝ) * (⟪ψ, S.D ψ⟫_ℂ).re ≤ ‖S.H ψ‖ ^ 2 := by
  let PF := mkPlanarFamily F2 A
  obtain ⟨L₀, δ₀, hL₀, hδ₀, H⟩ := theorem_1_general_of_swap ST PF
    (fun k {η} hη => lemma_4_swap_at_pf PF k hη) hc
  exact ⟨L₀, hL₀, fun S hL hS ψ => H S hL (LaughlinSurface.Planarity.near_weaken hδ₀.le hS) ψ⟩

/-- **Theorem 1 (`thm:gap`), explicit specialization `c = 1 / 94`.**
Given `F2 : LaughlinSurface.DbarL2Estimate`, `ST : SeidelTangTwoFieldInput`, and `A : ℝ`,
produces `L₀ ≥ 1` such that `(1/94) ⟨ψ, S.H ψ⟩.re + (1/14) ⟨ψ, S.D ψ⟩.re ≤ ‖S.H ψ‖^2` for
every `S : SurfaceModel A` with `L₀ ≤ S.L` and `S.Near 0` and every `ψ : S.F`. -/
theorem theorem_1_gap_one_over_94 (F2 : LaughlinSurface.DbarL2Estimate)
    (ST : SeidelTangTwoFieldInput) (A : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ S : LaughlinSurface.SurfaceModel A, L₀ ≤ S.L → S.Near 0 →
        ∀ ψ : S.F,
          (1 / 94 : ℝ) * (⟪ψ, S.H ψ⟫_ℂ).re + (1 / 14 : ℝ) * (⟪ψ, S.D ψ⟫_ℂ).re ≤ ‖S.H ψ‖ ^ 2 :=
  theorem_1_magnetic_gap F2 ST A (by norm_num) one_over_94_lt_cT

/-- **Theorem 1 (`thm:gap`), uniformity over compact smooth families of reference metrics
on a fixed complex manifold `X`.** Given `F2 : LaughlinSurface.DbarL2Estimate`,
`ST : SeidelTangTwoFieldInput`, a compact connected complex manifold `X` (with Borel measurable
structure), a compact parameter space `P`, a continuous family `Hm : P → SurfMetric X`
(`hH : ContFamily Hm`) with area measures `μ` (`hμ : ∀ s, (Hm s).IsArea (μ s)`), a base
reference metric `h0 : LaughlinSurface.SurfMetric X`, `hc0 : 0 < c`, and `hc : c < cT`,
produces uniform `A` and `L₀ ≥ 1` such that every `Hm s` admits `BoundedGeom A (Hm s) (μ s)`
and every `S : SurfaceModel A` with `L₀ ≤ S.L` and `S.Near 0` satisfies
`c ⟨ψ, S.H ψ⟩.re + (1/14) ⟨ψ, S.D ψ⟩.re ≤ ‖S.H ψ‖^2`. -/
theorem theorem_1_compact_family (F2 : LaughlinSurface.DbarL2Estimate)
    (ST : SeidelTangTwoFieldInput)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
    {P : Type} [TopologicalSpace P] [CompactSpace P]
    {Hm : P → LaughlinSurface.SurfMetric X} (hH : LaughlinSurface.ContFamily Hm)
    {μ : P → Measure X} (hμ : ∀ s, (Hm s).IsArea (μ s)) (h0 : LaughlinSurface.SurfMetric X)
    {c : ℝ} (hc0 : 0 < c) (hc : c < cT) :
    ∃ (A L₀ : ℝ), 1 ≤ L₀ ∧
      ∀ s : P, Nonempty (LaughlinSurface.BoundedGeom A (Hm s) (μ s)) ∧
        ∀ (S : LaughlinSurface.SurfaceModel A),
          L₀ ≤ S.L → S.Near 0 →
          ∀ ψ : S.F,
            c * (⟪ψ, S.H ψ⟫_ℂ).re + (1 / 14 : ℝ) * (⟪ψ, S.D ψ⟫_ℂ).re ≤ ‖S.H ψ‖ ^ 2 := by
  have : Nonempty X := ConnectedSpace.toNonempty
  obtain ⟨A, hA⟩ := LaughlinSurface.exists_boundedGeom_family hH hμ h0
  obtain ⟨L₀, hL₀, H⟩ := theorem_1_magnetic_gap F2 ST A hc0 hc
  exact ⟨A, L₀, hL₀, fun s => ⟨(hA s).1, H⟩⟩

/-- **Theorem 1 (`thm:gap`), auxiliary sequences (`b_L → 1`).**
Given `F2 : LaughlinSurface.DbarL2Estimate`, `ST : SeidelTangTwoFieldInput`, `A : ℝ`,
`_hc0 : 0 < c`, `hc : c < cT`, sequences `S : ℕ → SurfaceModel A` and `δ : ℕ → ℝ` with
`hL : Tendsto (fun n => (S n).L) atTop atTop`, `hδ : Tendsto δ atTop (𝓝 0)`, and
`hS : ∀ n, (S n).Near (δ n)`, `c ⟨ψ, (S n).H ψ⟩.re + (1/14) ⟨ψ, (S n).D ψ⟩.re ≤ ‖(S n).H ψ‖^2`
holds eventually for all `ψ : (S n).F`. -/
theorem theorem_1_eventual_gap (F2 : LaughlinSurface.DbarL2Estimate)
    (ST : SeidelTangTwoFieldInput) {A : ℝ} {c : ℝ} (_hc0 : 0 < c) (hc : c < cT)
    (S : ℕ → LaughlinSurface.SurfaceModel A) (δ : ℕ → ℝ)
    (hL : Tendsto (fun n => (S n).L) atTop atTop)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hS : ∀ n, (S n).Near (δ n)) :
    ∀ᶠ n in atTop, ∀ ψ : (S n).F,
      c * (⟪ψ, (S n).H ψ⟫_ℂ).re + (1 / 14 : ℝ) * (⟪ψ, (S n).D ψ⟫_ℂ).re ≤ ‖(S n).H ψ‖ ^ 2 := by
  let PF := mkPlanarFamily F2 A
  obtain ⟨L₀, δ₀, -, hδ₀, H⟩ := theorem_1_general_of_swap ST PF
    (fun k {η} hη => lemma_4_swap_at_pf PF k hη) hc
  filter_upwards [hL.eventually_ge_atTop L₀, hδ.eventually_le_const hδ₀] with n hnL hnδ ψ
  exact H (S n) hnL (LaughlinSurface.Planarity.near_weaken hnδ (hS n)) ψ

/-! ## Corollary 2 (`cor:pair`) -/

open Classical in
/-- **Corollary 2 (`cor:pair`).** Given `F2 : LaughlinSurface.DbarL2Estimate`,
`ST : SeidelTangTwoFieldInput`, `A : ℝ`, `hc0 : 0 < c`, and `hc : c < cT`, produces `L₀ ≥ 1`
such that for every `S : SurfaceModel A` with `L₀ ≤ S.L` and `S.Near 0`, every finite index
type `ι`, orthonormal basis `e : OrthonormalBasis ι ℂ S.V`, unit vector `ψ : S.F` (`‖ψ‖ = 1`),
and `E > 0` with `S.H ψ = (E : ℂ) • ψ`, the channel probabilities `p_m = ‖B_m ψ‖² / E` sum to
`1`, the mean remaining energy equals `⟨ψ, S.D ψ⟩.re / E`, and it is at most `14 (E - c)`. -/
theorem corollary_2_pair_removal (F2 : LaughlinSurface.DbarL2Estimate)
    (ST : SeidelTangTwoFieldInput) (A : ℝ) {c : ℝ} (hc0 : 0 < c) (hc : c < cT) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ S : LaughlinSurface.SurfaceModel A, L₀ ≤ S.L → S.Near 0 →
        ∀ {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℂ S.V)
          (ψ : S.F) (E : ℝ),
          ‖ψ‖ = 1 → 0 < E → S.H ψ = (E : ℂ) • ψ →
          let B := fun m : ι => LaughlinGap.pairAnn S.car S.T (e m)
          let prob := fun m : ι => ‖B m ψ‖ ^ 2 / E
          let remE := fun m : ι =>
            if B m ψ = 0 then (0 : ℝ)
            else (⟪((‖B m ψ‖⁻¹ : ℝ) : ℂ) • B m ψ,
                    S.H (((‖B m ψ‖⁻¹ : ℝ) : ℂ) • B m ψ)⟫_ℂ).re
          (∑ m, prob m = 1) ∧
          (∑ m, prob m * remE m = (⟪ψ, S.D ψ⟫_ℂ).re / E) ∧
          (∑ m, prob m * remE m ≤ 14 * (E - c)) := by
  obtain ⟨L₀, hL₀, H⟩ := theorem_1_magnetic_gap F2 ST A hc0 hc
  refine ⟨L₀, hL₀, fun S hL hS ι _ e ψ E hψ hE hEig => ?_⟩
  exact corollary_2_of_gap (H S hL hS) e ψ E hψ hE hEig

end SeidelTang
