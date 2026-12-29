<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All five numbered results of the paper have formalized versions (given cited literature inputs and two steps of this paper's own proof argued in Section 4: the pre-`W_3` trimer coefficient identification and the four-body block-matrix reduction; no custom kernel axioms). Two scope gaps remain open in Lean: general compact-family uniformity in Theorem 1 (varying complex structures; `theorem_1_compact_family` fixes the complex manifold `X`), and Lemma 4's statement uses the truncated `E_3(M_k)` form.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | all 16 proofs type-check in Lean 4's kernel with no additional kernel axioms (7 unconditional; 9 conditional on explicit typed inputs) | passed |
| nanoda | an independent proof checker, run alongside Comparator (nanoda 0.4.19 and 0.4.32) | passed |
| Comparator | the 16 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed (16 of 16) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_seidel_tang_exchange_estimates_closed_surfaces/
<!-- LIVE-LINKS-END -->

# The Seidel–Tang exchange estimates on closed surfaces — Lean 4 Formalization

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_seidel_tang_exchange_estimates_closed_surfaces).

This formalization proves 16 checked statements (7 unconditional using only Lean's three standard kernel axioms, and 9 conditional on explicit typed hypotheses that are not proved in this repository: Demailly's `L^2` `dbar`-estimate, Seidel and Tang's planar two-field inputs, and two steps argued in Section 4 of this paper—the pre-`W_3` trimer coefficient identification and the four-body block-matrix reduction of `(4.3)`; no custom kernel axioms). General compact-family uniformity in Theorem 1 (allowing the complex structure to vary across a compact smooth family of reference metrics) remains open in Lean.

## What is proved

All five numbered results of version 1 of the paper (Theorems 1 and 3, Corollary 2, and Lemmas 4 and 5) have formalized versions across 16 checked Lean statements (Theorem 1's general compact-family uniformity across varying complex structures remains open in Lean; see [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [WHAT_TO_READ.md](WHAT_TO_READ.md)):

- **Unconditional statements (7 of 16, using only Lean's three standard axioms):**
  - `SeidelTang.one_sub_h_sub_B_eq_cT` and `SeidelTang.one_over_94_lt_cT`: exact rational arithmetic `1 - 3691/4096 - 16682/189189 = c_T` and `1/94 < c_T`.
  - `SeidelTang.ell_generating_hasSum`: generating function `(3.1)` for the exchange coefficients `ell k a` on `abs(z) < 2`.
  - `SeidelTang.q3_eq_neg_two_mul_ell_one`: identity `q_a = -2 ell_{1,a}` (`(T.3)`).
  - `SeidelTang.cauchy_ell_sum_bound`: Cauchy contour estimate `sum_{a >= 0} (a + 1) abs(ell_{k,a}) <= 4 e^3 (k + 3)^2` from the proof of Theorem 3.
  - `SeidelTang.disjointPairs_eq_double_sum`: basis independence and double-sum formula `D = sum_{p,r} (B_r B_p)^* (B_r B_p)`.
  - `SeidelTang.surface_normal_ordering`: exact normal ordering `(2.1)`, `H^2 = E_2(G) + E_3(C) + D`, on any `SurfaceModel A`.

- **Conditional statements (9 of 16, no custom kernel axioms; given cited inputs and, for Lemma 5 / Theorem 1 / Corollary 2, the four-body block-matrix reduction and—for Theorem 1 and Corollary 2—the pre-`W_3` trimer coefficient identification argued in Section 4):**
  - `SeidelTang.lemma_4_swap` (**Lemma 4**, truncated `E_3(M_k)` form): given `F2`, constructs fixed (`eps, m`-independent) swap operators `G_k` on `V` and `M_k` on `V ⊗ U` per `(S, D, k)` with unconditional `E_2(G_k) - E_3(M_k) >= 0` for all admissible jet data `D : JetData S R delta` (`R > 1`, `0 < delta <= 1/2`); for every `eps > 0` and every sufficiently large `m >= m_0(eps)`, there exist jet parameters `R > 1`, `0 < delta <= 1/2` and surface thresholds for which `norm(G_k - I) <= eps` and `|E_3(M_k) - sum_{a <= m} ell_{k,a} J_a^X| <= eps H` hold for all admissible jet data at those parameters on sufficiently large near-magnetic models of uniformly bounded geometry (Lean localizes the kernel representing the lifted quadratic form `E_3(M_k)` and establishes its planar expansion with the center factor, rather than stating kernel localization separately in the conclusion). Depends only on `F2`.
  - `SeidelTang.theorem_3_exchange` (**Theorem 3**): given `F2`, nonnegative weighted-summable weights `t_k`, finitely supported `f`, and the scalar positivity hypothesis outside `a in {0, 1, 3}`, transfers the planar spectator-oscillator exchange inequality to sufficiently large near-magnetic curved-surface models with `o(H)` relative error, with jet parameters chosen for each `eps > 0`. Depends only on `F2`.
  - `SeidelTang.lemma_5_four_body_P_le_D`: given `F2`, for every `eps > 0` there exist jet parameters `R > 1`, `0 < delta <= 1/2` and surface thresholds for which the pure curved-surface passage `P <= D + eps H` holds for all jet data at those parameters on sufficiently large, sufficiently near-magnetic models, preserving the full coefficient of `D`. Depends only on `F2`.
  - `SeidelTang.lemma_5_four` (**Lemma 5** given the planar block-matrix hypothesis `PlanarFourBody c4`): given `F2`, `d : TwoFieldData`, `0 <= c4`, and `d.PlanarFourBody c4`, for every `eps > 0` there exist jet parameters `R > 1`, `0 < delta <= 1/2` and surface thresholds for which `R_X <= c4 D + eps H` holds for all jet data at those parameters on sufficiently large, sufficiently near-magnetic models.
  - `SeidelTang.theorem_1_magnetic_gap`, `SeidelTang.theorem_1_gap_one_over_94`, `SeidelTang.theorem_1_compact_family`, `SeidelTang.theorem_1_eventual_gap` (**Theorem 1**, restricted compact-family version): proves `c H + (1/14) D <= H^2` for `0 < c < c_T` (in particular `c = 1/94`), uniformly over flat unitary twists on magnetic models of uniformly bounded geometry for sufficiently large `L`, over compact continuous families of smooth reference metrics on a fixed complex manifold `X` (given a base metric `h0 : LaughlinSurface.SurfMetric X`), and along sequences with `L_n -> infty` and uniform curvature error tending to `0` under a common geometry bound (`b_L -> 1`). Depend on `F2` and `ST` (plus `h0 : SurfMetric X` in `theorem_1_compact_family`).
  - `SeidelTang.corollary_2_pair_removal` (**Corollary 2**): under Theorem 1's hypotheses, for any unit eigenstate `psi` with eigenvalue `E > 0`, pair-removal channel probabilities sum to `1`, mean remaining energy equals `<psi, D psi> / E`, and is at most `14 (E - c)`. Depend on `F2` and `ST`.

## Cited inputs and explicit hypotheses

No custom Lean axioms are declared anywhere in this repository. Two explicit typed input bundles are passed as hypotheses and not proved in this repository:

1. **`F2 : LaughlinSurface.DbarL2Estimate`** — the Hörmander–Demailly `L^2` `dbar`-estimate on compact Riemann surfaces (Demailly, *Complex Analytic and Differential Geometry*, Chapter VIII, Theorem 4.5, as used in Goel [1, Section 2]), passed as an explicit typed hypothesis here and in Goel [1]'s Lean 4 library.
2. **`ST : SeidelTang.SeidelTangTwoFieldInput`** — Seidel and Tang's planar two-field inputs `(4.1)–(4.2)` and `(4.4)` from [3, Section 1 and Appendices A, C] (`doi:10.5281/zenodo.24770781`), together with two steps argued in Section 4 of this paper: finite-jet two-field data `TwoFieldData` with `t + j + m <= 16`, the normalization `b_0^2 + b_2^2 = 3691/4096` (`h_eq`), this paper's pre-`W_3` trimer coefficient identification on page 7 (`trimer_planar`, matching `(4.2)` with `h = 3691/4096` and `sigma_a = 0` for `a > 9`), the block-matrix reduction `PlanarFourBody (13/14)` of `(4.3)` argued in the Proof of Lemma 5, and nonnegative exchange weights `t_k` with the quoted `[3, Section 1.3]` polynomial-times-`2^{-k}` decay bound `t_decay` (`exists C >= 0, forall k, t_w k <= C (k + 1)^10 2^{-k}`), budget `B = 16682/189189`, and scalar inequality `(4.4)`. Weighted summability `sum (k + 1)^2 t_k < infty` is proved in Lean from `t_decay` (`TwoFieldPlanarInput.t_summable`).

## Scope notes

- `ST.trimer_planar` assumes this paper's pre-`W_3` trimer coefficient identification on page 7 (identifying the cited planar trimer coefficients `(4.2)` in this paper's normalization before applying `W_3`).
- `lemma_5_four` (which also assumes `d : TwoFieldData` and `0 <= c4`) and `ST.quartet_planar` assume as a hypothesis this paper's Proof of Lemma 5 block-matrix reduction of `(4.3)` to the 16 inequalities `W_d (c4 chi - M_d) W_d^* >= 0` (`1 <= d <= 16`) on alternating quartets, while Lean proves the curved-surface congruence `R_X <= c4 P` and the full-coefficient passage `P <= D + o(H)`.
- General compact-family uniformity in Theorem 1 (allowing complex structures to vary over a compact smooth family of reference metrics) remains open in Lean: `theorem_1_compact_family` fixes the complex manifold `X` (given a base metric `h0 : LaughlinSurface.SurfMetric X`), while `theorem_1_magnetic_gap` applies to magnetic models of uniformly bounded geometry for sufficiently large `L`.
- `SeidelTang/Witness.lean` compiles sample non-vacuous witnesses for `TwoFieldData` and `TwoFieldPlanarInput` at `(h, c4, B) = (1/4, 0, 2)` (not at the paper's actual constants `(3691/4096, 13/14, 16682/189189)`), together with explicit evaluations of `ell` and `q3`.

For a detailed module-by-module reading guide, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 (`v4.35.0`, pinned in `lean-toolchain`) via [elan](https://github.com/leanprover/elan), then from this `lean/` directory run:

```bash
bash scripts/check.sh
```

Expected final output: `16` `#print axioms` lines listing only Lean's three standard axioms, followed by:

```text
OK: 16/16 theorems verified with only standard axioms.
```

To run the statement comparator (including bundled `nanoda`) against `RegistryChallenge.lean` and `RegistrySolution.lean`:

```bash
lake --no-cache comparator --config=comparator.json
```

Expected final line: `Your solution is okay!`

## Rights

New Lean source files and documentation in this directory (`SeidelTangDefs.lean`, `SeidelTang.lean`, `SeidelTang/`, `RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `scripts/check.sh`, `README.md`, `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, `comparator.json`) are Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).

The 40 reused surface and gap foundation files (`LaughlinDefs.lean`, `LaughlinGap/`, `LaughlinSurface/`) are reused unchanged from Goel [1] (`paper_laughlin-charge-anyon-braiding-closed-surfaces`, commit `93de7778`) under their original Apache License 2.0; see [NOTICE](../NOTICE) and [third_party/Apache-2.0.txt](../third_party/Apache-2.0.txt).
