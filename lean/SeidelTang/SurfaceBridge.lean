-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LaughlinSurface.Planarity
public import LaughlinGap.Asympt

@[expose] public section

/-!
# Uniform Surface-to-Asymptotic Bridge

Extracts a canonical parameter family `(R q, δ q, L₀ q, δ₀ q)` from
`LaughlinSurface.system_planar F2 A` so that any property holding eventually for all
`AsymptoticallyPlanar` sequences holds for all `q` sufficiently large on every
`SurfaceModel A` with `L₀ q ≤ S.L`, `S.Near (δ₀ q)`, and every `D : JetData S (R q) (δ q)`.
This allows finite intersections of surface-uniform estimates (such as Lemma 4 for `k ≤ K`,
Theorem 3, Lemma 5, and the two-field averaging estimate) to share a single `(R, δ, L₀, δ₀)`
and a single `JetData S R δ`.
-/

open scoped Topology
open Filter

noncomputable section

namespace SeidelTang

/-- Monotonicity of `PlanarUpTo` in the order `q`. -/
def planarUpTo_mono {CU CV : ℕ → ℕ → ℝ} {Cg κ : ℝ} {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    {S : LaughlinGap.JetSystem} (P : LaughlinGap.PlanarUpTo CU CV Cg κ q₂ S) :
    LaughlinGap.PlanarUpTo CU CV Cg κ q₁ S where
  d := P.d
  d_meas := P.d_meas
  d_self := P.d_self
  d_nonneg := P.d_nonneg
  d_comm := P.d_comm
  d_tri := P.d_tri
  growth := P.growth
  decayU := P.decayU
  decayV := P.decayV
  chart N hN R ε hR hRq hε o :=
    P.chart N (hN.trans hq) R ε hR (hRq.trans (Nat.cast_le.2 hq))
      ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hq 1)).trans hε) o

/-- Packaged canonical parameter sequence from `LaughlinSurface.system_planar`, exposing
explicit asymptotic growth `q + 1 ≤ R q`, `δ q ≤ 1 / (q + 1)`, `q + 1 ≤ L₀ q`, `δ₀ q ≤ 1 / (q + 1)`. -/
structure PlanarFamily (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ) where
  κ : ℝ
  Cg : ℝ
  CU : ℕ → ℕ → ℝ
  CV : ℕ → ℕ → ℝ
  hκ : 1 ≤ κ
  R : ℕ → ℝ
  δ : ℕ → ℝ
  L₀ : ℕ → ℝ
  δ₀ : ℕ → ℝ
  hR : ∀ q, 1 < R q
  hR_ge : ∀ q : ℕ, (q : ℝ) + 1 ≤ R q
  hδ : ∀ q, δ q ≤ 1 / 2
  hδ_pos : ∀ q, 0 < δ q
  hδ_le : ∀ q : ℕ, δ q ≤ 1 / ((q : ℝ) + 1)
  hL₀ : ∀ q, 1 ≤ L₀ q
  hL₀_ge : ∀ q : ℕ, (q : ℝ) + 1 ≤ L₀ q
  hδ₀ : ∀ q, 0 < δ₀ q
  hδ₀_le : ∀ q : ℕ, δ₀ q ≤ 1 / ((q : ℝ) + 1)
  frames : ∀ q (S : LaughlinSurface.SurfaceModel A), L₀ q ≤ S.L → S.Near (δ₀ q) →
    ∀ o, Nonempty (LaughlinSurface.HolLine.PhysFrame S.w S.h S.L 1 (R q) (δ q) o)
  frames_sup : ∀ q (S : LaughlinSurface.SurfaceModel A), L₀ q ≤ S.L → S.Near (δ₀ q) →
    ∀ o, ∃ P : LaughlinSurface.HolLine.PhysFrame S.w S.h S.L 1 (R q) (δ q) o,
      ∀ R₁ : ℝ, 0 < R₁ → R₁ ≤ R q → ∀ y, S.geom.dist S.L o y ≤ R₁ / κ →
        ∃ ζ : ℂ, ‖ζ‖ < R₁ ∧ P.pt ζ = y
  planar : ∀ q (S : LaughlinSurface.SurfaceModel A), L₀ q ≤ S.L → S.Near (δ₀ q) →
    ∀ D : LaughlinSurface.JetData S (R q) (δ q),
      Nonempty (LaughlinGap.PlanarUpTo CU CV Cg κ q (D.system (hR q) (hδ q)))
  planar_dist : ∀ q (S : LaughlinSurface.SurfaceModel A), L₀ q ≤ S.L → S.Near (δ₀ q) →
    ∀ D : LaughlinSurface.JetData S (R q) (δ q),
      ∃ P : LaughlinGap.PlanarUpTo CU CV Cg κ q (D.system (hR q) (hδ q)),
        P.d = S.geom.dist S.L

/-- Strong form of `LaughlinSurface.system_planar` exposing `q + 1 ≤ R`, `δ ≤ 1 / (q + 1)`,
`q + 1 ≤ L₀`, and `δ₀ ≤ 1 / (q + 1)`. -/
theorem system_planar_strong (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ) :
    ∃ (κ Cg : ℝ) (CU CV : ℕ → ℕ → ℝ), 1 ≤ κ ∧ ∀ q : ℕ, ∃ (R δ L₀ δ₀ : ℝ) (hR : 1 < R)
      (hδ : δ ≤ 1 / 2),
      (q : ℝ) + 1 ≤ R ∧ 0 < δ ∧ δ ≤ 1 / ((q : ℝ) + 1) ∧
      1 ≤ L₀ ∧ (q : ℝ) + 1 ≤ L₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / ((q : ℝ) + 1) ∧
      ∀ S : LaughlinSurface.SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
        (∀ o, ∃ P : LaughlinSurface.HolLine.PhysFrame S.w S.h S.L 1 R δ o,
          ∀ R₁ : ℝ, 0 < R₁ → R₁ ≤ R → ∀ y, S.geom.dist S.L o y ≤ R₁ / κ →
            ∃ ζ : ℂ, ‖ζ‖ < R₁ ∧ P.pt ζ = y) ∧
        ∀ D : LaughlinSurface.JetData S R δ,
          ∃ P : LaughlinGap.PlanarUpTo CU CV Cg κ q (D.system hR hδ), P.d = S.geom.dist S.L := by
  obtain ⟨Cg, -, Hg⟩ := LaughlinSurface.growth_geom A
  obtain ⟨Cd, -, Hd⟩ := LaughlinSurface.dist_pt_le A
  obtain ⟨κ₀, hκ₀, Hf⟩ := LaughlinSurface.exists_physFrame_sup A
  obtain ⟨L₁, δ₁, CU, CV, hL₁, hδ₁, Hdec⟩ := LaughlinSurface.Planarity.decay_model F2 A
  refine ⟨max κ₀ Cd, Cg, CU, CV, hκ₀.trans (le_max_left _ _), fun q => ?_⟩
  have hq0 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hq1 : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
  obtain ⟨R₀, δ₂, L₂, δ₃, hR₀, hδ₂, hL₂, hδ₃, Hk⟩ := LaughlinSurface.ker_limit F2 A q hq0 hq1
  let R : ℝ := max R₀ 2
  let δ : ℝ := min δ₂ (min (1 / 8) (1 / ((q : ℝ) + 1)))
  have hR2 : 2 ≤ R := le_max_right _ _
  have hR : 1 < R := by linarith
  have hRq : (q : ℝ) + 1 ≤ R := hR₀.trans (le_max_left _ _)
  have hδ0 : 0 < δ := lt_min hδ₂ (lt_min (by norm_num) hq1)
  have hδ8 : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδq : δ ≤ 1 / ((q : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : δ ≤ 1 / 2 := by linarith
  obtain ⟨L₃, δ₄, hL₃, hδ₄, Hf⟩ := Hf (R := R) (δ := δ) (by linarith) hδ0
  let L₀ : ℝ := max (max L₁ (max L₂ L₃)) ((q : ℝ) + 1)
  let δ₀ : ℝ := min (min δ₁ (min δ₃ δ₄)) (1 / ((q : ℝ) + 1))
  refine ⟨R, δ, L₀, δ₀, hR, hδ, hRq, hδ0, hδq,
    hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), le_max_right _ _,
    lt_min (lt_min hδ₁ (lt_min hδ₃ hδ₄)) hq1, min_le_right _ _, fun S hL hS => ?_⟩
  have hL_base : max L₁ (max L₂ L₃) ≤ S.L := (le_max_left _ _).trans hL
  have hS_base : S.Near (min δ₁ (min δ₃ δ₄)) :=
    LaughlinSurface.Planarity.near_weaken (min_le_left _ _) hS
  have hL1 : L₁ ≤ S.L := (le_max_left _ _).trans hL_base
  have hL2 : L₂ ≤ S.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_base
  have hL3 : L₃ ≤ S.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_base
  have hLone : 1 ≤ S.L := hL₁.trans hL1
  have hLpos : 0 < S.L := one_pos.trans_le hLone
  have hS1 : S.Near δ₁ := LaughlinSurface.Planarity.near_weaken (min_le_left _ _) hS_base
  have hS2 : S.Near δ₃ :=
    LaughlinSurface.Planarity.near_weaken ((min_le_right _ _).trans (min_le_left _ _)) hS_base
  have hS3 : S.Near δ₄ :=
    LaughlinSurface.Planarity.near_weaken ((min_le_right _ _).trans (min_le_right _ _)) hS_base
  have HP := Hf S.X S.h S.area S.isArea S.geom S.L S.L_pos hL3 S.E S.w hS3
  refine ⟨fun o => ?_, fun D => ?_⟩
  · obtain ⟨P, hP⟩ := HP o
    refine ⟨P, fun R₁ hR₁ hR₁R y hy => hP R₁ hR₁ hR₁R y ?_⟩
    exact hy.trans (div_le_div_of_nonneg_left hR₁.le (by linarith) (le_max_left _ _))
  · refine ⟨
      { d := S.geom.dist S.L
        d_meas := S.geom.dist_meas S.L
        d_self := S.geom.dist_self S.L
        d_nonneg := S.geom.dist_nonneg hLpos.le
        d_comm := S.geom.dist_comm S.L
        d_tri := S.geom.dist_tri hLpos.le
        growth := Hg S.X S.h S.area S.isArea S.geom S.L hLone
        decayU := fun j m x y => (Hdec S hL1 hS1 R δ hR.le hδ hR2 hδ8 D j m x y).1
        decayV := fun j m x y => (Hdec S hL1 hS1 R δ hR.le hδ hR2 hδ8 D j m x y).2
        chart := by
          intro N hN r ε hr hrq hε o
          obtain ⟨P, hP⟩ := HP o
          obtain ⟨gauge, rot, hg, hrot, hker⟩ :=
            Hk S hL2 hS2 R δ hR.le hδ (le_max_left _ _) (min_le_left _ _) D o P
          have hr1 : r < (q : ℝ) + 1 := by linarith
          have hrR : r ≤ R := hr1.le.trans (hR₀.trans (le_max_left _ _))
          exact ⟨LaughlinSurface.Planarity.planarChart hR hδ D P hκ₀ (le_max_left _ _)
            (le_max_right _ _) hr hrR (hδq.trans hε)
            (hP r hr hrR) (Hd S.X S.h S.area S.geom S.L hLpos S.E S.w 1 R δ o P hδ) gauge rot hg hrot
            fun z z' hz hz' j hj =>
              ⟨(hker z z' (hz.trans hr1) (hz'.trans hr1) j (hj.trans hN)).1.trans hε,
                (hker z z' (hz.trans hr1) (hz'.trans hr1) j (hj.trans hN)).2.trans hε⟩⟩ }, rfl⟩

/-- Existence of a canonical `PlanarFamily` for `(F2, A)`. -/
theorem exists_planarFamily (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ) :
    Nonempty (PlanarFamily F2 A) := by
  obtain ⟨κ, Cg, CU, CV, hκ, hall⟩ := system_planar_strong F2 A
  choose R δ L₀ δ₀ hR hδ hR_ge hδ_pos hδ_le hL₀ hL₀_ge hδ₀ hδ₀_le hS_all using hall
  exact ⟨{
    κ := κ
    Cg := Cg
    CU := CU
    CV := CV
    hκ := hκ
    R := R
    δ := δ
    L₀ := L₀
    δ₀ := δ₀
    hR := hR
    hR_ge := hR_ge
    hδ := hδ
    hδ_pos := hδ_pos
    hδ_le := hδ_le
    hL₀ := hL₀
    hL₀_ge := hL₀_ge
    hδ₀ := hδ₀
    hδ₀_le := hδ₀_le
    frames := fun q S hL hS o => ⟨((hS_all q S hL hS).1 o).choose⟩
    frames_sup := fun q S hL hS => (hS_all q S hL hS).1
    planar := fun q S hL hS D => ⟨((hS_all q S hL hS).2 D).choose⟩
    planar_dist := fun q S hL hS => (hS_all q S hL hS).2 }⟩

/-- Canonical `PlanarFamily` for `(F2, A)` obtained from `exists_planarFamily`. -/
def mkPlanarFamily (F2 : LaughlinSurface.DbarL2Estimate) (A : ℝ) : PlanarFamily F2 A :=
  (exists_planarFamily F2 A).some

/-- Every model meeting the `q`-th threshold of a `PlanarFamily` admits `JetData`. -/
lemma PlanarFamily.nonempty_jetData {F2 : LaughlinSurface.DbarL2Estimate} {A : ℝ}
    (PF : PlanarFamily F2 A) (q : ℕ) (S : LaughlinSurface.SurfaceModel A)
    (hL : PF.L₀ q ≤ S.L) (hS : S.Near (PF.δ₀ q)) :
    Nonempty (LaughlinSurface.JetData S (PF.R q) (PF.δ q)) :=
  LaughlinSurface.exists_jetData S (PF.hR q).le (PF.frames q S hL hS)

/-- **Uniformity transfer:** if a property `Q` of `JetSystem`s holds eventually for every
`AsymptoticallyPlanar` sequence, then it holds for all sufficiently large orders `q` of `PF`,
uniformly over all `SurfaceModel A` meeting `(PF.L₀ q, PF.δ₀ q)` and all `JetData`. -/
theorem PlanarFamily.eventually_of_asympt {F2 : LaughlinSurface.DbarL2Estimate} {A : ℝ}
    (PF : PlanarFamily F2 A) {Q : LaughlinGap.JetSystem → Prop}
    (hQ : ∀ (S : ℕ → LaughlinGap.JetSystem), LaughlinGap.AsymptoticallyPlanar S →
      ∀ᶠ n in atTop, Q (S n)) :
    ∀ᶠ q : ℕ in atTop, ∀ S : LaughlinSurface.SurfaceModel A,
      PF.L₀ q ≤ S.L → S.Near (PF.δ₀ q) →
      ∀ D : LaughlinSurface.JetData S (PF.R q) (PF.δ q),
        Q (D.system (PF.hR q) (PF.hδ q)) := by
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot
  push Not at hnot
  -- Extract a sequence of counterexamples with order q_n ≥ n
  have hex : ∀ n : ℕ, ∃ q ≥ n, ∃ (S : LaughlinSurface.SurfaceModel A)
      (_ : PF.L₀ q ≤ S.L) (_ : S.Near (PF.δ₀ q))
      (D : LaughlinSurface.JetData S (PF.R q) (PF.δ q)),
      ¬ Q (D.system (PF.hR q) (PF.hδ q)) := fun n => by
    obtain ⟨q, hqn, S, hL, hS, D, hDQ⟩ := hnot n
    exact ⟨q, hqn, S, hL, hS, D, hDQ⟩
  choose q hqn S hL hS D hDQ using hex
  let T : ℕ → LaughlinGap.JetSystem := fun n => (D n).system (PF.hR (q n)) (PF.hδ (q n))
  have hP : ∀ n, LaughlinGap.PlanarUpTo PF.CU PF.CV PF.Cg PF.κ n (T n) := fun n =>
    planarUpTo_mono (hqn n) (PF.planar (q n) (S n) (hL n) (hS n) (D n)).some
  have hap : LaughlinGap.AsymptoticallyPlanar T :=
    LaughlinGap.asymptoticallyPlanar_of_upTo PF.hκ hP
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hQ T hap)
  exact hDQ N (hN N le_rfl)

end SeidelTang
