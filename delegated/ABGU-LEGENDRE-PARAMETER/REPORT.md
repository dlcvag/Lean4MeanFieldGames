# Report: `ABGU-LEGENDRE-PARAMETER`

## 1. What Was Stated and Proved

All six target results for Remark 2.1 (`rem:Lagrangian`, lines 424–446, under Assumption 1,
`assump:H`, lines 412–421) of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning
Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`), were stated in
`docs/proposals/ABGU-LEGENDRE-PARAMETER.md` and proved with matching signatures, zero `sorry`, and
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`):

### `lean/AnalysisBase/Convex/LegendreParameter.lean` (`namespace AnalysisBase.Convex`)
- `paramLegendre`: definition `paramLegendre H x v := ⨆ p : ℝ, (-(v * p) - H x p)` (paper eq.
  `Legendre trans`, lines 263–265).
- (1) `strictMono_continuous_bijective_of_superlinear`: under the pointwise slice hypotheses at
  `x : ℝ` (`∀ p, HasDerivAt (H x) (DpH x p) p`, `Tendsto (fun p => H x p / |p|) (cocompact ℝ)
  atTop`, and `∀ p, 0 < deriv (DpH x) p`), proves `StrictMono (DpH x)`, `Continuous (DpH x)`,
  `Tendsto (DpH x) atTop atTop`, `Tendsto (DpH x) atBot atBot`, and `Function.Bijective (DpH x)`.
- (2) `paramLegendre_attainment_unique`: proves `BddAbove` of `p ↦ -(v * p) - H x p`, unique
  existence `∃! p : ℝ, DpH x p = -v`, and for every root `DpH x p = -v` global attainment
  `IsGreatest` together with `paramLegendre H x v = -(v * p) - H x p`.
- (3) `paramLegendre_hasDerivAt_and_duality`: proves fixed-`x` regularity
  `ContDiff ℝ 1 (paramLegendre H x)` by the short one-variable order-isomorphism inverse argument,
  `HasDerivAt (paramLegendre H x) (-p) v` whenever `DpH x p = -v`, the two paper identities
  (`compos D_{v}L and D_{p}H`, lines 432–436)
  `DpH x (-deriv (paramLegendre H x) v) = -v` and
  `H x (-deriv (paramLegendre H x) v) = v * deriv (paramLegendre H x) v - paramLegendre H x v`,
  and the converse inversion identity `deriv (paramLegendre H x) (-DpH x p) = -p`.
- (4) `paramLegendre_strictConvexOn`: proves `StrictConvexOn ℝ Set.univ (paramLegendre H x)` and
  the strict supporting-tangent inequality
  `paramLegendre H x v + deriv (paramLegendre H x) v * (w - v) < paramLegendre H x w` for `w ≠ v`.

### `lean/AnalysisBase/Convex/LegendreParameterRegularity.lean` (`namespace AnalysisBase.Convex`)
- (5) `contDiffOn_paramLegendre_deriv`: for `a < b`, proves
  `ContDiffOn ℝ 1 (Function.uncurry (fun x v => deriv (paramLegendre H x) v)) (Set.Icc a b ×ˢ Set.univ)`
  by order-sandwiching continuity of `p*(x, v) = -deriv (paramLegendre H x) v` followed by a direct
  within-set linearization (`HasFDerivWithinAt` on `Set.Icc a b ×ˢ Set.univ`) of
  `DpH x (p*(x, v)) + v = 0` using `0 < deriv (DpH x) p` and
  `contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn`.
- (6) `contDiffOn_paramLegendre`: for `a < b`, proves
  `ContDiffOn ℝ 1 (Function.uncurry (paramLegendre H)) (Set.Icc a b ×ˢ Set.univ)` together with,
  for all `x ∈ Set.Icc a b` and `v : ℝ`, `HasDerivAt` in `v` (`∂ᵥL = DvL`), `HasDerivWithinAt` of
  both `y ↦ H y (-deriv (paramLegendre H x) v)` and `y ↦ paramLegendre H y v` on `Set.Icc a b`
  with `∂ₓL(x, v) = -∂ₓH(x, -DvL(x, v))`, and the full joint `HasFDerivWithinAt` on
  `Set.Icc a b ×ˢ Set.univ`.

## 2. What Mathlib, the Library, and TauCeti Already Had

- **Mathlib:**
  - `strictMono_of_deriv_pos` and `differentiableAt_of_deriv_ne_zero` directly gave strict
    monotonicity and continuity of `DpH x` from `0 < deriv (DpH x) p` without needing an extra
    differentiability hypothesis.
  - `cocompact_eq_atBot_atTop`, `exists_hasDerivAt_eq_slope`, `mem_range_of_exists_le_of_exists_ge`,
    and `StrictMono.orderIsoOfSurjective` / `OrderIso.continuous` supplied the building blocks for
    the `±∞` limits, surjectivity, and continuity of the inverse optimizer in one dimension.
  - `StrictMonoOn.strictConvexOn_of_deriv` gave `StrictConvexOn` from strict monotonicity of
    `deriv (paramLegendre H x)`.
  - `uniqueDiffOn_Icc` and `contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn` converted the
    explicit within-set Fréchet derivative of `p*(x, v)` into `ContDiffOn ℝ 1` on
    `Set.Icc a b ×ˢ Set.univ`.
- **Library (`lean/AnalysisBase/Convex/`):**
  - `AnalysisBase.Convex.conjugate_optimizer` (`ConjugateOptimizer.lean`) proves attainment,
    differentiability, and strict convexity of the Euclidean Fenchel conjugate under a *power*
    lower bound `C⁻¹ ‖x‖^r - C ≤ H x` (`r > 1`) with the `+⟨p, x⟩` sign and `EReal` conjugate. Here
    Assumption 1 assumes general superlinearity `H(x, p) / |p| → +∞` (which is strictly weaker than
    a power lower bound, e.g. `|p| log(1 + |p|)`) and pointwise in `x`, so converting through
    `conjugate_optimizer` would not cover Assumption 1; the direct 1D inverse-monotone proof is
    shorter and covers general superlinearity directly.
  - `lean/AnalysisBase/Convex/EnvelopeTheorems.lean` (from open task `ENVELOPE-THEOREMS`) has not
    landed on this branch, so nothing from it was available to reuse.
  - `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient` (`Subgradient.lean`) uses the same
    continuous-subgradient mechanism on general inner product spaces; in `LegendreParameter.lean`
    we wrote the 10-line scalar specialization `hasDerivAt_of_continuous_subgradient_real` so
    `LegendreParameter.lean` depends only on `Mathlib`.
- **TauCeti (owed interface restatement):**
  - The pinned TauCeti contains `contDiff_fenchelConjugate_toReal_of_superlinear`
    (`TauCeti/Analysis/Convex/Superlinear.lean`, line 178), which proves `ContDiff ℝ 1` of the
    Fenchel conjugate of a strictly convex superlinear function on a finite-dimensional real inner
    product space. Per the layering rules and `TASK.md`, TauCeti was **not** imported; the fixed-`x`
    regularity in (3) was proved by the short 1D order-isomorphism inverse argument, and **an
    interface restatement of `contDiff_fenchelConjugate_toReal_of_superlinear` in
    `lean/AnalysisBase/Interface/` is owed** if the Euclidean version is later wanted in the
    library.

## 3. What Is Left

Nothing from this task was left unproved: all six items (1)–(6) in `TASK.md` are stated and proved
in full. Note that the perspective-function half of Remark 2.1 (`F_j`, `F_m`, joint convexity of
`F`, and Lemma 2.2) belongs to the separate downstream packet `ABGU-PERSPECTIVE` and was outside
the scope of `ABGU-LEGENDRE-PARAMETER`.

## 4. New Public Definitions Requiring Owner Approval

1. `AnalysisBase.Convex.paramLegendre` in `lean/AnalysisBase/Convex/LegendreParameter.lean`:
   ```lean
   noncomputable def paramLegendre (H : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
     ⨆ p : ℝ, (-(v * p) - H x p)
   ```
   Named `paramLegendre` so it neither collides with `AnalysisBase.Convex.lagrangian` in
   `lean/AnalysisBase/Convex/Lagrangian.lean` (Ekeland–Témam's saddle-point Lagrangian) nor with
   `legendre` when `ENVELOPE-THEOREMS` lands, while remaining definitionally equal (`rfl`) to the
   draft paper package's `lagrangian H x v`. No separate wrapper definition was introduced for
   `DvL`; `deriv (paramLegendre H x) v` is used directly (also definitionally equal to the draft
   paper package's `DvL H x v`).

## 5. Where the Paper's Argument Needed More Than It Says

1. **Non-vacuity of the real supremum (`BddAbove` and attainment):** Equation (1.1) (`Legendre
   trans`, line 264) writes `L(x, v) = sup_{p ∈ ℝ} (-v p - H(x, p))` without separately noting
   boundedness above. Because Lean's real `⨆` defaults to `0` on sets unbounded above, Result (1)
   first uses Lagrange's mean value theorem, strict monotonicity of `DpH x`, and `H(x, p)/|p| → +∞`
   to establish `DpH x p → ±∞` and bijectivity of `DpH x`, and Result (2) proves strict global
   attainment at the unique root of `DpH x p* = -v` and `BddAbove`.
2. **Converse Legendre identity:** Remark 2.1 displays `D_p H(x, -D_v L(x, v)) = -v` and
   `H(x, -D_v L(x, v)) = v D_v L(x, v) - L(x, v)` (`compos D_{v}L and D_{p}H`, lines 432–436),
   whereas the proof of the Linking Lemma (line 588) also uses the converse identity
   `D_v L(x, -D_p H(x, p)) = -p`. Result (3) states and proves both directions explicitly.
3. **Strict supporting-tangent inequality:** Remark 2.1 states strict convexity of `L(x, ·)`, while
   Theorem 1.2's uniqueness proof (line 645) invokes `L(x, w) > L(x, v) + D_v L(x, v)(w - v)` for
   `w ≠ v` directly; Result (4) proves both together.
4. **Pointwise-in-`x` superlinearity and boundary points of `[a, b] × ℝ` in joint `C¹` regularity:**
   - Assumption 1 (`assump:H`, line 419) assumes `H(x, p)/|p| → +∞` *for each `x`*, not uniformly in
     `x`, so uniform coercive ball bounds cannot be used for joint continuity of `p*(x, v)`. Instead,
     we proved joint continuity on `[a, b] × ℝ` via order sandwiching using joint continuity of
     `DpH` and strict monotonicity of `DpH x`.
   - Because `[a, b] × ℝ` has boundary `{a, b} × ℝ`, Mathlib's open-set implicit function theorem
     does not apply directly at `x = a` or `x = b` without constructing a `C¹` extension of `DpH`.
     We therefore proved `HasFDerivWithinAt` of `(x, v) ↦ p*(x, v)` directly within
     `Set.Icc a b ×ˢ Set.univ` by linearizing `DpH x (p*(x, v)) + v = 0` and dividing by
     `deriv (DpH x) p* > 0`.
5. **Nondegeneracy `a < b` on `Set.Icc a b` (statement fix for non-vacuity):** `TASK.md` wrote
   "when `S` is `Set.Icc`" without specifying `a < b`. For `a > b`, `Set.Icc a b = ∅` makes (5)–(6)
   vacuous; for `a = b`, `Set.Icc a a = {a}` fails `UniqueDiffOn ℝ`, so `HasDerivWithinAt · c {a} a`
   holds vacuously for *every* `c : ℝ` (counterexample to meaningfulness: at `a = b = 0` and
   `H(x, p) = p²/2 + x`, `L(x, v) = v²/2 - x` satisfies `HasDerivWithinAt (fun y => L y v) 42
   (Set.Icc 0 0) 0` and `derivWithin (fun y => L y v) (Set.Icc 0 0) 0 = 0 ≠ -1`). Adding
   `(hab : a < b)` gives `uniqueDiffOn_Icc hab` and rules out both degeneracies while covering the
   paper's `[0, 1]` via `zero_lt_one`.

## 6. Uncertainties / Design Choices for Owner Review

- **Pointwise hypotheses in `LegendreParameter.lean`:** Results (1)–(4) take `{x : ℝ}` with the
  three slice hypotheses at `x` directly rather than quantifying over `x ∈ S` or assuming unused
  joint `ContDiffOn` hypotheses; any caller with `∀ x ∈ S, ...` applies them via `h x hx`. Similarly,
  Result (5) omits `ContDiffOn ℝ 1 (Function.uncurry H)` because `DvL = -p*` depends only on `DpH`.
- **Naming of `paramLegendre`:** Chosen to avoid collision with `AnalysisBase.Convex.lagrangian`
  (`Lagrangian.lean`) and `legendre` (`ENVELOPE-THEOREMS`), pending owner approval of the symbol
  name and its proposed note `Parametric-Legendre-Transform`.
