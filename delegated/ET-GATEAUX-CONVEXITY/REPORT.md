# Report: ET-GATEAUX-CONVEXITY

## What was stated and proved

All four theorems in `lean/AnalysisBase/Convex/GateauxConvexity.lean` (`namespace
AnalysisBase.Convex`) were stated and proved without `sorry` or extra axioms, matching the exact
signatures in `docs/proposals/ET-GATEAUX-CONVEXITY.md` and the Gâteaux-differentiability convention
`∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0` of
`lean/AnalysisBase/Convex/EkelandTemamBasics.lean`:

1. **`convexOn_iff_tangent_le`** (Ekeland and Témam 1999, Chapter I, Section 5.2, Proposition 5.4,
   printed pp. 24–25, PDF pp. 39–40, (5.12) $\Leftrightarrow$ (5.13)):
   `ConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, F u + F' u (v - u) ≤ F v`.
2. **`strictConvexOn_iff_tangent_lt`** (Ekeland and Témam 1999, Chapter I, Section 5.2, Proposition
   5.4, printed p. 25, PDF p. 40, (5.14) $\Leftrightarrow$ (5.15)):
   `StrictConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → F u + F' u (v - u) < F v`.
3. **`convexOn_iff_monotone_gateaux`** (Ekeland and Témam 1999, Chapter I, Section 5.2, Proposition
   5.5, printed pp. 25–26, PDF pp. 40–41, eq. (5.20)):
   `ConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, 0 ≤ (F' u - F' v) (u - v)`.
4. **`strictConvexOn_iff_strictMono_gateaux`** (**addition** complementing Proposition I.5.5):
   `StrictConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 0 < (F' u - F' v) (u - v)`.
   Inspection of the scanned source pages (printed pp. 25–26, PDF pp. 40–41) confirmed that
   Proposition I.5.5 in Ekeland and Témam states only the non-strict equivalence (`ConvexOn`
   $\Leftrightarrow$ monotone $F'$) and states neither direction of the strict case. Both
   directions of the strict equivalence hold under the same hypotheses and are proved in
   `strictConvexOn_iff_strictMono_gateaux`, clearly labelled as an addition in both the Lean
   docstring and `docs/proposals/ET-GATEAUX-CONVEXITY.md`.

## What Mathlib or the library already had

- **Mathlib (`Mathlib.Analysis.Convex.Deriv`):**
  - `ConvexOn.le_slope_of_hasDerivAt` (one-variable tangent-slope bound on a subset of `ℝ`), used
    along the segment `t ↦ F (u + t • (v - u))` on `[0, 1]` for the forward direction of
    `convexOn_iff_tangent_le`.
  - `MonotoneOn.convexOn_of_deriv` and `StrictMonoOn.strictConvexOn_of_deriv` (one-variable
    monotone/strictly monotone derivative criteria on a convex subset `D ⊆ ℝ`), used along `[0, 1]`
    for the converse directions of `convexOn_iff_monotone_gateaux` and
    `strictConvexOn_iff_strictMono_gateaux`.
  - Mathlib does not state Gâteaux-derivative characterizations of `ConvexOn` or `StrictConvexOn`
    on a convex subset of a general real normed space.
- **Library (`lean/AnalysisBase/Convex/`):**
  - `AnalysisBase.Convex.EkelandTemamBasics` contains private one-directional helpers
    `gradient_inequality` and `monotone_gradient` used internally for Propositions II.2.1–II.2.2,
    but no public theorems for Propositions I.5.4 or I.5.5 and no converse or strict results.
  - `AnalysisBase.Convex.subdifferential_monotone` (`lean/AnalysisBase/Convex/Conjugate.lean`)
    proves monotonicity of the extended-real subdifferential `∂f` without characterization of
    convexity.

## What was left out

Nothing was left out.

## New definitions

None. Convexity (`ConvexOn`), strict convexity (`StrictConvexOn`), directional derivatives
(`HasDerivAt`), and continuous linear functionals (`StrongDual ℝ E`) are all from Mathlib, and
monotonicity / strict monotonicity of `F'` on `C` are written directly in terms of the dual pairing
`(F' u - F' v) (u - v)`.

## Source notes and uncertainties

- In Ekeland and Témam (printed pp. 25–26), Proposition 5.5 introduces $F$ as a
  Gâteaux-differentiable function on a convex subset $\mathscr{A} \subset V$ into $\mathbb{R}$, and
  then equation (5.20) and the first line of the converse proof print $V$ where $\mathscr{A}$ is
  meant ($F$ and $F'$ are only defined on $\mathscr{A}$). We quantify over `u, v ∈ C` throughout.
- As in `EkelandTemamBasics`, Gâteaux differentiability at `x ∈ C` is expressed via Mathlib's
  two-sided `HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0` for all `v : E` (equivalent to
  Ekeland and Témam's right-hand limit `λ → 0⁺` in Definition I.5.2 because `v ↦ F' x v` is linear,
  replacing `v` by `-v` for `t < 0`).
