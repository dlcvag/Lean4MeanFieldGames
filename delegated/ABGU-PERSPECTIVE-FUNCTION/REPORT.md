# Report: `ABGU-PERSPECTIVE-FUNCTION`

## 1. What Was Stated and Proved

All seven items requested in `TASK.md` are stated in `docs/proposals/ABGU-PERSPECTIVE-FUNCTION.md`
and proved without `sorry` or extra axioms in `lean/AnalysisBase/Convex/Perspective.lean`
(`namespace AnalysisBase.Convex`), as eight theorems (splitting item (6) into its convex
monotonicity inequality and its strict-convexity equality characterization, matching items (3) and
(4)):

1. **`AnalysisBase.Convex.hasFDerivAt_perspective`** (item 1 — Remark 2.1, `rem:Lagrangian`,
   `eq:pers-derivatives`, lines 438–444 of `main.tex`): for `0 < m` and pointwise derivative
   `HasDerivAt L (L' (j / m)) (j / m)`, proves joint Fréchet differentiability `HasFDerivAt` of
   `(j', m') ↦ m' * L (j' / m')` at `(j, m)` together with both coordinate partial derivatives
   `HasDerivAt` in `j` (`L' (j / m)`) and in `m` (`-(L' (j / m)) * (j / m) + L (j / m)`).
2. **`AnalysisBase.Convex.perspective_euler`** (item 2 — Euler's 1-homogeneity identity, used at
   lines 641–643 and 1270–1274): for `0 < m`,
   `L' (j / m) * j + (-(L' (j / m)) * (j / m) + L (j / m)) * m = m * L (j / m)`.
3. **`AnalysisBase.Convex.perspective_tangent_le`** (item 3 — Lemma 2.2, `lem:pers-mu`, lines
   449–461): for `ConvexOn ℝ univ L`, `0 < m`, `0 < m₀`, and `HasDerivAt L (L' (j / m)) (j / m)`,
   `L' (j / m) * j₀ + (-(L' (j / m)) * (j / m) + L (j / m)) * m₀ ≤ m₀ * L (j₀ / m₀)`, proved via
   the tangent inequality for `L` at `j / m` evaluated at `j₀ / m₀`.
4. **`AnalysisBase.Convex.perspective_tangent_eq_iff`** (item 4 — equality case of Lemma 2.2 under
   strict convexity, used at lines 645–650): under `StrictConvexOn ℝ univ L`, `0 < m`, `0 < m₀`,
   and `HasDerivAt L (L' (j / m)) (j / m)`, equality in `perspective_tangent_le` holds if and only
   if `j / m = j₀ / m₀`.
5. **`AnalysisBase.Convex.convexOn_perspective`** (item 5 — Remark 2.1, `rem:Lagrangian`, line
   446): for `ConvexOn ℝ univ L`, `ConvexOn ℝ (univ ×ˢ Ioi (0 : ℝ)) (fun p => p.2 * L (p.1 / p.2))`.
6. **`AnalysisBase.Convex.perspective_monotone_nonneg`** (item 6, convex part — uniqueness
   integrand, lines 640–648, and Proposition 3.14, `Monotonicity theorem`, lines 1119–1134): for
   `ConvexOn ℝ univ L`, `0 < m₁`, `0 < m₂`, and derivatives at `j₁ / m₁` and `j₂ / m₂`,
   `0 ≤ (Gj j₁ m₁ - Gj j₂ m₂) * (j₁ - j₂) + (Gm j₁ m₁ - Gm j₂ m₂) * (m₁ - m₂)`, proved from
   `perspective_euler` and `perspective_tangent_le` applied twice.
7. **`AnalysisBase.Convex.perspective_monotone_eq_zero_iff`** (item 6, strict-convexity equality
   characterization — Theorem 1.2 proof, lines 640–652): under `StrictConvexOn ℝ univ L`, the
   monotonicity pairing vanishes if and only if `j₁ / m₁ = j₂ / m₂`.
8. **`AnalysisBase.Convex.perspective_legendre_eq`** (item 7 — `gen_pers_func` and
   `non-sing pers func`, lines 323–330, with `Legendre trans`, line 263): for `0 < m`, if
   `L (j / m) = ⨆ p : ℝ, (-((j / m) * p) - h p)` and `p ↦ -((j / m) * p) - h p` attains a global
   maximum on `ℝ`, then `p ↦ -(j * p) - m * h p` attains a global maximum on `ℝ` with value
   `m * L (j / m)` and `(⨆ p : ℝ, (-(j * p) - m * h p)) = m * L (j / m)`.

## 2. What Mathlib and the Library Already Had, and Relation to `MFG.Potential.perspective`

- **Mathlib:** Mathlib has slope bounds for one-variable convex functions
  (`ConvexOn.le_slope_of_hasDerivAt`, `ConvexOn.slope_le_of_hasDerivAt` in
  `Mathlib.Analysis.Convex.Deriv`) and standard Fréchet/scalar derivative rules
  (`HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.mul`,
  `hasDerivAt_inv`), as well as `convexOn_iff_div` (`Mathlib.Analysis.Convex.Function`), which
  reformulates convexity via weights `a / (a + b)` and `b / (a + b)` on a single space. It has
  **no** definition or theorem for the perspective `(x, m) ↦ m • L (m⁻¹ • x)` or
  `(j, m) ↦ m * L (j / m)` on a product with `Ioi 0`.
- **`AnalysisBase`:** `AnalysisBase.Convex.GateauxConvexity` proves general normed-space
  characterizations of convexity and strict convexity via supporting hyperplanes and monotonicity
  of Gâteaux derivatives (`convexOn_iff_tangent_le`, `strictConvexOn_iff_tangent_lt`,
  `convexOn_iff_monotone_gateaux`, `strictConvexOn_iff_strictMono_gateaux`), but contains nothing
  specific to perspective functions. `docs/GR_VARIATIONAL_PLAN.md` (Group G5) plans an
  `EReal`-valued normed-space `AnalysisBase.Convex.perspective`, not yet on `main`.
- **Relation to `MFG.Potential.perspective` (`lean/MFG/Potential/Defect.lean`):**
  `MFG.Potential.perspective` defines, for a normed space `E` and `L_EReal : E → EReal`,
  `perspective L_EReal m w = (m : EReal) * L_EReal (-m⁻¹ • w)` when `0 < m`, `0` when
  `m = 0 ∧ w = 0`, and `⊤` otherwise, following Gomes–Ricciardi's continuity-equation flux sign
  `w = -m ∇_p H` where `L_EReal(v) = sup_p (⟪v, p⟫ - H(p))`. In contrast, Almadeh, Bakaryan, Gomes,
  and Üçer absorb the minus sign into the 1D Legendre transform `L(x, v) = sup_p (-v p - H(x, p))`
  (`Legendre trans`, line 263) and work on `{m > 0}` with the real-valued unsigned quotient
  `G(j, m) = m * L(j / m)` (`non-sing pers func`, line 327). For `E = ℝ`, `0 < m`, and real-valued
  `L : ℝ → ℝ`, the two are related by argument-order swap and sign flip in the flux variable:
  `(MFG.Potential.perspective (fun v : ℝ => (L v : EReal)) m (-j)).toReal = m * L (j / m)` (or
  equivalently `MFG.Potential.perspective (fun v : ℝ => (L (-v) : EReal)) m j = ((m * L (j / m) : ℝ) : EReal)`).
  Per the layering rule (`AnalysisBase ← PDEBase ← MFG`), `AnalysisBase.Convex.Perspective` does
  not import `MFG`.

## 3. What Was Left Out

Nothing from `TASK.md` was left out; all seven items are proved.

## 4. New Definitions Needing Owner Approval

**None.** No public `def`, `abbrev`, or `structure` was added (only two `private` helper lemmas
`scalar_tangent_le` and `scalar_tangent_lt` inside `Perspective.lean`). Writing the signatures
directly in Mathlib terms avoids any `Spec/` modification, allows a standalone challenge file
`Challenges/AnalysisBase/Convex/Perspective.lean` to import `Mathlib` alone, matches the paper
draft's `Fj` and `Fm` formulas (`docs/drafts/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`,
lines 88–94) immediately upon unfolding, and avoids colliding with the planned `EReal`-valued
`AnalysisBase.Convex.perspective` in `docs/GR_VARIATIONAL_PLAN.md` (Group G5).

## 5. Where the Paper's Argument Needed More (or Less) Than Stated

1. **Pointwise differentiability in `eq:pers-derivatives` (lines 427, 438–446):** Remark 2.1 states
   the derivative formulas in the setting `L ∈ C¹([0, 1] × ℝ)`. For fixed `x`, joint Fréchet
   differentiability of `(j', m') ↦ m' * L(j' / m')` at `(j, m)` with `m > 0` requires only
   pointwise differentiability `HasDerivAt L (L' (j / m)) (j / m)` at the single point `v = j / m`,
   with no continuity of `L'` and no convexity of `L`.
2. **Euler's identity and positivity of `m` (lines 641–643, 1270–1274):** Used without separate
   lemma statement in Theorem 1.2 and Proposition 3.19. In Lean, where `j / 0 = 0`, the hypothesis
   `0 < m` (`m ≠ 0`) is essential: at `m = 0`, the left-hand side reduces to `L'(0) * j` while the
   right-hand side is `0`, which fails whenever `L'(0) ≠ 0` and `j ≠ 0`.
3. **Hypotheses of Lemma 2.2 (`lem:pers-mu`, lines 449–461):** Stated under full Assumption 1
   (`assump:H`), whereas the proof uses only convexity of `L(x, ·)` on `ℝ`, differentiability at
   `j / m`, and `m, m₀ > 0`.
4. **Joint convexity (`rem:Lagrangian`, line 446):** Remark 2.1 deduces convexity of `F(x, ·, ·)`
   from `gen_pers_func` as a supremum of affine maps. On `ℝ × (0, ∞)`, convexity of
   `(j, m) ↦ m * L(j / m)` holds directly for any `ConvexOn ℝ univ L`, even if `L` is neither
   differentiable nor a Legendre conjugate.
5. **Monotonicity route in Proposition 3.14 (`Monotonicity theorem`, lines 1125–1133) and ray
   degeneracy in Theorem 1.2 (lines 640–652):** Proposition 3.14 asserts that the perspective part
   of `A_ε` is the Gâteaux derivative of `J(w) = ∫_Ω F̃(t, x, w_t, w_x + ε)` without justifying
   differentiation under the integral sign on `W^{1,q}_0` (`SOURCE_GAP` in
   `AlmadehBakaryanGomesUcer2026-graph.md`, line 81). `perspective_monotone_nonneg` supplies the
   pointwise convexity inequality directly (matching Design Decision 10 of `DESIGN.md`). Under
   strict convexity (`perspective_monotone_eq_zero_iff`), 1-homogeneity along rays implies that
   vanishing of the monotonicity pairing gives `j₁ / m₁ = j₂ / m₂` rather than `(j₁, m₁) = (j₂, m₂)`.
6. **Conditional supremum vacuity in `non-sing pers func` (lines 323–330):** Because Lean's
   `⨆ p : ℝ, f p` returns `0` when `f` is unbounded above, formalizing "attained" in item (7)
   merely as `∃ p₀, -((j / m) * p₀) - h p₀ = L (j / m)` alongside
   `L (j / m) = ⨆ p, (-((j / m) * p) - h p)` would admit unbounded functions: for `h(p) = -p^3`,
   `j = 0`, `m = 1`, `p ↦ p^3` is unbounded above, yet Lean evaluates `⨆ p : ℝ, p^3 = 0 = 0^3` at
   `p₀ = 0`. Stating attainment as existence of a global maximizer
   `∃ p₀, ∀ p, -((j / m) * p) - h p ≤ -((j / m) * p₀) - h p₀` (ensured in the paper by continuity
   and superlinearity of `H(x, ·)` in Assumption 1, line 419) forces `BddAbove` for both suprema.

## 6. Points of Uncertainty / Owner Choices

- Item (6) is split into `perspective_monotone_nonneg` (`ConvexOn`) and
  `perspective_monotone_eq_zero_iff` (`StrictConvexOn`), mirroring items (3) and (4), so that
  operator monotonicity (Proposition 3.14) does not require strict convexity; these can be merged
  or kept separate when notes and challenges are created.
- In `perspective_tangent_le`, `(j₀ : ℝ)` is explicit (while `{j m m₀ : ℝ}` are inferred from `hm`,
  `hm₀`, `hL'`) so callers can instantiate the target flux `j₀` directly without named arguments.

## 7. Verification

- `lake build AnalysisBase.Convex.Perspective check_axioms`: passed with zero warnings on our code.
- `lake exe check_axioms AnalysisBase.Convex.Perspective`: `check_axioms: OK (25 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (9834 declarations in 425 modules)`,
  `check_axioms: OK (8995 declarations)`, `coherence: 453 notes, 0 problems`).
