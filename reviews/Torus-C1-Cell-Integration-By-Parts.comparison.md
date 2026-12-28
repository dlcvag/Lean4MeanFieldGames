# Fidelity Comparison: `Torus-C1-Cell-Integration-By-Parts`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Corollary 8.10, p. 215 (one-dimensional integration by parts), applied coordinatewise on the periodic unit cell $(0, 1]^d$ with $\mathbb{Z}^d$-periodic endpoint cancellation.
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, coordinate index $i \in \{1, \dots, d\}$, and $C^1$, $\mathbb{Z}^d$-periodic functions $f, g : \mathbb{R}^d \to \mathbb{R}$:
  - **Conclusion**:
    $$\int_{(0, 1]^d} \partial_{x_i} f(x) \, g(x) \, dx = - \int_{(0, 1]^d} f(x) \, \partial_{x_i} g(x) \, dx.$$

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$. |
| `{f g : EuclideanSpace ℝ (Fin d) → ℝ}` | `source` | Functions on $\mathbb{R}^d$. |
| `(hf : ContDiff ℝ 1 f)` | `source` | $C^1$ regularity of $f$. |
| `(hg : ContDiff ℝ 1 g)` | `source` | $C^1$ regularity of $g$. |
| `(hfp : IsPeriodic f)` | `source` | $\mathbb{Z}^d$-periodicity of $f$. |
| `(hgp : IsPeriodic g)` | `source` | $\mathbb{Z}^d$-periodicity of $g$. |
| `(i : Fin d)` | `source` | Coordinate index $i \in \{1, \dots, d\}$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal identity (`=...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.partialDeriv`: previously audited and verified (`Smooth-Periodic-Function`).
  - `AnalysisBase.Domains.euclideanCell`: previously audited and verified (`Torus-Measure`).
  - `ContDiff`: standard Mathlib definition.
- **Vacuity & junk-value check**: Since $f, g$ are $C^1$ on $\mathbb{R}^d$, their Fréchet derivatives (`fderiv`, hence `partialDeriv i`) exist everywhere and are continuous, and the products $(\partial_i f) g$ and $f (\partial_i g)$ are continuous on $\mathbb{R}^d$ and hence integrable on the bounded cell `euclideanCell d = (0, 1]^d`. Neither Bochner integral nor `fderiv` evaluates to a junk value `0`.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderGreen.lean` has the identical signature for `periodic_cell_integration_by_parts_c1`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-C1-Cell-Integration-By-Parts`.
