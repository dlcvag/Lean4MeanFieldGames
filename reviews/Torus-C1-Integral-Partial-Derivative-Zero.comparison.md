# Fidelity Comparison: `Torus-C1-Integral-Partial-Derivative-Zero`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Corollary 8.10, p. 215 (fundamental theorem of calculus), applied coordinatewise on the periodic unit cell $(0, 1]^d$ with $\mathbb{Z}^d$-periodic endpoint cancellation.
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, coordinate index $i \in \{1, \dots, d\}$, and a $C^1$, $\mathbb{Z}^d$-periodic function $f : \mathbb{R}^d \to \mathbb{R}$:
  - **Conclusion**:
    $$\int_{(0, 1]^d} \partial_{x_i} f(x) \, dx = 0.$$

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$. |
| `{f : EuclideanSpace ℝ (Fin d) → ℝ}` | `source` | Function on $\mathbb{R}^d$. |
| `(hf : ContDiff ℝ 1 f)` | `source` | $C^1$ regularity of $f$. |
| `(hfp : IsPeriodic f)` | `source` | $\mathbb{Z}^d$-periodicity of $f$. |
| `(i : Fin d)` | `source` | Coordinate index $i \in \{1, \dots, d\}$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal identity (`= 0`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.partialDeriv`: previously audited and verified (`Smooth-Periodic-Function`).
  - `AnalysisBase.Domains.euclideanCell`: previously audited and verified (`Torus-Measure`).
  - `ContDiff`: standard Mathlib definition.
- **Vacuity & junk-value check**: Since $f$ is $C^1$ on $\mathbb{R}^d$, its Fréchet derivative (`fderiv`, hence `partialDeriv i f`) exists everywhere and is continuous, hence integrable on the bounded cell `euclideanCell d = (0, 1]^d`. Therefore the Bochner integral equals $0$ because the antiderivative cancels at the periodic endpoints, not because of non-integrability (`0` junk value).
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderGreen.lean` has the identical signature for `integral_partialDeriv_eq_zero_c1`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-C1-Integral-Partial-Derivative-Zero`.
