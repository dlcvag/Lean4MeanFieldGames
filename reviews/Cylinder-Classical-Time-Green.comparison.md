# Fidelity Comparison: `Cylinder-Classical-Time-Green`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Corollary 8.10, p. 215, equation (11) (one-dimensional integration by parts on $[0, T]$), applied to the $C^1$ time fibers of spatially $1$-periodic functions $u, v$ and integrated over $\mathbb{T}^d$ by Fubini's theorem (Theorem 4.9).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, time horizon $T \ge 0$, and $C^1$ spatially $1$-periodic functions $u, v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ descended to $\mathbb{R} \times \mathbb{T}^d$:
  - **Conclusion**:
    $$\int_{Q_T} u(z) \, \partial_t v(z) \, d\mu_{Q_T}(z) = \int_{\mathbb{T}^d} u(T, x) v(T, x) \, d\mu_{\mathbb{T}^d}(x) - \int_{\mathbb{T}^d} u(0, x) v(0, x) \, d\mu_{\mathbb{T}^d}(x) - \int_{Q_T} \partial_t u(z) \, v(z) \, d\mu_{Q_T}(z).$$

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial torus dimension $d$. |
| `{T : ℝ}` | `source` | Time horizon $T$. |
| `(hT : 0 ≤ T)` | `source` | Non-negative time horizon $T \ge 0$. |
| `(u v : C1PeriodicTest d)` | `source` | Classical $C^1$ spatially periodic test functions on the cylinder (ruled in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`, Decision D2). |
| `C1PeriodicTest.toFun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` | `source` | Underlying function on $\mathbb{R} \times \mathbb{R}^d$. |
| `C1PeriodicTest.contDiff : ContDiff ℝ 1 toFun` | `source` | $C^1$ regularity in $(t, x)$. |
| `C1PeriodicTest.periodic : ∀ t, IsPeriodic (fun x => toFun (t, x))` | `source` | Spatial $\mathbb{Z}^d$-periodicity at each time $t$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal identity (`=...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.C1PeriodicTest`, `C1PeriodicTest.toCylinder`, `C1PeriodicTest.timeDeriv`: previously audited and verified (`Cylinder-Test-Function`).
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: product measure `(volume.restrict (Set.Ioo 0 T)).prod (torusMeasure d)`, previously audited and verified (`Cylinder-Measure`).
  - `AnalysisBase.Domains.torusMeasure`: Haar/Lebesgue probability measure on `UnitAddTorus (Fin d)`.
- **Vacuity & junk-value check**: All four integrands ($u \, \partial_t v$, $\partial_t u \, v$ on $Q_T$, and $u(0, \cdot) v(0, \cdot)$, $u(T, \cdot) v(T, \cdot)$ on $\mathbb{T}^d$) are bounded measurable functions on finite measure spaces, hence integrable (proved in lines 127-134 of `CylinderGreen.lean`), so no Bochner integral defaults to `0` by non-integrability. Likewise `fderiv` in `timeDeriv` is evaluated on $C^1$ functions (`u.contDiff`, `v.contDiff`).
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderGreen.lean` has the identical signature for `green_c1`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Classical-Time-Green`.
