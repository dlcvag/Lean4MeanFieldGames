# Fidelity Comparison: `Cylinder-Classical-Spatial-Green`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Corollary 8.10, p. 215 (one-dimensional integration by parts), applied coordinatewise on the periodic spatial torus $\mathbb{T}^d$ and integrated over time $t \in [0, T]$ by Fubini's theorem (Theorem 4.9).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, time horizon $T \in \mathbb{R}$, spatial coordinate index $i \in \{1, \dots, d\}$, and $C^1$ spatially $1$-periodic functions $u, v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ descended to $\mathbb{R} \times \mathbb{T}^d$:
  - **Conclusion**:
    $$\int_{Q_T} \partial_{x_i} u(z) \, v(z) \, d\mu_{Q_T}(z) = - \int_{Q_T} u(z) \, \partial_{x_i} v(z) \, d\mu_{Q_T}(z).$$

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial torus dimension $d$. |
| `(T : ℝ)` | `source` | Time horizon $T$. |
| `(u v : C1PeriodicTest d)` | `source` | Classical $C^1$ spatially periodic test functions on the cylinder (ruled in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`, Decision D2). |
| `C1PeriodicTest.toFun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` | `source` | Underlying function on $\mathbb{R} \times \mathbb{R}^d$. |
| `C1PeriodicTest.contDiff : ContDiff ℝ 1 toFun` | `source` | $C^1$ regularity in $(t, x)$. |
| `C1PeriodicTest.periodic : ∀ t, IsPeriodic (fun x => toFun (t, x))` | `source` | Spatial $\mathbb{Z}^d$-periodicity at each time $t$. |
| `(i : Fin d)` | `source` | Spatial coordinate index $i \in \{1, \dots, d\}$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal identity (`=...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.C1PeriodicTest`, `C1PeriodicTest.toCylinder`, `C1PeriodicTest.spaceDeriv`: previously audited and verified (`Cylinder-Test-Function`).
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: product measure `(volume.restrict (Set.Ioo 0 T)).prod (torusMeasure d)`, previously audited and verified (`Cylinder-Measure`).
- **Vacuity & junk-value check**: For any $u, v : \text{C1PeriodicTest } d$, both $u.\text{spaceDeriv } i \cdot v.\text{toCylinder}$ and $u.\text{toCylinder} \cdot v.\text{spaceDeriv } i$ are bounded and measurable on the finite-measure set $[0, T] \times \mathbb{T}^d$, hence integrable on $Q_T$ (proved in lines 425-428 of `CylinderGreen.lean`), so neither Bochner integral defaults to `0` by non-integrability. Similarly `fderiv` inside `spaceDeriv` is evaluated on $C^1$ functions (`u.contDiff`, `v.contDiff`), which are differentiable everywhere.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderGreen.lean` has the identical signature for `spatial_green_c1`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Classical-Spatial-Green`.
