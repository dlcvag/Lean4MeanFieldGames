# Fidelity Comparison: `Cylinder-AC-Time-Green`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Corollary 8.10, p. 215, equation (11) (one-dimensional integration by parts for absolutely continuous functions on $[0, T]$) combined with Theorem 4.9 (Fubini-Tonelli) on the cylinder $Q_T = [0, T] \times \mathbb{T}^d$.
- **Premises and quantifiers**:
  - For dimension $d \ge 0$ and time horizon $T \ge 0$:
  - Let $u, v, du, dv : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$ be functions such that:
    - For $\mu_{\mathbb{T}^d}$-almost every $x \in \mathbb{T}^d$, the time fibers $t \mapsto u(t, x)$ and $t \mapsto v(t, x)$ are absolutely continuous on $[0, T]$.
    - For $\mu_{Q_T}$-almost every $z = (t, x)$, $\partial_t u(t, x) = du(t, x)$ and $\partial_t v(t, x) = dv(t, x)$.
    - The product functions $u \, dv$ and $du \, v$ are integrable on $Q_T$ with respect to $\mu_{Q_T}$, and the boundary slices $u(0, \cdot) v(0, \cdot)$ and $u(T, \cdot) v(T, \cdot)$ are integrable on $\mathbb{T}^d$ with respect to $\mu_{\mathbb{T}^d}$.
  - **Conclusion**:
    $$\int_{Q_T} u(z) \, dv(z) \, d\mu_{Q_T}(z) = \int_{\mathbb{T}^d} u(T, x) v(T, x) \, d\mu_{\mathbb{T}^d}(x) - \int_{\mathbb{T}^d} u(0, x) v(0, x) \, d\mu_{\mathbb{T}^d}(x) - \int_{Q_T} du(z) \, v(z) \, d\mu_{Q_T}(z).$$

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial torus dimension $d$. |
| `{T : ℝ}` | `source` | Time horizon $T$. |
| `(hT : 0 ≤ T)` | `source` | Non-negative time horizon $T \ge 0$. |
| `{u v du dv : ℝ × UnitAddTorus (Fin d) → ℝ}` | `source` | Functions $u, v$ and their pointwise a.e. time derivatives $du, dv$. |
| `(hu : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => u (t, x)) 0 T)` | `source` | Fiberwise absolute continuity of $u(\cdot, x)$ on $[0, T]$ for a.e. $x \in \mathbb{T}^d$. |
| `(hv : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => v (t, x)) 0 T)` | `source` | Fiberwise absolute continuity of $v(\cdot, x)$ on $[0, T]$ for a.e. $x \in \mathbb{T}^d$. |
| `(hdu : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => u (t, z.2)) (du z) z.1)` | `source` | A.e. pointwise time derivative $du$ of $u$ on $Q_T$. |
| `(hdv : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => v (t, z.2)) (dv z) z.1)` | `source` | A.e. pointwise time derivative $dv$ of $v$ on $Q_T$. |
| `(huv : Integrable (fun z => u z * dv z) (cylinderMeasure d T))` | `source` | Integrability of $u \, dv$ on $Q_T$. |
| `(hvu : Integrable (fun z => du z * v z) (cylinderMeasure d T))` | `source` | Integrability of $du \, v$ on $Q_T$. |
| `(hzero : Integrable (fun x => u (0, x) * v (0, x)) (torusMeasure d))` | `source` | Integrability of initial boundary product $u(0, \cdot) v(0, \cdot)$ on $\mathbb{T}^d$. |
| `(hterm : Integrable (fun x => u (T, x) * v (T, x)) (torusMeasure d))` | `source` | Integrability of terminal boundary product $u(T, \cdot) v(T, \cdot)$ on $\mathbb{T}^d$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal identity (`=...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: product measure `(volume.restrict (Set.Icc 0 T)).prod (torusMeasure d)`, previously audited and verified (`Cylinder-Measure`).
  - `AnalysisBase.Domains.torusMeasure`: Haar/Lebesgue probability measure on `UnitAddTorus (Fin d)`.
  - `AbsolutelyContinuousOnInterval`, `HasDerivAt`, `MeasureTheory.Integrable`: standard Mathlib definitions.
- **Vacuity & junk-value check**: All four integrals in the identity have explicit `Integrable` hypotheses (`huv`, `hvu`, `hzero`, `hterm`), so no Bochner integral can default to `0` by non-integrability.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderGreen.lean` has the identical signature for `green`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-AC-Time-Green`.
