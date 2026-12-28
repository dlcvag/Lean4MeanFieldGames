# Fidelity Comparison: `Cylinder-AC-Holder-Time-Green`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Bogachev2007`, Vol. I, Theorem 5.3.6 (integration by parts for absolutely continuous functions on $[0, T]$) combined with `@Brezis2011`, Theorem 4.9 (Fubini-Tonelli) and Theorem 4.6 (Hölder's inequality for conjugate exponents $1/p + 1/q = 1$).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, time horizon $T \ge 0$, and conjugate exponents $p, q \in [1, \infty]$ with $1/p + 1/q = 1$:
  - Let $u, v, du, dv : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$ be functions such that:
    - For $\mu_{\mathbb{T}^d}$-almost every $x \in \mathbb{T}^d$, $t \mapsto u(t, x)$ and $t \mapsto v(t, x)$ are absolutely continuous on $[0, T]$.
    - For $\mu_{Q_T}$-almost every $z = (t, x)$, $\partial_t u(t, x) = du(t, x)$ and $\partial_t v(t, x) = dv(t, x)$.
    - $u, du \in L^p(Q_T)$ and $v, dv \in L^q(Q_T)$, with boundary slices $u(0, \cdot), u(T, \cdot) \in L^p(\mathbb{T}^d)$ and $v(0, \cdot), v(T, \cdot) \in L^q(\mathbb{T}^d)$.
  - **Conclusion**:
    $$\int_{Q_T} u(z) \, dv(z) \, d\mu_{Q_T}(z) = \int_{\mathbb{T}^d} u(T, x) v(T, x) \, d\mu_{\mathbb{T}^d}(x) - \int_{\mathbb{T}^d} u(0, x) v(0, x) \, d\mu_{\mathbb{T}^d}(x) - \int_{Q_T} du(z) \, v(z) \, d\mu_{Q_T}(z).$$

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial torus dimension $d$. |
| `{T : ℝ}` | `source` | Time horizon $T$. |
| `{p q : ℝ≥0∞}` | `source` | Conjugate Lebesgue exponents $p, q \in [1, \infty]$. |
| `[ENNReal.HolderTriple p q 1]` | `source` | Conjugate condition $1/p + 1/q = 1$. |
| `(hT : 0 ≤ T)` | `source` | Non-negative time horizon $T \ge 0$. |
| `{u v du dv : ℝ × UnitAddTorus (Fin d) → ℝ}` | `source` | Functions $u, v$ and their pointwise a.e. time derivatives $du, dv$. |
| `(hu : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => u (t, x)) 0 T)` | `source` | Fiberwise absolute continuity of $u(\cdot, x)$ on $[0, T]$ for a.e. $x \in \mathbb{T}^d$. |
| `(hv : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => v (t, x)) 0 T)` | `source` | Fiberwise absolute continuity of $v(\cdot, x)$ on $[0, T]$ for a.e. $x \in \mathbb{T}^d$. |
| `(hdu : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => u (t, z.2)) (du z) z.1)` | `source` | A.e. pointwise time derivative $du$ of $u$ on $Q_T$. |
| `(hdv : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => v (t, z.2)) (dv z) z.1)` | `source` | A.e. pointwise time derivative $dv$ of $v$ on $Q_T$. |
| `(huLp : MemLp u p (cylinderMeasure d T))` | `source` | $u \in L^p(Q_T)$. |
| `(hvLp : MemLp v q (cylinderMeasure d T))` | `source` | $v \in L^q(Q_T)$. |
| `(hduLp : MemLp du p (cylinderMeasure d T))` | `source` | $du \in L^p(Q_T)$. |
| `(hdvLp : MemLp dv q (cylinderMeasure d T))` | `source` | $dv \in L^q(Q_T)$. |
| `(hu0 : MemLp (fun x => u (0, x)) p (torusMeasure d))` | `source` | Initial slice $u(0, \cdot) \in L^p(\mathbb{T}^d)$. |
| `(hv0 : MemLp (fun x => v (0, x)) q (torusMeasure d))` | `source` | Initial slice $v(0, \cdot) \in L^q(\mathbb{T}^d)$. |
| `(huT : MemLp (fun x => u (T, x)) p (torusMeasure d))` | `source` | Terminal slice $u(T, \cdot) \in L^p(\mathbb{T}^d)$. |
| `(hvT : MemLp (fun x => v (T, x)) q (torusMeasure d))` | `source` | Terminal slice $v(T, \cdot) \in L^q(\mathbb{T}^d)$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal theorem (`=...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.cylinderMeasure`: product measure `(volume.restrict (Set.Icc 0 T)).prod (torusMeasure d)`, previously audited and verified (`Cylinder-Measure`).
  - `AnalysisBase.Sobolev.torusMeasure`: Haar/Lebesgue probability measure on `UnitAddTorus (Fin d)`.
  - `AbsolutelyContinuousOnInterval`, `HasDerivAt`, `MemLp`, `ENNReal.HolderTriple`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Every integral in the conclusion is over a product of an $L^p$ function and an $L^q$ function with `[ENNReal.HolderTriple p q 1]`, which is guaranteed integrable by Hölder's inequality (`MemLp.integrable_mul`); thus none of the Bochner integrals can evaluate to the non-integrable junk value `0`.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderGreen.lean` has the identical signature for `green_holder`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-AC-Holder-Time-Green`.
