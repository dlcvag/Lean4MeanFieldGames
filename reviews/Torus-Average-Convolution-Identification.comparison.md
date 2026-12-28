# Fidelity Comparison: `Torus-Average-Convolution-Identification`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Theorem 4.15 (pp. 104–105, Fubini-Tonelli step for convolution of integrable functions), adapted to the compact torus $\mathbb{T}^d$ with normalized Haar measure $\mu_{\mathbb{T}^d}$ per Decision D1 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, exponent $1 \le p \le \infty$, a continuous kernel $\kappa : \mathbb{T}^d \to \mathbb{R}$, and an $L^p$ class $u \in L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})$:
  - **Conclusion**: The convolution integrand $(a, x) \mapsto \kappa(a) \, u(x - a)$ is integrable on the product space $\mathbb{T}^d \times \mathbb{T}^d$ with respect to $\mu_{\mathbb{T}^d} \otimes \mu_{\mathbb{T}^d}$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Torus dimension $d$. |
| `{p : ENNReal}` | `source` | Lebesgue exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Hypothesis $1 \le p \le \infty$. |
| `{κ : UnitAddTorus (Fin d) → ℝ}` | `source` | Continuous convolution kernel on $\mathbb{T}^d$. |
| `(hκ : Continuous κ)` | `source` | Continuity of $\kappa$ on the compact torus $\mathbb{T}^d$. |
| `(u : Lp ℝ p (torusMeasure d))` | `source` | Input function class $u \in L^p(\mathbb{T}^d)$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal statement (`Integrable ...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Domains.torusMeasure`: normalized Haar probability measure on `UnitAddTorus (Fin d)`, previously audited and verified (`Torus-Measure`).
  - `MeasureTheory.Lp`, `MeasureTheory.Integrable`, `Continuous`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Non-vacuous for all $d$, $1 \le p \le \infty$, continuous $\kappa$, and $u \in L^p(\mathbb{T}^d)$. Since $(a, x) \mapsto x - a$ is measure-preserving in the second variable on $\mathbb{T}^d \times \mathbb{T}^d$, integrability holds regardless of the representative chosen for $u \in L^p(\mathbb{T}^d)$.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/TorusDensity.lean` has the identical signature for `integrable_convolution_prod`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-Average-Convolution-Identification`.
