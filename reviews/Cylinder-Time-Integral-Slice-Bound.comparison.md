# Fidelity Comparison: `Cylinder-Time-Integral-Slice-Bound`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Theorem 8.2 & Remark 5 (p. 204), Lemmas 8.1–8.2 (pp. 204–205), Theorem 4.6 (Hölder's inequality, p. 90), and Theorem 4.9 (Fubini-Tonelli, p. 91).
- **Premises and quantifiers**:
  - For spatial torus dimension $d \ge 0$, time horizon $T \in \mathbb{R}$, times $a, b \in [0, T]$, exponent $1 \le p \le \infty$, and a function $g \in L^p(Q_T, \mu_{Q_T})$:
  - **Conclusion**: The spatial $L^p(\mathbb{T}^d)$ norm of the time integral $x \mapsto \int_a^b g(s, x) \, ds$ satisfies
    $$\left\|x \mapsto \int_a^b g(s, x) \, ds\right\|_{L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})} \le |b - a|^{1 - 1/p} \, \|g\|_{L^p(Q_T, \mu_{Q_T})}$$
    (with $1/\infty = 0$).

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial torus dimension $d$. |
| `{T a b : ℝ}` | `source` | Time horizon $T$ and interval endpoints $a, b$. |
| `{p : ENNReal}` | `source` | Lebesgue exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Hypothesis $1 \le p \le \infty$. |
| `(ha : a ∈ Set.Icc 0 T)` | `source` | Endpoint $a \in [0, T]$. |
| `(hb : b ∈ Set.Icc 0 T)` | `source` | Endpoint $b \in [0, T]$. |
| `{g : ℝ × UnitAddTorus (Fin d) → ℝ}` | `source` | Function on the cylinder $\mathbb{R} \times \mathbb{T}^d$. |
| `(hg : MemLp g p (cylinderMeasure d T))` | `source` | Membership $g \in L^p(Q_T)$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal inequality (`≤`); the prefactor `ENNReal.ofReal |b - a| ^ (1 - p.toReal⁻¹)` depends only on $a, b, p$, matching the source.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: product measure `(volume.restrict (Set.Ioo 0 T)).prod (torusMeasure d)`, previously audited and verified (`Cylinder-Measure`).
  - `AnalysisBase.Domains.torusMeasure`: Haar/Lebesgue probability measure on `UnitAddTorus (Fin d)`.
  - `MeasureTheory.eLpNorm`, `MeasureTheory.MemLp`, `intervalIntegral`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Since `hg : MemLp g p (cylinderMeasure d T)` with `1 ≤ p` and finite measure on $[a, b] \times \mathbb{T}^d$, $g$ is integrable on $[a, b] \times \mathbb{T}^d$ and its time fiber $s \mapsto g(s, x)$ is interval integrable on $[a, b]$ for $\mu_{\mathbb{T}^d}$-a.e. $x \in \mathbb{T}^d$, so the interval integral does not default to `0` by non-integrability. At $p = \infty$, `p.toReal⁻¹ = 0` so `1 - p.toReal⁻¹ = 1`, matching $1 - 1/\infty = 1$.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderRepresentative.lean` has the identical signature for `eLpNorm_intervalSlice_le`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Time-Integral-Slice-Bound`.
