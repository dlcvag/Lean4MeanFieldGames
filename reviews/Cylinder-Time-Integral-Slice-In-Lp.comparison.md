# Fidelity Comparison: `Cylinder-Time-Integral-Slice-In-Lp`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Theorem 8.2 & Remark 5 (p. 204), Lemmas 8.1–8.2 (pp. 204–205), Theorem 4.6 (Hölder's inequality, p. 90), and Theorem 4.9 (Fubini-Tonelli, p. 91).
- **Premises and quantifiers**:
  - For spatial torus dimension $d \ge 0$, time horizon $T \in \mathbb{R}$, times $a, b \in [0, T]$, exponent $1 \le p \le \infty$, and a function $g \in L^p(Q_T, \mu_{Q_T})$:
  - **Conclusion**: The spatial function $x \mapsto \int_a^b g(s, x) \, ds$ belongs to $L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})$.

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

- **Quantifier order and dependencies**: Universal implication (`MemLp ... p (torusMeasure d)`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: product measure `(volume.restrict (Set.Ioo 0 T)).prod (torusMeasure d)`, previously audited and verified (`Cylinder-Measure`).
  - `AnalysisBase.Domains.torusMeasure`: Haar/Lebesgue probability measure on `UnitAddTorus (Fin d)`.
  - `MeasureTheory.MemLp`, `intervalIntegral`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Since `hg : MemLp g p (cylinderMeasure d T)` with `1 ≤ p` and `a, b ∈ Icc 0 T`, the time fiber $s \mapsto g(s, x)$ is interval integrable on $[a, b]$ for $\mu_{\mathbb{T}^d}$-a.e. $x \in \mathbb{T}^d$, so the interval integral does not default to `0` by non-integrability.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderRepresentative.lean` has the identical signature for `memLp_intervalSlice`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Time-Integral-Slice-In-Lp`.
