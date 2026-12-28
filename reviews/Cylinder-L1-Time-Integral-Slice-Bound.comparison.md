# Fidelity Comparison: `Cylinder-L1-Time-Integral-Slice-Bound`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Theorem 8.2 & Remark 5 (p. 204), Lemmas 8.1–8.2 (pp. 204–205), and Theorem 4.9 (Fubini-Tonelli, p. 91).
- **Premises and quantifiers**:
  - For spatial torus dimension $d \ge 0$, time horizon $T \in \mathbb{R}$, times $a, b \in [0, T]$, and an integrable function $g \in L^1(Q_T, \mu_{Q_T})$:
  - **Conclusion**: The spatial $L^1(\mathbb{T}^d)$ norm of the time integral $x \mapsto \int_a^b g(s, x) \, ds$ satisfies
    $$\left\|x \mapsto \int_a^b g(s, x) \, ds\right\|_{L^1(\mathbb{T}^d, \mu_{\mathbb{T}^d})} \le \left|\int_a^b \int_{\mathbb{T}^d} \|g(s, x)\| \, d\mu_{\mathbb{T}^d}(x) \, ds\right|.$$

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial torus dimension $d$. |
| `{T a b : ℝ}` | `source` | Time horizon $T$ and interval endpoints $a, b$. |
| `(ha : a ∈ Set.Icc 0 T)` | `source` | Endpoint $a \in [0, T]$. |
| `(hb : b ∈ Set.Icc 0 T)` | `source` | Endpoint $b \in [0, T]$. |
| `{g : ℝ × UnitAddTorus (Fin d) → ℝ}` | `source` | Function on the cylinder $\mathbb{R} \times \mathbb{T}^d$. |
| `(hg : Integrable g (cylinderMeasure d T))` | `source` | Integrability of $g$ on $Q_T$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal inequality (`≤`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: product measure `(volume.restrict (Set.Ioo 0 T)).prod (torusMeasure d)`, previously audited and verified (`Cylinder-Measure`).
  - `AnalysisBase.Domains.torusMeasure`: Haar/Lebesgue probability measure on `UnitAddTorus (Fin d)`.
  - `MeasureTheory.eLpNorm`, `MeasureTheory.Integrable`, `intervalIntegral`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Since `hg : Integrable g (cylinderMeasure d T)` and `a, b ∈ Icc 0 T`, Fubini's theorem guarantees that $s \mapsto g(s, x)$ is interval integrable on $[a, b]$ for $\mu_{\mathbb{T}^d}$-a.e. $x \in \mathbb{T}^d$, and $s \mapsto \int_{\mathbb{T}^d} \|g(s, x)\| \, d\mu_{\mathbb{T}^d}(x)$ is interval integrable on $[a, b]$. Thus neither the left-hand interval integral nor the right-hand iterated integral defaults to `0` by non-integrability.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderRepresentative.lean` has the identical signature for `eLpNorm_one_intervalSlice_le`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-L1-Time-Integral-Slice-Bound`.
