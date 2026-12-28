# Fidelity Comparison: `Cylinder-Sobolev-Value-Injective`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Section 9.1, p. 263, footnote 2 (uniqueness of weak derivatives implies that a Sobolev element in the weak-derivative graph is uniquely determined by its function value class), adapted to the periodic cylinder $Q_T = (0, T) \times \mathbb{T}^d$ per Decision D2 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For spatial torus dimension $d \ge 0$, time horizon $T \in \mathbb{R}$, and exponent $1 \le p \le \infty$:
  - **Conclusion**: The value projection $\text{valueMap} : W^{1,p}(Q_T) \to L^p(Q_T)$ from the cylinder Sobolev graph (`SobolevGraph d T p`) to $L^p(Q_T)$ is injective.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(d : ℕ)` | `source` | Spatial torus dimension $d$. |
| `(T : ℝ)` | `source` | Time horizon $T$. |
| `(p : ENNReal)` | `source` | Lebesgue exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Hypothesis $1 \le p \le \infty$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal injectivity (`Function.Injective ⇑(valueMap d T p)`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.SobolevGraph`, `AnalysisBase.Sobolev.Cylinder.valueMap`: previously audited and verified (`Cylinder-Sobolev-Space`).
  - `Function.Injective`: standard Mathlib definition.
- **Vacuity & junk-value check**: Non-vacuous for all $d, T$ and $1 \le p \le \infty$.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/Cylinder.lean` has the identical signature for `valueMap_injective`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Sobolev-Value-Injective`.
