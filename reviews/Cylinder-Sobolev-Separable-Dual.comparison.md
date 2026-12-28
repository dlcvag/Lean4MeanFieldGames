# Fidelity Comparison: `Cylinder-Sobolev-Separable-Dual`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Proposition 3.25 and Corollary 3.27 (pp. 73–74) combined with Proposition 9.1 (p. 264: $W^{1,p}$ is reflexive and separable for $1 < p < \infty$, hence its strong dual $(W^{1,p})^*$ is separable), adapted to the periodic cylinder $Q_T = (0, T) \times \mathbb{T}^d$ per Decision D2 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For spatial torus dimension $d \ge 0$, time horizon $T \in \mathbb{R}$, and exponent $1 < p < \infty$:
  - **Conclusion**: The strong dual `(StrongDual ℝ (SobolevGraph d T p))` of the cylinder Sobolev space $W^{1,p}(Q_T)$ is separable (`TopologicalSpace.SeparableSpace`).

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(d : ℕ)` | `source` | Spatial torus dimension $d$. |
| `(T : ℝ)` | `source` | Time horizon $T$. |
| `(p : ENNReal)` | `source` | Lebesgue exponent $p$. |
| `[Fact (1 ≤ p)]` | `typing` | Typeclass required for `SobolevGraph d T p` (subsumed by `1 < p`). |
| `(hp : 1 < p)` | `source` | Strict lower bound $1 < p$. |
| `(hp_top : p ≠ ⊤)` | `source` | Finiteness $p < \infty$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal statement (`TopologicalSpace.SeparableSpace (StrongDual ℝ (SobolevGraph d T p))`); there exists a countable dense subset of `(SobolevGraph d T p)*` depending on $d, T, p$.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.SobolevGraph`: previously audited and verified (`Cylinder-Sobolev-Space`).
  - `StrongDual`, `TopologicalSpace.SeparableSpace`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Non-vacuous for all $d, T$ and $1 < p < \infty$.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/Cylinder.lean` has the identical signature for `sobolevGraph_separableDual`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Sobolev-Separable-Dual`.
