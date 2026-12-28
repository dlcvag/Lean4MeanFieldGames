# Fidelity Comparison: `Cylinder-Weak-Graph-Closed`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Proposition 9.1, p. 264 (the weak-derivative graph in $L^p \times (L^p)^N$ is closed for $1 \le p \le \infty$), adapted to the periodic cylinder $Q_T = (0, T) \times \mathbb{T}^d$ per Decision D2 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For spatial torus dimension $d \ge 0$, time horizon $T \in \mathbb{R}$, and exponent $1 \le p \le \infty$:
  - **Conclusion**: The cylinder weak-derivative graph `weakGraph d T p` is a closed subset of the product space `Jet d T p = Option (Option (Fin d)) → CylinderLp d T p`.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(d : ℕ)` | `source` | Spatial torus dimension $d$. |
| `(T : ℝ)` | `source` | Time horizon $T$. |
| `(p : ENNReal)` | `source` | Lebesgue exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Hypothesis $1 \le p \le \infty$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal statement (`IsClosed ↑(weakGraph d T p)`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.weakGraph`, `AnalysisBase.Sobolev.Cylinder.Jet`: previously audited and verified (`Cylinder-Sobolev-Space`).
  - `IsClosed`: standard Mathlib definition.
- **Vacuity & junk-value check**: Non-vacuous for all $d, T$ and $1 \le p \le \infty$.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/Cylinder.lean` has the identical signature for `weakGraph_isClosed`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Weak-Graph-Closed`.
