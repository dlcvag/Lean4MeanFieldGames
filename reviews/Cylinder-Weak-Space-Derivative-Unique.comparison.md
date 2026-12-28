# Fidelity Comparison: `Cylinder-Weak-Space-Derivative-Unique`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Section 9.1, p. 263, footnote 2 (uniqueness of weak partial derivatives up to sets of measure zero), adapted to the periodic cylinder $Q_T = (0, T) \times \mathbb{T}^d$ per Decision D2 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For spatial torus dimension $d \ge 0$, time horizon $T \in \mathbb{R}$, spatial coordinate index $i \in \{1, \dots, d\}$, and functions $f, g_1, g_2 : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$:
  - Suppose $g_1$ and $g_2$ are both weak spatial derivatives of $f$ in coordinate $i$ on $Q_T$ (`HasWeakSpaceDeriv i f g₁` and `HasWeakSpaceDeriv i f g₂`).
  - **Conclusion**: $g_1 = g_2$ $\mu_{Q_T}$-almost everywhere.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial torus dimension $d$. |
| `{T : ℝ}` | `source` | Time horizon $T$. |
| `{i : Fin d}` | `source` | Spatial coordinate index $i \in \{1, \dots, d\}$. |
| `{f g₁ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}` | `source` | Function $f$ and candidate weak spatial derivatives $g_1, g_2$. |
| `(h₁ : HasWeakSpaceDeriv i f g₁)` | `source` | Hypothesis that $g_1$ is a weak $i$-th spatial derivative of $f$ on $Q_T$. |
| `(h₂ : HasWeakSpaceDeriv i f g₂)` | `source` | Hypothesis that $g_2$ is a weak $i$-th spatial derivative of $f$ on $Q_T$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal implication (`g₁ =ᵐ[cylinderMeasure d T] g₂`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv`: previously audited and verified (`Cylinder-Weak-Derivatives`).
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: previously audited and verified (`Cylinder-Measure`).
- **Vacuity & junk-value check**: `HasWeakSpaceDeriv` includes explicit `Integrable` clauses for $f$ and $g_k$, ensuring all Bochner integrals in its definition are well-defined.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/Cylinder.lean` has the identical signature for `HasWeakSpaceDeriv.unique`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Weak-Space-Derivative-Unique`.
