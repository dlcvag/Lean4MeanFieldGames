# Fidelity Comparison: `Cylinder-Quotient-Measure-Preserving`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@GomesUcer2026` (`gomesExistenceStructureFirstOrder2026`), Problem `prob.mfg` (`main.tex` lines 204–205) and lines 1452–1479 (identification of the cylinder measure on $Q_T = (0, T) \times \mathbb{T}^d$ with the product Lebesgue measure on $(0, T) \times (0, 1]^d$ under the spatial quotient $q : \mathbb{R}^d \to \mathbb{T}^d$).
- **Premises and quantifiers**:
  - For spatial torus dimension $d \ge 0$ and time horizon $T \in \mathbb{R}$:
  - **Conclusion**: The map $(t, x) \mapsto (t, q(x))$ from $\mathbb{R} \times \mathbb{R}^d$ to $\mathbb{R} \times \mathbb{T}^d$ is measure-preserving from $(\lambda|_{(0, T)}) \otimes (\lambda|_{(0, 1]^d})$ to the cylinder measure $\mu_{d, T}$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(d : ℕ)` | `source` | Spatial torus dimension $d$. |
| `(T : ℝ)` | `source` | Time horizon $T$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal statement (`MeasurePreserving ...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: product measure `(volume.restrict (Set.Ioo 0 T)).prod (torusMeasure d)`, previously audited and verified (`Cylinder-Measure`).
  - `AnalysisBase.Domains.torusQuotient`, `AnalysisBase.Domains.euclideanCell`: previously audited and verified (`Torus-Measure`).
  - `MeasureTheory.MeasurePreserving`: standard Mathlib definition.
- **Vacuity & junk-value check**: Non-vacuous for all $d, T$.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderTransport.lean` is the declaration file itself (status `Queued`).

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Quotient-Measure-Preserving`.
