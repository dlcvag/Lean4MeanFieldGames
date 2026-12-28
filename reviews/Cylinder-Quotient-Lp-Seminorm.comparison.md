# Fidelity Comparison: `Cylinder-Quotient-Lp-Seminorm`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@GomesUcer2026` (`gomesExistenceStructureFirstOrder2026`), Problem `prob.mfg` (`main.tex` lines 204–205) and lines 1452–1479 (identification of $L^p$ norms on $(0, T) \times \mathbb{T}^d$ with $L^p$ norms on the fundamental cylinder $(0, T) \times (0, 1]^d$).
- **Premises and quantifiers**:
  - For spatial torus dimension $d \ge 0$, time horizon $T \in \mathbb{R}$, exponent $p \in [0, \infty]$, normed additive commutative group $E$, and an $\mu_{Q_T}$-almost everywhere strongly measurable function $f : \mathbb{R} \times \mathbb{T}^d \to E$:
  - **Conclusion**: Lifting $f$ through the spatial quotient $q : \mathbb{R}^d \to \mathbb{T}^d$ preserves the $L^p$ seminorm:
    $$\left\|(t, x) \mapsto f(t, q(x))\right\|_{L^p((0, T) \times (0, 1]^d)} = \|f\|_{L^p(Q_T, \mu_{Q_T})}.$$

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial torus dimension $d$. |
| `{T : ℝ}` | `source` | Time horizon $T$. |
| `{E : Type u_1}` | `ruled` | General normed target space $E$ (`plan.md` section 14; proof sketch below). |
| `[NormedAddCommGroup E]` | `ruled` | Normed additive group structure on $E$ (`plan.md` section 14). |
| `(p : ENNReal)` | `source` | Extended Lebesgue exponent $p \in [0, \infty]$. |
| `(f : ℝ × UnitAddTorus (Fin d) → E)` | `source` | Function on the cylinder $\mathbb{R} \times \mathbb{T}^d$. |
| `(hf : AEStronglyMeasurable f (cylinderMeasure d T))` | `standing` | Measurability of $f$ required for `MeasurePreserving.eLpNorm_comp`. |

## 3. Theorem Dependency & Closure Checks

- **Proof sketch for `plan.md` section 14 generalization (`NormedAddCommGroup E`)**:
  By `MeasurePreserving.id.prod (measurePreserving_torusQuotient d)`, the map $z \mapsto (z.1, \text{torusQuotient } d \, z.2)$ is measure-preserving from `(volume.restrict (Ioo 0 T)).prod (volume.restrict (euclideanCell d))` to `cylinderMeasure d T = (volume.restrict (Ioo 0 T)).prod (torusMeasure d)`. Applying `MeasurePreserving.eLpNorm_comp` with `hf : AEStronglyMeasurable f (cylinderMeasure d T)` yields the equality for any `NormedAddCommGroup E` and `p : ℝ≥0∞`.
- **Quantifier order and dependencies**: Universal equality (`=...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: previously audited and verified (`Cylinder-Measure`).
  - `AnalysisBase.Domains.torusQuotient`, `AnalysisBase.Domains.euclideanCell`: previously audited and verified (`Torus-Measure`).
  - `MeasureTheory.eLpNorm`, `MeasureTheory.AEStronglyMeasurable`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Non-vacuous for all $d, T, E, p, f$. Both sides take values in `ℝ≥0∞` without truncation.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderTransport.lean` is the declaration file itself (status `Queued`).

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Quotient-Lp-Seminorm`.
