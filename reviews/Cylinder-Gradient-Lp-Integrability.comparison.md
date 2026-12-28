# Fidelity Comparison: `Cylinder-Gradient-Lp-Integrability`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@GomesUcer2026` (`gomesExistenceStructureFirstOrder2026`), equation `defA` (`main.tex` lines 1461–1466) and line 1472 (`Dυ ∈ L^γ(Q)` for a cylinder Sobolev function $\upsilon \in W^{1,\gamma}(Q_T)$).
- **Premises and quantifiers**:
  - For spatial torus dimension $d \ge 0$, time horizon $T \in \mathbb{R}$, exponent $p \in [1, \infty]$, and a cylinder Sobolev function $u \in W^{1,p}(Q_T)$ with weak spatial derivative coordinates $(g_1, \dots, g_d) \in L^p(Q_T)^d$:
  - **Conclusion**: The Euclidean spatial gradient vector field $z \mapsto (g_1(z), \dots, g_d(z)) \in \mathbb{R}^d$ belongs to $L^p(Q_T, \mu_{Q_T}; \mathbb{R}^d)$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial torus dimension $d$. |
| `{T : ℝ}` | `source` | Time horizon $T$. |
| `{p : ℝ≥0∞}` | `ruled` | General exponent $p \in [1, \infty]$ generalizing $p = \gamma$ in the paper (`plan.md` section 14; proof sketch below). |
| `[Fact (1 ≤ p)]` | `standing` | Standing Sobolev space assumption $1 \le p \le \infty$. |
| `(u : SobolevGraph d T p)` | `ruled` | Element of the cylinder Sobolev graph $W^{1,p}(Q_T)$, ruled in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` (Decision D2). |
| `u.val : Jet d T p` | `source` | Tuple of $L^p(Q_T)$ value, time derivative, and $d$ spatial derivative components. |
| `u.property : u.val ∈ weakGraph d T p` | `source` | Membership in the weak-derivative graph. |

## 3. Theorem Dependency & Closure Checks

- **Proof sketch for `plan.md` section 14 generalization (`p : ℝ≥0∞` with `1 ≤ p`)**:
  For each $i \in \text{Fin } d$, the coordinate $g_i = u.1 (\text{some } (\text{some } i))$ is an element of `CylinderLp d T p = Lp ℝ p (cylinderMeasure d T)`, so `Lp.memLp g_i` yields `MemLp g_i p (cylinderMeasure d T)`. By `memLp_pi_iff`, the map $z \mapsto (g_i(z))_{i \in \text{Fin } d}$ belongs to `MemLp · p (cylinderMeasure d T)` with values in `Fin d → ℝ`. Since `WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)` is Lipschitz (bounded linear in finite dimension $d$), composing with `WithLp.toLp 2` preserves `MemLp` for every $p \in [0, \infty]$.
- **Quantifier order and dependencies**: Universal implication (`MemLp ... p (cylinderMeasure d T)`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.SobolevGraph`: previously audited and verified (`Cylinder-Sobolev-Space`).
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: previously audited and verified (`Cylinder-Measure`).
  - `MeasureTheory.MemLp`, `WithLp.toLp`, `EuclideanSpace`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Non-vacuous for all $d, T, p, u$. Representative evaluation `u.1 (some (some i)) z` is standard `Lp` coercion, and `MemLp` is invariant under a.e. equality.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/CylinderTransport.lean` is the declaration file itself (status `Queued`).

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Gradient-Lp-Integrability`.
