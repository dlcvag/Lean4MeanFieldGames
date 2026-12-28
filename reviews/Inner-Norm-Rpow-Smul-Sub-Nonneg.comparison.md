# Fidelity Audit Comparison: `Inner-Norm-Rpow-Smul-Sub-Nonneg`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@gomesExistenceStructureFirstOrder2026` (`literature/papers/GomesUcer2026/main.tex`, proof of Proposition `prop:regularized-solutions`, lines 1516–1519):
- Let $E$ be a real inner product space (covering both $\mathbb{R}^d$ for $D\upsilon$ and $\mathbb{R}$ for $\upsilon_t$), let $\gamma > 1$, and let $x, y \in E$.
- Then the $\gamma$-power map $v \mapsto \|v\|^{\gamma - 2} v$ (interpreted as $0$ at $v = 0$) is monotone:
  $$0 \le \langle \|x\|^{\gamma - 2} x - \|y\|^{\gamma - 2} y, x - y \rangle.$$

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Inner-Norm-Rpow-Smul-Sub-Nonneg.md`) states that for a real inner product space $E$, $\gamma > 1$, and $x, y \in E$, $0 \le \langle \|x\|^{\gamma - 2} x - \|y\|^{\gamma - 2} y, x - y \rangle$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/GammaPower.lean` and `lean/AnalysisBase/Convex/GammaPower.lean` declare `AnalysisBase.Convex.inner_norm_rpow_smul_sub_nonneg`:
  ```lean
  theorem inner_norm_rpow_smul_sub_nonneg
      {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {γ : ℝ} (hγ : 1 < γ) (x y : E) :
      0 ≤ inner ℝ (‖x‖ ^ (γ - 2) • x - ‖y‖ ^ (γ - 2) • y) (x - y)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - At $x = 0$ (or $y = 0$), `‖x‖ ^ (γ - 2) • x = 0` because scalar multiplication by $0 \in E$ is $0$, matching the source convention $0^{\gamma - 2} \cdot 0 = 0$.
  - No completeness or finite-dimensionality is needed.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `ruled` | General real inner product space $E$ unifying $\mathbb{R}^d$ and $\mathbb{R}$, permitted by `plan.md` section 14. Proof sketch: expanding the inner product and applying Cauchy–Schwarz gives $\langle \|x\|^{\gamma - 2} x - \|y\|^{\gamma - 2} y, x - y \rangle \ge \|x\|^\gamma + \|y\|^\gamma - \|x\|^{\gamma - 1} \|y\| - \|y\|^{\gamma - 1} \|x\| = (\|x\|^{\gamma - 1} - \|y\|^{\gamma - 1})(\|x\| - \|y\|) \ge 0$ by monotonicity of $t \mapsto t^{\gamma - 1}$ on $[0, \infty)$ for $\gamma > 1$. |
| `[NormedAddCommGroup E]` | `ruled` | Normed additive group structure on $E$ (`plan.md` section 14) |
| `[InnerProductSpace ℝ E]` | `ruled` | Real inner product space structure on $E$ (`plan.md` section 14) |
| `{γ : ℝ}` | `source` | Regularization exponent $\gamma$ |
| `(hγ : 1 < γ)` | `source` | Hypothesis $\gamma > 1$ |
| `(x : E)` | `source` | First vector $x \in E$ |
| `(y : E)` | `source` | Second vector $y \in E$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: None (universal inequality).
- **Definitions in closure**: Uses Mathlib's `InnerProductSpace`, `inner`, `Norm.norm`, `Real.rpow`, and `HSMul.hSMul`. No project-defined bundles are used.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
