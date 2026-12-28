# Fidelity Audit Comparison: `Norm-Norm-Rpow-Smul`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@gomesExistenceStructureFirstOrder2026` (`literature/papers/GomesUcer2026/main.tex`, proof of Proposition `prop:regularized-solutions`, lines 1516–1517):
- Let $E$ be a real inner product space (unifying $\mathbb{R}^d$ for $D\upsilon$ and $\mathbb{R}$ for $\upsilon_t$), let $\gamma > 1$, and let $x \in E$.
- Then the norm of the $\gamma$-power map $\|x\|^{\gamma - 2} x$ (interpreted as $0$ at $x = 0$) satisfies
  $$\bigl\| \|x\|^{\gamma - 2} x \bigr\| = \|x\|^{\gamma - 1}.$$

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Norm-Norm-Rpow-Smul.md`) states that for a real inner product space $E$, $\gamma > 1$, and $x \in E$, $\bigl\| \|x\|^{\gamma - 2} x \bigr\| = \|x\|^{\gamma - 1}$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/GammaPower.lean` and `lean/AnalysisBase/Convex/GammaPower.lean` declare `AnalysisBase.Convex.norm_norm_rpow_smul`:
  ```lean
  theorem norm_norm_rpow_smul
      {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {γ : ℝ} (hγ : 1 < γ) (x : E) :
      ‖‖x‖ ^ (γ - 2) • x‖ = ‖x‖ ^ (γ - 1)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - At $x = 0$, `‖x‖ ^ (γ - 2) • x = 0` so the left-hand side is $0$, and since $\gamma - 1 > 0$, `‖x‖ ^ (γ - 1) = 0 ^ (γ - 1) = 0`.
  - For $x \ne 0$, $\| \|x\|^{\gamma - 2} x \| = \|x\|^{\gamma - 2} \|x\| = \|x\|^{\gamma - 1}$.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `ruled` | General real inner product space $E$ unifying $\mathbb{R}^d$ and $\mathbb{R}$, permitted by `plan.md` section 14. Proof sketch: in any normed space over $\mathbb{R}$, $\| \|x\|^{\gamma - 2} \cdot x \| = |\|x\|^{\gamma - 2}| \|x\| = \|x\|^{\gamma - 2} \|x\| = \|x\|^{\gamma - 1}$ for $\gamma - 1 \ne 0$. |
| `[NormedAddCommGroup E]` | `ruled` | Normed additive group structure on $E$ (`plan.md` section 14) |
| `[InnerProductSpace ℝ E]` | `ruled` | Real inner product space structure on $E$ (`plan.md` section 14) |
| `{γ : ℝ}` | `source` | Regularization exponent $\gamma$ |
| `(hγ : 1 < γ)` | `source` | Hypothesis $\gamma > 1$ |
| `(x : E)` | `source` | Vector $x \in E$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: None (universal identity).
- **Definitions in closure**: Uses Mathlib's `InnerProductSpace`, `Norm.norm`, `Real.rpow`, and `HSMul.hSMul`. No project-defined bundles are used.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
