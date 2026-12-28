# Fidelity Audit Comparison: `Inner-Norm-Rpow-Smul-Sub-Lower-Bound`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@gomesExistenceStructureFirstOrder2026` (`literature/papers/GomesUcer2026/main.tex`, proof of Proposition `prop:regularized-solutions`, lines 1542–1544):
- Let $\gamma > 1$, and consider vectors $x, y$ in a Euclidean / real inner product space $E$ (in the paper, $x = D\upsilon$ and $y = Du_T$).
- Expanding the pairing $\langle \|x\|^{\gamma - 2} x - \|y\|^{\gamma - 2} y, x - y \rangle = \|x\|^\gamma - \langle \|x\|^{\gamma - 2} x, y \rangle - \langle \|y\|^{\gamma - 2} y, x \rangle + \|y\|^\gamma$ and applying Cauchy–Schwarz and Young's inequality with conjugate exponents $\gamma$ and $\gamma / (\gamma - 1)$ yields a constant $C \ge 0$ depending only on $\gamma$ such that for all $x, y \in E$,
  $$\frac{1}{2} \|x\|^\gamma - C \|y\|^\gamma \le \langle \|x\|^{\gamma - 2} x - \|y\|^{\gamma - 2} y, x - y \rangle.$$

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Inner-Norm-Rpow-Smul-Sub-Lower-Bound.md`) states the homogeneous lower bound on any real inner product space $E$ for $\gamma > 1$, with $C \ge 0$ quantified before $x, y \in E$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/GammaPower.lean` and `lean/AnalysisBase/Convex/GammaPower.lean` declare `AnalysisBase.Convex.inner_norm_rpow_smul_sub_lower_bound`:
  ```lean
  theorem inner_norm_rpow_smul_sub_lower_bound
      {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {γ : ℝ} (hγ : 1 < γ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E,
        (1 / 2 : ℝ) * ‖x‖ ^ γ - C * ‖y‖ ^ γ ≤
          inner ℝ (‖x‖ ^ (γ - 2) • x - ‖y‖ ^ (γ - 2) • y) (x - y)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - At $x = 0$ (or $y = 0$), `‖x‖ ^ (γ - 2) • x = 0` because scalar multiplication by $0 \in E$ gives $0$, matching the source convention $0^{\gamma - 2} \cdot 0 = 0$.
  - $C \ge 0$ is quantified outside $\forall x, y \in E$, so $C$ depends only on $\gamma$.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `ruled` | General real inner product space $E$ in place of $\mathbb{R}^d$, permitted by `plan.md` section 14. Proof sketch: expanding the inner product and applying Cauchy–Schwarz gives $\langle \|x\|^{\gamma - 2} x - \|y\|^{\gamma - 2} y, x - y \rangle \ge \|x\|^\gamma + \|y\|^\gamma - \|x\|^{\gamma - 1} \|y\| - \|y\|^{\gamma - 1} \|x\|$; applying scaled Young's inequality to each cross term with $\varepsilon = 1/4$ bounds $\|x\|^{\gamma - 1} \|y\| \le \frac{1}{4} \|x\|^\gamma + K_1 \|y\|^\gamma$ and $\|y\|^{\gamma - 1} \|x\| \le \frac{1}{4} \|x\|^\gamma + K_2 \|y\|^\gamma$, which uses only the real inner product space axioms. |
| `[NormedAddCommGroup E]` | `ruled` | Normed additive group structure on $E$ (`plan.md` section 14) |
| `[InnerProductSpace ℝ E]` | `ruled` | Real inner product space structure on $E$ (`plan.md` section 14) |
| `{γ : ℝ}` | `source` | Regularization exponent $\gamma$ |
| `(hγ : 1 < γ)` | `source` | Hypothesis $\gamma > 1$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: The constant $C \ge 0$ depends only on $\gamma$ and is quantified before $\forall x, y \in E$, matching the source.
- **Definitions in closure**: Uses Mathlib's `InnerProductSpace`, `inner`, `Norm.norm`, `Real.rpow`, and `HSMul.hSMul`. No project-defined bundles are used.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
