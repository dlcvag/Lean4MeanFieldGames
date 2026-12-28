# Audit comparison: `Lipschitz-Derivative-Zero-Set-Unrestricted`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §3.1.2, Theorem 3.3(i) (printed p. 107).
- **Premises in source:**
  - Dimensions $n, m \in \mathbb{N}$ and a locally Lipschitz map $f : \mathbb{R}^n \to \mathbb{R}^m$.
- **Conclusion in source:** $Df(x) = 0$ for $\mathcal{L}^n$-almost every $x \in \{f = 0\}$ (equivalently, for $\mathcal{L}^n$-almost every $x \in \mathbb{R}^n$, $f(x) = 0$ implies $f$ is differentiable at $x$ with $Df(x) = 0$).

## Binder table

Target declaration: `AnalysisBase.Lp.ae_hasFDerivAt_zero_of_eq_zero` in `Challenges.AnalysisBase.Lp.LipschitzLevelSets`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n m : ℕ}` | source | Domain and codomain Euclidean dimensions $n, m$ in Evans–Gariepy Theorem 3.3(i) (includes $n = 0$ and $m = 0$). |
| `{f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}` | source | Map $f : \mathbb{R}^n \to \mathbb{R}^m$. |
| `(hf : LocallyLipschitz f)` | source | Local Lipschitz continuity of $f$ in Theorem 3.3(i). |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** The conclusion uses `HasFDerivAt f 0 x`, asserting genuine Fréchet differentiability at `x` with zero derivative rather than relying on `fderiv`'s default `0` at non-differentiable points. Because `f` is continuous, `{x | f x = 0}` is closed and measurable, so the unrestricted a.e. implication is equivalent to the restricted-measure form.
- **Note vs. Lean:** The note's Statement and Fidelity section match `ae_hasFDerivAt_zero_of_eq_zero` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Lipschitz-Derivative-Zero-Set-Unrestricted`.
