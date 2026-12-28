# Fidelity Comparison: `Torus-Weak-Gradient-Zero-Mean`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Evans2010` (§5.2.1, Definition, p. 256), specialized to the periodic torus $\mathbb{T}^d$ where the constant function $\varphi \equiv 1$ is a valid smooth periodic test function:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$ and exponent $p \in [1, \infty]$ (`p : ℝ≥0∞` with $1 \le p$).
  - Sobolev element $u \in W^{1,p}(\mathbb{T}^d)$ (`u : W1p d p`) and coordinate $i \in \mathrm{Fin}\,d$.
- **Conclusion:**
  Every coordinate weak partial derivative $\partial_i u$ of $u \in W^{1,p}(\mathbb{T}^d)$ has zero mean over $\mathbb{T}^d$:
  $$\int_{\mathbb{T}^d} \partial_i u(x) \, d\mu_d(x) = 0.$$

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Standard Sobolev exponent condition $1 \le p \le \infty$ ensuring $\partial_i u \in L^p(\mathbb{T}^d) \subseteq L^1(\mathbb{T}^d)$. |
| `(u : W1p d p)` | `ruled` | Element of the torus Sobolev space $W^{1,p}(\mathbb{T}^d)$, per owner decision D3 in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`. |
| `(i : Fin d)` | `source` | Spatial coordinate index. |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states that for every $d \ge 0$, $1 \le p \le \infty$, $u \in W^{1,p}(\mathbb{T}^d)$, and coordinate $i$, $\int_{\mathbb{T}^d} D_i u \, d\mu_d = 0$, obtained by testing the weak derivative equation with the constant periodic function $\varphi \equiv 1$.
- **Note vs. Lean / Challenge:** The theorem `AnalysisBase.Sobolev.Torus.integral_gradient_eq_zero` in `lean/AnalysisBase/Sobolev/Torus.lean` matches the challenge declaration in `Challenges/AnalysisBase/Sobolev/Torus.lean` token-for-token and matches the mathematical statement in the note.
- **Constants and Witnesses:** There are no existential constants or witnesses.
- **Vacuity, Junk Values, and Definitions:**
  - Because `1 ≤ p` holds (`[Fact (1 ≤ p)]`) and `torusMeasure d` is a probability measure (`IsProbabilityMeasure (torusMeasure d)`), `gradient i u ∈ Lp ℝ p (torusMeasure d)` is Bochner integrable (`(Lp.memLp (gradient i u)).integrable (Fact.out : 1 ≤ p)`), so the integral `∫ x, gradient i u x ∂torusMeasure d` never hits Bochner-integral junk (`0` by non-integrability).

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `integral_gradient_eq_zero`.
