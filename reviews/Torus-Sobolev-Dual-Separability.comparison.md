# Fidelity Comparison: `Torus-Sobolev-Dual-Separability`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Brezis2011` (Proposition 9.1, p. 264, combined with Corollary 3.27, pp. 73–74), adapted to the periodic torus $\mathbb{T}^d$:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$.
  - Exponent $p \in (1, \infty)$ (`p : ℝ≥0∞` with $1 < p$ and $p \neq \infty$).
- **Conclusion:**
  Since $W^{1,p}(\mathbb{T}^d)$ is both reflexive and separable for $1 < p < \infty$, its strong continuous dual space $(W^{1,p}(\mathbb{T}^d))^*$ equipped with the operator-norm topology is separable (`TopologicalSpace.SeparableSpace (StrongDual ℝ (W1p d p))`).

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p \in (1, \infty)$. |
| `[Fact (1 ≤ p)]` | `typing` | Typeclass instance needed for `W1p d p` and `Lp ℝ p (torusMeasure d)` to carry their normed space structure; redundant with `hp : 1 < p`. |
| `(hp : 1 < p)` | `source` | Strict lower bound $p > 1$ required for dual separability. |
| `(hp_top : p ≠ ⊤)` | `source` | Finiteness condition $p < \infty$ required for dual separability. |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states that for every $d \ge 0$ and $1 < p < \infty$, the continuous dual of $W^{1,p}(\mathbb{T}^d)$ over normalized Haar measure with its operator-norm topology is separable. The note accurately cites `@Brezis2011`, Proposition 9.1 and Corollary 3.27, and notes why $p = \infty$ (and $p = 1$) are excluded.
- **Note vs. Lean / Challenge:** The theorem `AnalysisBase.Sobolev.Torus.separableSpace_dual` in `lean/AnalysisBase/Sobolev/Torus.lean` matches the challenge declaration in `Challenges/AnalysisBase/Sobolev/Torus.lean` token-for-token and matches the mathematical statement in the note.
- **Constants and Witnesses:** There are no explicit constants; `TopologicalSpace.SeparableSpace (StrongDual ℝ (W1p d p))` asserts the existence of a countable dense subset of the strong dual space, matching the source.
- **Vacuity, Junk Values, and Definitions:**
  - `StrongDual ℝ (W1p d p)` is the space of continuous linear functionals `W1p d p →L[ℝ] ℝ` with the operator norm topology.
  - Because `1 ≤ p` holds (`[Fact (1 ≤ p)]`), `W1p d p` is a genuine normed space over `ℝ`, so `StrongDual ℝ (W1p d p)` and `TopologicalSpace.SeparableSpace` are non-vacuous and involve no junk values.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `separableSpace_dual`.
