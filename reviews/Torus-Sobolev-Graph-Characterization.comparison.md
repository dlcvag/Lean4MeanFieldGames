# Fidelity Comparison: `Torus-Sobolev-Graph-Characterization`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Brezis2011` (§9.1, definition p. 263 and Proposition 9.1, p. 264) and `@Evans2010` (§5.2.1, pp. 256–257), adapted to the periodic torus $\mathbb{T}^d$:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$.
  - Exponent $p \in [1, \infty]$ (`p : ℝ≥0∞` with $1 \le p$).
  - Candidate pair $u = (f, g) \in L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$ (`u : Ambient d p`), or Sobolev element $u \in W^{1,p}(\mathbb{T}^d)$ (`u : W1p d p`) and coordinate $i \in \mathrm{Fin}\,d$.
- **Conclusions:**
  1. `mem_weakGradientGraph_iff`: A pair $u = (u_1, u_2) \in L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$ belongs to `weakGradientGraph d p` if and only if for every coordinate $i \in \mathrm{Fin}\,d$, $u_{2,i}$ is the $i$-th weak partial derivative of $u_1$ (`∀ i, HasWeakDeriv i u.1 (u.2 i)`).
  2. `hasWeakDeriv`: Every $u \in W^{1,p}(\mathbb{T}^d)$ satisfies `HasWeakDeriv i (value u) (gradient i u)` for each $i \in \mathrm{Fin}\,d$.
  3. `value_injective`: The function-extraction map $\mathrm{value} : W^{1,p}(\mathbb{T}^d) \to L^p(\mathbb{T}^d)$ is injective (`Function.Injective (value : W1p d p → Lp ℝ p (torusMeasure d))`), because weak partial derivatives in $L^p(\mathbb{T}^d)$ are unique.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Standard Sobolev exponent condition $1 \le p \le \infty$ ensuring $L^p(\mathbb{T}^d) \subseteq L^1(\mathbb{T}^d)$ on the probability space $\mathbb{T}^d$. |
| `(u : Ambient d p)` | `ruled` | Candidate pair in $L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$ (`mem_weakGradientGraph_iff`), per the graph formulation of $W^{1,p}(\mathbb{T}^d)$ in owner decision D3 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`). |
| `(u : W1p d p)` | `ruled` | Element of the torus Sobolev space $W^{1,p}(\mathbb{T}^d)$ (`hasWeakDeriv`), per owner decision D3 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`). |
| `(i : Fin d)` | `source` | Spatial coordinate index (`hasWeakDeriv`). |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states all three characterization properties: equivalence of membership in `weakGradientGraph d p` with coordinatewise `HasWeakDeriv`, the projection identity `HasWeakDeriv i (value u) (gradient i u)` for $u \in W^{1,p}(\mathbb{T}^d)$, and injectivity of `value : W1p d p → Lp ℝ p (torusMeasure d)`. The note accurately cites `@Brezis2011`, §9.1 and Proposition 9.1, and explains how the graph representation bridges the continuous-functional kernel definition and the textbook subspace of $L^p(\mathbb{T}^d)$.
- **Note vs. Lean / Challenge:** All three theorems (`mem_weakGradientGraph_iff`, `hasWeakDeriv`, `value_injective`) in `lean/AnalysisBase/Sobolev/Torus.lean` match their challenge declarations in `Challenges/AnalysisBase/Sobolev/Torus.lean` token-for-token and match the mathematical statements in the note.
- **Constants and Witnesses:** None of the three statements involve existential constants; they are exact equivalences, universal properties, and injectivity assertions matching the source.
- **Vacuity, Junk Values, and Definitions:**
  - `HasWeakDeriv i f g` bundles `Integrable f (torusMeasure d)` and `Integrable g (torusMeasure d)` alongside the integration-by-parts identity against all `φ : SmoothPeriodic d`, so no Bochner-integral junk occurs.
  - Because `HasWeakDeriv` is invariant under a.e. equality (`hasWeakDeriv_congr`), evaluating `HasWeakDeriv i u.1 (u.2 i)` on the `Lp` coercion representatives is independent of the choice of representative.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
