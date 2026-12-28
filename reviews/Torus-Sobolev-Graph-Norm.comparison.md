# Fidelity Comparison: `Torus-Sobolev-Graph-Norm`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Brezis2011` (§9.1, pp. 263–264) and `@Evans2010` (§5.2.2, p. 258), adapted to the periodic torus $\mathbb{T}^d$ with the inherited product maximum norm:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$.
  - Exponent $p \in [1, \infty]$ (`p : ℝ≥0∞` with $1 \le p$).
  - Sobolev element $u \in W^{1,p}(\mathbb{T}^d)$ (`u : W1p d p`) and coordinate $i \in \mathrm{Fin}\,d$.
- **Conclusions:**
  1. `norm_value_le`: $\|\mathrm{value}(u)\|_{L^p(\mathbb{T}^d)} \le \|u\|_{W^{1,p}(\mathbb{T}^d)}$.
  2. `norm_gradient_le`: $\|\mathrm{gradient}_i(u)\|_{L^p(\mathbb{T}^d)} \le \|u\|_{W^{1,p}(\mathbb{T}^d)}$ for every coordinate $i \in \mathrm{Fin}\,d$.
  3. `norm_eq`: Under the inherited product maximum norm on $L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$, $\|u\|_{W^{1,p}(\mathbb{T}^d)} = \max\bigl(\|\mathrm{value}(u)\|_{L^p(\mathbb{T}^d)}, \|i \mapsto \mathrm{gradient}_i(u)\|_{\infty}\bigr)$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Standard Sobolev exponent condition $1 \le p \le \infty$ required for $L^p(\mathbb{T}^d)$ and $W^{1,p}(\mathbb{T}^d)$ to be normed spaces. |
| `(u : W1p d p)` | `ruled` | Element of the torus Sobolev space $W^{1,p}(\mathbb{T}^d)$ realized as a submodule of $L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$ with the inherited product maximum norm, per owner decision D3 in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`. |
| `(i : Fin d)` | `source` | Spatial coordinate index (`norm_gradient_le`). |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states both the exact formula $\|u\| = \max(\|u\|_{L^p}, \max_i \|D_i u\|_{L^p})$ and the two component bounds $\|u\|_{L^p} \le \|u\|$ and $\|D_i u\|_{L^p} \le \|u\|$, and explicitly notes that this is the inherited product maximum norm (which is equivalent to the textbook sum or power-sum norm in `@Brezis2011`, §9.1, pp. 263–264, and ruled in owner decision D3 of `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Note vs. Lean / Challenge:** All three theorems (`norm_value_le`, `norm_gradient_le`, `norm_eq`) in `lean/AnalysisBase/Sobolev/Torus.lean` match their challenge declarations in `Challenges/AnalysisBase/Sobolev/Torus.lean` token-for-token and match the mathematical statements in the note.
- **Constants and Witnesses:** None of the three statements involve existential witnesses; the constant $1$ in the projection bounds is exact.
- **Vacuity, Junk Values, and Definitions:**
  - Because `1 ≤ p` holds (`[Fact (1 ≤ p)]`), `Lp ℝ p (torusMeasure d)` and `W1p d p` carry genuine `NormedAddCommGroup` instances, and `norm_const` proves `‖const d p c‖ = ‖c‖`, so the norm is non-trivial and involves no junk values.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
