# Fidelity Audit Comparison: `Torus-Sobolev-Space`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), §9.1 (printed pp. 263–264, Proposition 9.1) together with project decisions D1–D2 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` and `docs/SPEC_CHANGES.md`).

- **Dimension and exponent:** Let $d \in \mathbb{N}$ be the dimension of the normalized torus $\mathbb{T}^d$ with Haar probability measure $m_{\mathbb{T}^d}$, and let $1 \le p \le \infty$.
- **First-order Sobolev space $W^{1,p}(\mathbb{T}^d)$:** The first-order Sobolev space $W^{1,p}(\mathbb{T}^d)$ consists of functions $u \in L^p(\mathbb{T}^d)$ admitting coordinate weak partial derivatives $g_i \in L^p(\mathbb{T}^d)$ for all $i \in \{1, \dots, d\}$ (tested against smooth $\mathbb{Z}^d$-periodic functions $\varphi \in C^\infty(\mathbb{T}^d)$ via $\int_{\mathbb{T}^d} g_i \varphi \, dm = -\int_{\mathbb{T}^d} u \partial_{x_i} \varphi \, dm$). Under decisions D1–D2, $W^{1,p}(\mathbb{T}^d)$ is defined as the closed weak-gradient graph inside $L^p(\mathbb{T}^d) \times (L^p(\mathbb{T}^d))^d$ equipped with the inherited product maximum norm, together with continuous linear coordinate projections for the value and each spatial partial derivative.

## 2. Binder and Hypothesis Classification (`Ambient`, `weakGradientGraph`, `W1p`, `value`, `gradient`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(d : ℕ)` | `source` | Dimension $d$ of the torus $\mathbb{T}^d$. |
| `(p : ℝ≥0∞)` | `source` | Lebesgue exponent $p \in [0, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Standing Sobolev hypothesis $1 \le p \le \infty$ required for normed $L^p$ space and dual pairing. |
| `(i : Fin d)` | `source` | Coordinate index $i \in \{0, \dots, d-1\}$ in `gradient`. |

## 3. Five Definition Verdicts

1. **Verdict on body — PASS:** `Ambient d p` is `Lp ℝ p (torusMeasure d) × (Fin d → Lp ℝ p (torusMeasure d))`; `weakGradientGraph d p` is the intersection (`⨅ (i : Fin d) (φ : SmoothPeriodic d)`) of the kernels of the continuous linear integration-by-parts functionals $\int g_i \varphi + \int u \partial_{x_i} \varphi = 0$; `W1p d p` is `weakGradientGraph d p`; and `value`, `gradient i` are the continuous linear coordinate projections.
2. **Verdict on carrier or type — PASS:** `weakGradientGraph d p` (and `W1p d p`) is a `Submodule ℝ (Ambient d p)` inheriting the product sup norm on its coercion `↥(W1p d p)`, and `value`, `gradient i` have type `W1p d p →L[ℝ] Lp ℝ p (torusMeasure d)`.
3. **Verdict on representative independence — PASS:** All pairings inside `weakGradientGraph` act on `Lp` classes via Mathlib's `(ContinuousLinearMap.mul ℝ ℝ).lpPairing`, which is independent of representatives.
4. **Verdict on characterization of source meaning — PASS:** By `mem_weakGradientGraph_iff` and `value_injective`, a pair $(u, g)$ lies in `W1p d p` if and only if each $g_i$ is the $i$th weak partial derivative of $u$, and $u$ uniquely determines $g$, matching Brezis §9.1 and decisions D1–D2.
5. **Verdict on arbitrary choice / junk values — PASS:** Because `φ.toTorus` and `φ.derivToTorus i` are proved to belong to $L^\infty(m_{\mathbb{T}^d}) \subseteq L^q(m_{\mathbb{T}^d})$, the `lpPairing` functionals never evaluate Bochner integrals on non-integrable junk cases. No `Classical.choose` is used.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Torus-Sobolev-Space`.
