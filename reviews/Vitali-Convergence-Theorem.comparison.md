# Audit comparison: `Vitali-Convergence-Theorem`

Verdict: PASS

## Source reconstruction

- **Source:** V. I. Bogachev, *Measure Theory* (Springer, 2007), Vol. I, Theorem 4.5.4 (p. 268, $p = 1$); H. Brezis (2011), Exercise 4.14(4) (p. 122, $1 \le p < \infty$).
- **Premises in source:**
  - A finite measure space $(X, \mathcal{A}, \mu)$ and an exponent $1 \le p < \infty$ ($p = \infty$ fails, e.g., $f_n = g = 1$ on $[0, 1]$ fails small-set control of the $L^\infty$ norm).
  - A sequence $f_n \in L^p(\mu)$ and a limit function $g$ (in Bogachev/Brezis, $g \in L^p$ is part of the conclusion rather than a hypothesis; here $g \in L^p(\mu)$ is assumed).
- **Conclusion in source:** $f_n \to g$ in $L^p(\mu)$ if and only if $f_n \to g$ in measure and $(f_n)$ is $p$-uniformly integrable (`UnifIntegrable f p μ`, i.e., uniform small-set control of restricted $L^p$ norms).

## Binder table

Target declaration: `AnalysisBase.Lp.vitali_convergence_theorem` in `Challenges.AnalysisBase.Lp.Vitali`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{α : Type u_1}`, `[MeasurableSpace α]`, `{μ : Measure α}`, `[IsFiniteMeasure μ]` | source | Finite measure space $(X, \mathcal{A}, \mu)$ in Bogachev Theorem 4.5.4 and Brezis Exercise 4.14. |
| `{p : ℝ≥0∞}`, `(hp : 1 ≤ p)`, `(hp_top : p ≠ ⊤)` | source | Finite exponent $1 \le p < \infty$ (endpoint $p = \infty$ fails with counterexample $f_n = g = 1$ on $[0, 1]$, documented in Fidelity as required by plan.md section 14). |
| `{f : ℕ → α → ℝ}`, `{g : α → ℝ}` | source | Sequence $f_n$ and limit $g$ of real-valued functions. |
| `(hf : ∀ n, MemLp (f n) p μ)` | source | $f_n \in L^p(\mu)$ for every $n \in \mathbb{N}$. |
| `(hg : MemLp g p μ)` | ruled | Restricts Bogachev Theorem 4.5.4 and Brezis Exercise 4.14(4) by assuming $g \in L^p(\mu)$ rather than deducing it; satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (explicitly stated in Statement, true as written, and Fidelity clearly notes that the sources conclude $g \in L^p$ instead of assuming it). |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** `MemLp` guarantees a.e. strong measurability and finite `eLpNorm`, `UnifIntegrable f p μ` matches the measurable-set small-norm condition stated in the Statement (`unifIntegrable_iff'`), and the $p = \infty$ exclusion is justified with an explicit counterexample.
- **Note vs. Lean:** The note's Statement and Fidelity section match `vitali_convergence_theorem` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Vitali-Convergence-Theorem`.
