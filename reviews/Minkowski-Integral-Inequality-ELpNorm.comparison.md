# Audit comparison: `Minkowski-Integral-Inequality-ELpNorm`

Verdict: PASS

## Source reconstruction

- **Source:** G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed. (1999), Theorem 6.19(a)–(b) (printed p. 194).
- **Premises in source:**
  - Two $\sigma$-finite measure spaces $(X, \mathcal{M}, \mu)$ and $(Y, \mathcal{N}, \nu)$.
  - An exponent $p \in [1, \infty]$ (part (a) gives $1 \le p < \infty$ for nonnegative measurable functions; part (b) includes $p = \infty$).
  - A jointly measurable function $F : X \times Y \to [0, \infty]$.
- **Conclusion in source:**
  $$\left\| x \mapsto \int_Y F(x, y)\,d\nu(y) \right\|_{L^p(\mu)} \le \int_Y \|F(\cdot, y)\|_{L^p(\mu)}\,d\nu(y)$$
  in $[0, \infty]$.

## Binder table

Target declaration: `AnalysisBase.Lp.eLpNorm_lintegral_le` in `Challenges.AnalysisBase.Lp.MinkowskiIntegralTop`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{α : Type u_1}`, `{β : Type u_2}`, `[MeasurableSpace α]`, `[MeasurableSpace β]` | source | Measurable spaces $(X, \mathcal{M})$ and $(Y, \mathcal{N})$ in Folland Theorem 6.19. |
| `{μ : Measure α}`, `{ν : Measure β}`, `[SigmaFinite μ]`, `[SigmaFinite ν]` | source | $\sigma$-finite measures $\mu$ and $\nu$ in Folland Theorem 6.19. |
| `{p : ℝ≥0∞}`, `(hp : 1 ≤ p)` | source | Exponent $1 \le p \le \infty$ covering Folland Theorem 6.19(a) and the $p = \infty$ endpoint (matching plan.md section 14 on endpoints). |
| `{F : α → β → ℝ≥0∞}`, `(hF : Measurable (Function.uncurry F))` | source | Jointly measurable function $F : X \times Y \to [0, \infty]$ in Folland Theorem 6.19(a). |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** Both sides live in `ℝ≥0∞` using `eLpNorm` and `∫⁻`, so infinite values are handled natively without any Bochner-integral default `0` or hidden integrability assumptions.
- **Note vs. Lean:** The note's Statement and Fidelity section match `eLpNorm_lintegral_le` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Minkowski-Integral-Inequality-ELpNorm`.
