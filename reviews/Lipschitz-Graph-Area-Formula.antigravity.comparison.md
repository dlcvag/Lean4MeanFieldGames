# Audit comparison: `Lipschitz-Graph-Area-Formula`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (2015), §3.3, Theorem 3.9 (p. 120) and §3.3.4.B (p. 124); L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.1.
- **Premises in source:**
  - Lipschitz function $\gamma : \mathbb{R}^n \to \mathbb{R}$ ($n \ge 0$), rigid motion $e : \mathbb{R}^{n+1} \to \mathbb{R} \times \mathbb{R}^n$, graph parametrization $X(y) = e^{-1}(\gamma(y), y)$.
  - Nonnegative Borel-measurable function $g : \mathbb{R}^{n+1} \to [0, \infty]$.
  - Normalized $n$-dimensional Hausdorff measure $\mathcal{H}^n$ (`surfaceHausdorff n`).
- **Conclusions in source:**
  - $\int_{X(\mathbb{R}^n)} g \, d\mathcal{H}^n = \int_{\mathbb{R}^n} g(X(y)) \sqrt{1 + |\nabla \gamma(y)|^2} \, dy$.
  - On a Lipschitz boundary chart ball $B(x_0, r)$ fitting $\Omega$ at $x_0$, $\int_{B(x_0, r)} g \, d(\mathcal{H}^n \llcorner \partial\Omega) = \int_{\mathbb{R}^n} (\mathbf{1}_{B(x_0, r)} g)(X(y)) \sqrt{1 + |\nabla \gamma(y)|^2} \, dy$.

## Binder table

Target declarations in `Challenges.AnalysisBase.Domains.LipschitzArea`:
1. `AnalysisBase.Domains.lintegral_surfaceHausdorff_range_graph`
2. `AnalysisBase.Domains.lintegral_boundaryMeasure_ball_of_fits`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | `source` | Graph dimension $n \ge 0$ in $\mathbb{R}^{n+1}$. |
| `(e : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n)` (target 1) | `source` | Rigid motion placing the graph in $\mathbb{R}^{n+1}$. |
| `{γ : Ambient n → ℝ}`, `{K : ℝ≥0}`, `(hγ : LipschitzWith K γ)` (target 1) | `source` | Lipschitz graph function $\gamma : \mathbb{R}^n \to \mathbb{R}$. |
| `{Ω : Set (Ambient (n + 1))}` (target 2) | `source` | Subset $\Omega \subseteq \mathbb{R}^{n+1}$ whose boundary is parameterized locally. |
| `{c : LipschitzChart n}` (`motion`, `graph`, `lipConst`, `lip`, `radius`, `radius_pos`), `{x₀ : Ambient (n + 1)}`, `(h : c.Fits Ω x₀)` (target 2) | `source` | Fitting Lipschitz boundary chart of `Lipschitz-Boundary` at $x_0$. |
| `{g : Ambient (n + 1) → ℝ≥0∞}`, `(hg : Measurable g)` | `source` | Nonnegative Borel integrand $g : \mathbb{R}^{n+1} \to [0, \infty]$. |

## Theorem verdicts (constants and witnesses)

- No existential constants or witnesses in either conclusion; both are exact `lintegral` equalities.

## Source vs. note vs. Lean

- **Source against note:** Faithfully cites Evans–Gariepy §3.3 Theorem 3.9 and §3.3.4.B, and explicitly notes the Rademacher null-set convention for `∇ γ y`.
- **Note against Lean:** Both `lintegral_surfaceHausdorff_range_graph` and `lintegral_boundaryMeasure_ball_of_fits` match the note's Statement and `Challenges.AnalysisBase.Domains.LipschitzArea` verbatim.
- **Vacuity and junk values:** Non-vacuous (e.g., $\gamma \equiv 0$, $g = \mathbf{1}_{B(0, 1)}$). By Rademacher's theorem, `∇ γ y` is genuine Lebesgue-a.e., so the `lintegral` is unaffected by non-differentiability points. `1 + ‖∇ γ y‖ ^ 2 ≥ 1 > 0` guards `√` and `ENNReal.ofReal`.

## Mechanical warnings

`mfg.py coherence` reports `1069 notes, 0 problems` and no warnings for `Lipschitz-Graph-Area-Formula`.
