Verdict: PASS

Note: `Matrix-Variance-Positive-Semidefinite` (`vault/AnalysisBase/Convex/Matrix-Variance-Positive-Semidefinite.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that it is a project lemma, a standard fact).
Challenge: `Challenges/AnalysisBase/Convex/TraceSquareInequalities.lean` (`AnalysisBase.Convex.posSemidef_integral_sq_sub_sq`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that it is a project lemma with no printed source, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/AnalysisBase/Convex/Matrix-Variance-Positive-Semidefinite.md`:
  - $(\alpha, \mu)$ is a measure space;
  - $m : \alpha \to \mathbb{R}$ is nonnegative everywhere with $\int_\alpha m \, d\mu = 1$;
  - $R : \alpha \to \mathbb{R}^{d \times d}$ satisfies $R(x)$ symmetric for all $x \in \alpha$, and each entry of $mR$ and $mR^2$ is $\mu$-integrable.
- Definitions: $M = \int m R \, d\mu$ and $R_2 = \int m R^2 \, d\mu$ entrywise.
- Conclusion: $R_2 - M^2 = \int m(R - M)^2 \, d\mu$ entrywise, and $R_2 - M^2$ is positive semidefinite.
- **Proof sketch:** Since $\int m \, d\mu = 1 \ne 0$, the Bochner integral is non-junk so $m$ is $\mu$-integrable (`Integrable m μ`) with $\int m = 1$. Expanding entrywise gives $m(R - M)^2 = mR^2 - mRM - MmR + mM^2$. By linearity of the integral and entrywise definition of $M$, $\int m(R - M)^2 = R_2 - M^2 - M^2 + M^2 = R_2 - M^2$. Moreover, symmetry of each $R(x)$ makes $M$ symmetric, so $R(x) - M$ is symmetric and $(R(x) - M)^2 = (R(x) - M)^\top (R(x) - M) \succeq 0$; for any vector $v \in \mathbb{R}^d$, $v^\top (R_2 - M^2) v = \int m(x) \lVert (R(x) - M) v \rVert^2 \, d\mu(x) \ge 0$, and $R_2 - M^2$ is symmetric, hence positive semidefinite.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{α : Type*} [MeasurableSpace α]` | standing | Measure space $(\alpha, \mu)$ in `## Statement` |
| `{d : ℕ}` | ruled (plan.md, section 7, project lemma) | Matrix dimension $d \in \mathbb{N}$ |
| `{μ : Measure α}` | ruled (plan.md, section 7, project lemma) | Measure $\mu$ on $\alpha$ |
| `{m : α → ℝ}` | ruled (plan.md, section 7, project lemma) | Density / probability weight $m : \alpha \to \mathbb{R}$ |
| `(hm_nonneg : ∀ x, 0 ≤ m x)` | ruled (plan.md, section 7, project lemma) | Nonnegativity of $m$ everywhere |
| `(hm_mass : ∫ x, m x ∂μ = 1)` | ruled (plan.md, section 7, project lemma) | Unit mass $\int m \, d\mu = 1$ (which also forces `Integrable m μ`) |
| `{R : α → Matrix (Fin d) (Fin d) ℝ}` | ruled (plan.md, section 7, project lemma) | Matrix-valued function $R$ |
| `(hR_symm : ∀ x, (R x).IsSymm)` | ruled (plan.md, section 7, project lemma) | Symmetry of each $R(x)$ |
| `(hR_int : ∀ i j, Integrable (fun x ↦ m x * R x i j) μ)` | ruled (plan.md, section 7, project lemma) | Entrywise integrability of $m R$ |
| `(hRR_int : ∀ i j, Integrable (fun x ↦ m x * (R x * R x) i j) μ)` | ruled (plan.md, section 7, project lemma) | Entrywise integrability of $m R^2$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** States `R2 - M * M = diff2 ∧ (R2 - M * M).PosSemidef` matching $R_2 - M^2 = \int m (R - M)^2 \, d\mu$ and positive semidefiniteness identically (`PosSemidef` includes symmetry).
- **Junk values:** `hm_mass : ∫ x, m x ∂μ = 1` prevents `m` from being non-integrable (non-integrable functions have Bochner integral `0 ≠ 1`); `hR_int` and `hRR_int` ensure every integral in `M`, `R2`, and `diff2` is a genuine Bochner integral without junk values.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g. two-point probability space with distinct symmetric matrices $R_1, R_2$).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Matrix-Variance-Positive-Semidefinite`.
