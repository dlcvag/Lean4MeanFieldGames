# Fidelity Audit: `Lp-Dual-Separable`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), `literature/books/foundations/Brezis2011.pdf`, Chapter 4, Section 4.3(A), Theorem 4.11 (Riesz representation $(L^p(\Omega))^* \cong L^{p'}(\Omega)$ for $1 < p < \infty$, printed p. 97) and Theorem 4.13 ($L^q(\Omega)$ is separable for $1 \le q < \infty$ on a separable measure space, printed p. 98, PDF p. 113).

- Measure space: $(\Omega, \mathcal{M}, \mu)$ a $\sigma$-finite (standing setting of Brezis Chapter 4) separable measure space (defined on p. 98 as having a countably generated $\sigma$-algebra $\mathcal{M}$).
- Exponent: $1 < p < \infty$. Both endpoints genuinely fail: for $p = 1$, $(L^1([0, 1]))^* \cong L^\infty([0, 1])$ is non-separable (Brezis Remark 8, p. 103); for $p = \infty$, $L^\infty([0, 1])$ is non-separable and hence its dual $(L^\infty([0, 1]))^*$ is non-separable (Brezis Theorem 3.26, p. 73).
- Conclusion: the continuous dual $(L^p(\Omega, \mu))^*$ is separable.

## Binder and hypothesis table

Declaration audited: `AnalysisBase.Lp.separableSpace_dual_lp` (challenge `Challenges.AnalysisBase.Lp.Reflexive`, lines 24–27).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{α : Type*}` | typing | Underlying carrier type of the measure space $\Omega$. |
| `[MeasurableSpace α]` | source | $\sigma$-algebra $\mathcal{M}$ on $\Omega$. |
| `{μ : Measure α}` | source | Measure $\mu$ on $(\Omega, \mathcal{M})$. |
| `[IsFiniteMeasure μ]` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): Brezis Theorems 4.11 and 4.13 assume $\sigma$-finite $\mu$; the Statement names finiteness of $\mu$, is true as written, and the Fidelity section states that Brezis uses $\sigma$-finiteness and this note proves less. |
| `[IsSeparable μ]` | ruled | Generalization allowed by `plan.md` section 14 (Mathlib's `MeasureTheory.IsSeparable μ`, which is weaker than Brezis's countably generated $\sigma$-algebra and covers completed Lebesgue measure; proof sketch below). |
| `{p : ℝ≥0∞}` | source | Exponent $p \in [0, \infty]$ of $L^p(\mu)$. |
| `[Fact (1 ≤ p)]` | typing | Needed in Mathlib for the `NormedAddCommGroup` / `NormedSpace ℝ` instance on `Lp ℝ p μ` so `StrongDual ℝ (Lp ℝ p μ)` typechecks (mathematically implied by `1 < p`). |
| `(hp : 1 < p)` | source | Lower bound $1 < p$ of Brezis §4.3(A); fails at $p = 1$ since $(L^1([0, 1]))^* \cong L^\infty([0, 1])$ is not separable. |
| `(hp_top : p ≠ ⊤)` | source | Upper bound $p < \infty$ of Brezis §4.3(A); fails at $p = \infty$ since $L^\infty([0, 1])$ and hence its dual are not separable. |

## Proof sketch for the `IsSeparable μ` generalization (`plan.md` section 14)

Let $q \in (1, \infty)$ be the Hölder conjugate of $p$ ($1/p + 1/q = 1$). Because $\mu$ is finite and $1 < p < \infty$, the Riesz representation theorem gives a linear isometry `StrongDual ℝ (Lp ℝ p μ) ≃ₗᵢ[ℝ] Lp ℝ q μ`. Since `IsSeparable μ` provides a countable family $\mathcal{C}$ of measurable sets approximating every measurable set in symmetric-difference measure, finite $\mathbb{Q}$-linear combinations of indicators $\{\mathbf{1}_T : T \in \mathcal{C}\}$ form a countable dense subset of `Lp ℝ q μ` (as simple functions are dense in $L^q(\mu)$ for $1 \le q < \infty$, and $\|\mathbf{1}_S - \mathbf{1}_T\|_q = \mu(S \mathbin{\triangle} T)^{1/q}$). Transporting this countable dense subset along the isometry yields `SeparableSpace (StrongDual ℝ (Lp ℝ p μ))`.

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Constants and witnesses:** None (`TopologicalSpace.SeparableSpace` is a `Prop` asserting existence of a countable dense subset of `StrongDual ℝ (Lp ℝ p μ)`).
- **Vacuity and junk values:** No junk values; `1 < p` and `p ≠ ⊤` exclude all degenerate exponents. Trivially satisfiable, e.g. `α = Set.Icc (0 : ℝ) 1` with restricted Lebesgue measure and `p = 2`.
- **Restricted-statement ruling check (`plan.md` section 7, 22 November 2026):** All three conditions are satisfied for `[IsFiniteMeasure μ]`: Statement names finiteness of the measure, Statement is true as written, and Fidelity section states that Brezis works on $\sigma$-finite spaces and this note proves less.

## Note vs. Lean comparison

The vault note `vault/AnalysisBase/Lp/Lp-Dual-Separable.md` matches the Lean signature in `Challenges/AnalysisBase/Lp/Reflexive.lean` accurately, defines Mathlib's `IsSeparable` in standard mathematical language in the Statement, discloses the finite-measure restriction, and explains why $p = \infty$ fails.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `Lp-Dual-Separable`.
