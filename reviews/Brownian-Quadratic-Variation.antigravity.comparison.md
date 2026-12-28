Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), proof of Theorem 4.1.2, printed pp. 47–48, (4.1.13):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$.
- Putting $a(t) = \partial_{xx} g(t, X_t) v^2(t, \omega)$ and $a_j = a(t_j)$, bounded and $\mathcal{H}_{t_j}$-measurable after reducing to bounded derivatives of $g$ and elementary $v$, the book computes
  $$E\Bigl[\Bigl(\sum_j a_j (\Delta B_j)^2 - \sum_j a_j \Delta t_j\Bigr)^2\Bigr] = 2 \sum_j E[a_j^2] (\Delta t_j)^2 \longrightarrow 0 \quad \text{as } \Delta t_j \to 0.$$

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Brownian-Quadratic-Variation.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/BrownianQuadraticVariation.lean` (`integral_sq_sum_mul_sq_inc_sub_sum_mul`, `tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul`)
- **Two target theorems:**
  1. `integral_sq_sum_mul_sq_inc_sub_sum_mul`: exact identity $E[(\sum_{j<N} a_j (\Delta B_j)^2 - \sum_{j<N} a_j \Delta\tau_j)^2] = 2 \sum_{j<N} E[a_j^2] (\Delta\tau_j)^2$ for arbitrary monotone $\tau$ and bounded $\mathcal{F}_{\tau_j}$-measurable $a_j$.
  2. `tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul`: $L^2(P)$-convergence to $0$ on uniform partitions $t_j = jt/N$ of $[0, t]$ (arbitrary partitions with mesh $\to 0$ are in `Brownian-Variation-Mesh`; identification of the integral limit $\int_0^t a(s)\,ds$ is in `Brownian-Variation-Integral`).
- **No junk values:** Both `a j` (bounded) and `B (τ (j+1)) - B (τ j)` (Gaussian) have moments of all orders, so every Bochner integral is genuinely integrable. Unused indices (`N = 0`, `j ≥ N`) in item 2 extend by `0`.
- **Note about `ham` pretty-printing:** The generated `## Formal status` block drops `[ℱ (τ j)]`, whereas the challenge file explicitly requires `(ham : ∀ j, Measurable[ℱ (τ j)] (a j))` (and `Measurable[ℱ ((j : ℝ≥0) * t / N)] (a N j)` in item 2).
- **Witnesses and dependencies:** No existential witness.

## Table of binders and hypotheses

Applies per theorem as noted in the Reason column:

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier (items 1–2). |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$ (items 1–2). |
| `{B : ℝ≥0 → Ω → ℝ}` | source | 1-dimensional Brownian motion $B_t$ (items 1–2). |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ (items 1–2). |
| `{P : Measure Ω}` | source | Underlying probability measure (implied by `IsPreBrownianReal`). |
| `(hB : IsFilteredPreBrownianReal B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Filtered pre-Brownian motion started at $0$ (items 1–2). |
| `{τ : ℕ → ℝ≥0}` | source | Item 1: partition times $\tau_0, \tau_1, \dots$. |
| `(hτ : Monotone τ)` | source | Item 1: $\tau_0 \le \tau_1 \le \cdots$. |
| `(t : ℝ≥0)` | source | Item 2: upper endpoint of $[0, t]$. |
| `{a : ℕ → Ω → ℝ}` / `{a : ℕ → ℕ → Ω → ℝ}` | source | General bounded adapted weights standing for $\partial_{xx} g\,v^2$. |
| `(ham : ∀ j, Measurable[ℱ (τ j)] (a j))` / `(ham : ∀ N j, Measurable[ℱ ((j : ℝ≥0) * t / N)] (a N j))` | source | Each weight is adapted at the left endpoint (unused indices in item 2 extend by `0`). |
| `{M : ℝ}` | source | Uniform bound constant for the weights. |
| `(hab : ∀ j ω, \lvert a j ω \rvert ≤ M)` / `(hab : ∀ N j ω, \lvert a N j ω \rvert ≤ M)` | source | Boundedness of the weights (after Øksendal's reductions). |
| `(N : ℕ)` | source | Item 1: number of terms in the sum. |

### Fields of `IsFilteredPreBrownianReal B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianReal : IsPreBrownianReal B P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Increments $B_t - B_s$ are independent of $\mathcal{F}_s$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
