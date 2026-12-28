Verdict: PASS

## Source premises first

This note is tagged `project-lemma`, recording the standard probability estimate behind Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Section 3.3, printed p. 35, (3.3.1):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with a filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$ such that $B_t$ is a martingale with respect to $\mathcal{H}_t$ (with increments independent of $\mathcal{H}_s$, as used in the construction of the Itô integral in §3.1–3.3).
- Øksendal does not state or prove this inequality explicitly; he cites Friedman (1975, Chap. 4) and McKean (1969, Chap. 2) for the convergence of $\int_0^t f_n\,dB_s$ in probability when $\int_0^t \lvert f_n - f\rvert^2\,ds \to 0$ in probability.
- Standard lemma for step processes $\varphi = \sum_{j=0}^{N-1} a_j \mathbf{1}_{[\tau_j, \tau_{j+1})}$ with $\tau_0 \le \tau_1 \le \cdots$, bounded $\mathcal{F}_{\tau_j}$-measurable $a_j$, $\varepsilon > 0$, and $\delta \ge 0$:
  $$P\Bigl(\Bigl\lvert \sum_{j=0}^{N-1} a_j (B_{\tau_{j+1}} - B_{\tau_j})\Bigr\rvert \ge \varepsilon\Bigr) \le P\Bigl(\sum_{j=0}^{N-1} a_j^2 (\tau_{j+1} - \tau_j) > \delta\Bigr) + \frac{\delta}{\varepsilon^2}.$$

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Ito-Step-Probability-Estimate.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/ItoStepEstimate.lean` (`AnalysisBase.Stochastic.measure_abs_sum_mul_inc_ge_le`)
- **Truth and non-vacuity:** Stopping the coefficients at $a'_j = a_j \mathbf{1}_{\{S_j \le \delta\}}$ with $S_j = \sum_{i \le j} a_i^2 (\tau_{i+1} - \tau_i)$ keeps them bounded by $M$ and $\mathcal{F}_{\tau_j}$-measurable; $\sum_{j<N} (a'_j)^2 \Delta\tau_j \le \delta$ everywhere; the elementary Itô isometry gives $E[(\sum_{j<N} a'_j \Delta B_j)^2] = \sum_{j<N} E[(a'_j)^2] \Delta\tau_j \le \delta$; Chebyshev gives $P(\lvert \sum a'_j \Delta B_j\rvert \ge \varepsilon) \le \delta / \varepsilon^2$. On $\{S_{N-1} \le \delta\}$, both sums coincide.
- **No junk values:** `P` returns values in `ℝ≥0∞`, so the measure inequalities hold unconditionally (and `ENNReal.ofReal (δ / ε ^ 2)` is exact because `0 < ε` and `0 ≤ δ`). At `N = 0`, both sums are `0`, LHS is `P ∅ = 0` since `0 < ε`, and RHS is `0 + ENNReal.ofReal (δ / ε^2) ≥ 0`. At `δ = 0`, `ENNReal.ofReal 0 = 0`, and if $\sum a_j^2 \Delta\tau_j = 0$ then every $a_j \sqrt{\Delta\tau_j} = 0$, so $a_j \Delta B_j = 0$ a.s., making the inequality true.
- **Note about `ham` pretty-printing:** In the generated `## Formal status` block Lean drops the `[ℱ (τ j)]` instance bracket, whereas the challenge source explicitly has `(ham : ∀ j, Measurable[ℱ (τ j)] (a j))`, which is the exact mathematical condition.
- **Note on provenance:** The note clearly discloses in Fidelity that Øksendal does not state this estimate explicitly and labels itself `project-lemma`.
- **Witnesses and dependencies:** No existential witness; the inequality holds for every choice of parameters.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier. |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. |
| `{B : ℝ≥0 → Ω → ℝ}` | source | 1-dimensional Brownian motion $B_t$. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$. |
| `{P : Measure Ω}` | source | Probability measure on $(\Omega, \mathcal{F})$ (implied by `IsPreBrownianReal`). |
| `(hB : IsFilteredPreBrownianReal B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Filtered pre-Brownian motion started at $0$. |
| `{τ : ℕ → ℝ≥0}` | source | Partition times $\tau_0, \tau_1, \dots$ of the step process. |
| `(hτ : Monotone τ)` | source | $\tau_0 \le \tau_1 \le \cdots$ (repeated points allowed, adding zero terms). |
| `{a : ℕ → Ω → ℝ}` | source | Coefficients $a_j(\omega)$ of the step process. |
| `(ham : ∀ j, Measurable[ℱ (τ j)] (a j))` | source | Each $a_j$ is $\mathcal{F}_{\tau_j}$-measurable (adapted step process). |
| `{M : ℝ}` | source | Uniform bound constant for the coefficients. |
| `(hab : ∀ j ω, \lvert a j ω \rvert ≤ M)` | source | Boundedness of the coefficients (as in Øksendal's elementary functions (3.1.9)). |
| `(N : ℕ)` | source | Number of cells in the finite sum. |
| `{ε δ : ℝ}` | source | Threshold parameters in the probability estimate. |
| `(hε : 0 < ε)` | source | Positive deviation threshold (prevents division by $0$ in $\delta / \varepsilon^2$). |
| `(hδ : 0 ≤ δ)` | source | Nonnegative variance threshold (includes the sharp endpoint $\delta = 0$). |

### Fields of `IsFilteredPreBrownianReal B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianReal : IsPreBrownianReal B P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Increments $B_t - B_s$ are independent of $\mathcal{F}_s$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
