Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Section 3.3, printed p. 35, after (3.3.1), together with Definition 3.1.2 (printed p. 24) and Exercise 7.12 (printed p. 135):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with a filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$ started at $0$ (standing convention: paths of $B$ are continuous, p. 15) such that $B_t$ is a martingale with respect to $\mathcal{H}_t$ (condition (ii)' a) of Definition 3.3.2).
- Under Definition 3.1.2, all sets of measure zero are included in $\mathcal{F}_t$ (for all $t$, equivalently in $\mathcal{F}_0$ since $\mathcal{F}_0 \subseteq \mathcal{F}_t$).
- Integrand $f \in \mathcal{W}_{\mathcal{H}} = \bigcap_{T > 0} \mathcal{W}_{\mathcal{H}}(0, T)$.
- Section 3.3, p. 35: "As before there exists a $t$-continuous version of this integral. ... It is, however, a local martingale. See Karatzas and Shreve (1991), p. 146. See also Exercise 7.12."
- Exercise 7.12, p. 135: "An $\mathcal{N}_t$-adapted stochastic process $Z(t) \in \mathbb{R}^n$ is called a local martingale with respect to the given filtration $\{\mathcal{N}_t\}$ if there exists an increasing sequence of $\mathcal{N}_t$-stopping times $\tau_k$ such that $\tau_k \to \infty$ a.s. as $k \to \infty$ and $Z(t \wedge \tau_k)$ is an $\mathcal{N}_t$-martingale for all $k$."

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Ito-Integral-W-Local-Martingale.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/ItoIntegralWLocalMartingale.lean`
- **Three target theorems:**
  1. `exists_continuous_itoIntegralW`: produces $M : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$ with each $M_t$ measurable, every path continuous on $[0, \infty)$, and $M_t = \int_0^t f\,dB$ a.s. for all $t \ge 0$.
  2. `localMartingale_itoIntegralW`: given `hnull` and any such version $M$, proves `Adapted ℱ M` and the exact definition of Exercise 7.12 using Mathlib's `stoppedProcess M (τ k)` and `Martingale`, with `Monotone` stopping times `τ k : Ω → WithTop ℝ≥0` tending to `⊤` almost surely.
  3. `locally_martingale_itoIntegralW`: under the same hypotheses, proves Mathlib's `ProbabilityTheory.Locally (fun X ↦ Martingale X ℱ P) ℱ M P` (which stops $1_{\{\tau_k > 0\}} M$).
- **Consistency of `∀ T, f ∈ itoClassW ℱ P 0 T` with $\mathcal{W}_{\mathcal{H}} = \bigcap_{T > 0} \mathcal{W}_{\mathcal{H}}(0, T)$:** At $T = 0$, `timeVolume 0 0 = 0`, so condition (iii)' holds automatically; conditions (i) and (ii)' b) are independent of $T$. Hence `∀ T : ℝ≥0, f ∈ itoClassW ℱ P 0 T` is equivalent to `∀ T > 0, f ∈ itoClassW ℱ P 0 T`.
- **Null-set assumption `hnull`:** `∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s` captures Definition 3.1.2 restricted to measurable sets, matching `Ito-Integral-Martingale` and `Brownian-Motion-Augmented-Filtration`. It is needed so a measurable version $M$ is adapted and so approximating martingales can be modified on a null set to be everywhere continuous.
- **No junk values:** `itoIntegralW B ℱ P 0 t f` is well defined for every $t \ge 0$ since `f ∈ itoClassW ℱ P 0 t`. In `localMartingale_itoIntegralW`, `stoppedProcess M (τ k)` matches $M_{t \wedge \tau_k}$ (and $t \wedge \top = t$ in `WithTop ℝ≥0`).
- **Note about Exercise 7.12 "increasing":** Read as non-decreasing (`Monotone`), which is standard in stochastic calculus (a sequence of stopping times with $\tau_k \le \tau_{k+1}$).
- **Witnesses and dependencies:** In part 1, $M$ may depend on $B, \mathcal{F}, P, f$. In part 2, $\tau$ may depend on $B, \mathcal{F}, P, f, M$ (matching Exercise 7.12). In part 3, `Locally` allows the localizing sequence to depend on the same data.
- **Note:** The generated `## Formal status` section shows only the first theorem (`exists_continuous_itoIntegralW`), while the frontmatter `lean:` list and the challenge file contain all three theorems. All three match the `## Statement` section exactly.

## Table of binders and hypotheses

Applies to `exists_continuous_itoIntegralW` (first 7 rows), `localMartingale_itoIntegralW` (all rows), and `locally_martingale_itoIntegralW` (all rows):

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier. |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. |
| `{B : ℝ≥0 → Ω → ℝ}` | source | 1-dimensional Brownian motion $B_t$. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ (Def. 3.3.2). |
| `{P : Measure Ω}` | source | Underlying probability measure (implied by `IsPreBrownianReal`). |
| `(hB : IsFilteredPreBrownianReal B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Filtered pre-Brownian motion started at $0$ (gives $P(\Omega) = 1$, Gaussian increments, adaptedness, and increment independence from $\mathcal{F}_s$). |
| `(hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)` | standing | Øksendal's standing convention from p. 15 that Brownian paths are continuous (a.s.). |
| `(hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)` | standing | Parts 2 and 3 only: Øksendal's Def. 3.1.2 (all null sets included in $\mathcal{F}_t$), restricted to measurable sets as in `Ito-Integral-Martingale`. |
| `{f : ℝ≥0 → Ω → ℝ}` | source | Integrand process $f(t, \omega)$. |
| `(hf : ∀ T, f ∈ itoClassW ℱ P 0 T)` | source | $f \in \mathcal{W}_{\mathcal{H}} = \bigcap_{T > 0} \mathcal{W}_{\mathcal{H}}(0, T)$ (Def. 3.3.2; $T = 0$ is vacuous). |
| `{M : ℝ≥0 → Ω → ℝ}` | source | Parts 2 and 3 only: the $t$-continuous version of the integral. |
| `(hMm : ∀ t, Measurable (M t))` | source | Parts 2 and 3 only: each $M_t$ is measurable (part of the version provided by part 1). |
| `(hMc : ∀ ω, Continuous fun t ↦ M t ω)` | source | Parts 2 and 3 only: every path of $M$ is continuous (the $t$-continuous version from p. 35, provided by part 1). |
| `(hM : ∀ t, M t =ᵐ[P] itoIntegralW B ℱ P 0 t f)` | source | Parts 2 and 3 only: $M$ is a version of $t \mapsto \int_0^t f\,dB$. |

### Fields of `IsFilteredPreBrownianReal B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianReal : IsPreBrownianReal B P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Increments $B_t - B_s$ are independent of $\mathcal{F}_s$. |

### Conjuncts of `f ∈ itoClassW ℱ P 0 T`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `Measurable (Function.uncurry f)` | source | Condition (i) of Def. 3.3.2: joint measurability. |
| `Adapted ℱ f` | source | Condition (ii)' b) of Def. 3.3.2: $\mathcal{F}_t$-adaptedness. |
| `∀ᵐ ω ∂P, ∫⁻ t, ENNReal.ofReal (f t ω ^ 2) ∂(timeVolume 0 T) < ∞` | source | Condition (iii)' of Def. 3.3.2: $P(\int_0^T f(t, \omega)^2\,dt < \infty) = 1$, using `∫⁻`. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
