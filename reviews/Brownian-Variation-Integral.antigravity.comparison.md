Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), proof of Theorem 4.1.2, printed pp. 47–48, (4.1.13):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$.
- After the reductions to $g \in C^2([0, \infty) \times \mathbb{R})$ with bounded derivatives and elementary (bounded, adapted, piecewise constant) $u, v$, with $X$ having continuous adapted paths, put $a(t) = \partial_{xx} g(t, X_t) v^2(t, \omega)$ and $a_j = a(t_j)$ along partitions of $[0, t]$ whose mesh $\max_j \Delta t_j \to 0$ (and refining the jump points of $v$).
- Claim: $\sum_j a_j (\Delta B_j)^2 \to \int_0^t a(s)\,ds$ in $L^2(P)$ as $\Delta t_j \to 0$.

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Brownian-Variation-Integral.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/BrownianVariationIntegral.lean` (`AnalysisBase.Stochastic.tendsto_eLpNorm_sum_deriv_deriv_mul_sq_inc_sub_integral`)
- **No junk values:** For $s \ge 0$, $x \mapsto g(s, x)$ is $C^2$ on $\mathbb{R}$, so `deriv (deriv (g s)) x` is a genuine second derivative everywhere. The integrand `s ↦ deriv (deriv (g s)) (X s ω) * v s ω ^ 2` is measurable in $s$ and bounded by $C M^2$, so its Bochner integral over `timeVolume 0 t` is genuinely integrable for every $\omega$.
- **Exact match with the book's reduction:** `hvτ` enforces that $v$ is constant on each cell $[\tau_{N, j}, \tau_{N, j+1})$, capturing that the partitions contain the jump times of the elementary $v$; `hXm`/`hXa`/`hXc` match the book's continuous adapted $X$ (and ruling ST4); `hgC` and `hvM` retain only the boundedness actually used. The drift $u$ does not enter and is omitted.
- **Witnesses and dependencies:** No existential witness.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier. |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. |
| `{B : ℝ≥0 → Ω → ℝ}` | source | 1-dimensional Brownian motion $B_t$. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$. |
| `{P : Measure Ω}` | source | Underlying probability measure (implied by `IsPreBrownianReal`). |
| `(hB : IsFilteredPreBrownianReal B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Filtered pre-Brownian motion started at $0$. |
| `(t : ℝ≥0)` | source | Upper endpoint of $[0, t]$. |
| `{τ : ℕ → ℕ → ℝ≥0}` | source | Partition points $\tau_{N, j}$ of $[0, t]$. |
| `{K : ℕ → ℕ}` | source | Number of subintervals in partition $N$. |
| `(hτ : ∀ N, Monotone (τ N))` | source | $\tau_{N, 0} \le \tau_{N, 1} \le \cdots$. |
| `(hτ0 : ∀ N, τ N 0 = 0)` | source | Each partition starts at $0$. |
| `(hτK : ∀ N, τ N (K N) = t)` | source | Each partition ends at $t$. |
| `(hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop (𝓝 0))` | source | Mesh $\max_{j < K_N} \Delta\tau_{N, j} \to 0$. |
| `{g : ℝ → ℝ → ℝ}` | source | Function $g(s, x)$ (values at $s < 0$ unused). |
| `(hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))` | source | $g \in C^2([0, \infty) \times \mathbb{R})$ (Theorem 4.1.2). |
| `{C : ℝ}` | source | Bound constant for $\partial_{xx} g$. |
| `(hgC : ∀ s x, 0 ≤ s → \lvert deriv (deriv (g s)) x \rvert ≤ C)` | source | Boundedness of $\partial_{xx} g$ (after Øksendal's reduction). |
| `{X v : ℝ≥0 → Ω → ℝ}` | source | Processes $X$ and $v$. |
| `(hXm : Measurable (Function.uncurry X))` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Joint measurability of $X$. |
| `(hXa : Adapted ℱ X)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Adaptedness of $X$. |
| `(hXc : ∀ᵐ ω ∂P, Continuous fun s ↦ X s ω)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Almost surely continuous paths of $X$ (Øksendal's p. 33 convention). |
| `(hvm : Measurable (Function.uncurry v))` | source | Joint measurability of $v$ (elementary process in $\mathcal{V}$). |
| `(hva : Adapted ℱ v)` | source | Adaptedness of $v$ (elementary process in $\mathcal{V}$). |
| `{M : ℝ}` | source | Bound constant for $v$. |
| `(hvM : ∀ s ω, \lvert v s ω \rvert ≤ M)` | source | Boundedness of $v$ (elementary process (3.1.9)). |
| `(hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), v s = v (τ N j))` | source | $v$ is constant on each cell $[\tau_{N, j}, \tau_{N, j+1})$ (partitions refine jump times of elementary $v$). |

### Fields of `IsFilteredPreBrownianReal B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianReal : IsPreBrownianReal B P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Increments $B_t - B_s$ are independent of $\mathcal{F}_s$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
