Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), proof of Theorem 4.1.2, printed pp. 47–48, and Exercise 2.17 a), printed p. 19:

- Standing probability space $(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$.
- Along partitions $0 = \tau_{N, 0} \le \cdots \le \tau_{N, K_N} = t$ of $[0, t]$ with mesh $\max_{j < K_N} \Delta\tau_{N, j} \to 0$, and uniformly bounded $\mathcal{H}_{\tau_{N, j}}$-measurable weights $a_{N, j}$:
  $$\sum_{j=0}^{K_N - 1} a_{N, j} (\Delta B_j)^2 - \sum_{j=0}^{K_N - 1} a_{N, j} \Delta\tau_j \longrightarrow 0 \quad \text{and} \quad \sum_{j=0}^{K_N - 1} a_{N, j} \Delta\tau_j \Delta B_j \longrightarrow 0 \quad \text{in } L^2(P).$$
- Note on misprint numbering (non-blocking): the note's Fidelity section refers to Exercise 2.17 a) as "misprint list, row 1"; in the current `paper_registry/misprints/Oksendal2003.md`, it is row 2 (row 1 is Theorem 2.1.5).

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Brownian-Variation-Mesh.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/BrownianVariationMesh.lean` (`tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh`, `tendsto_eLpNorm_sum_mul_mul_inc_of_mesh`)
- **No junk values:** Repeated partition points give zero terms; unused indices ($j \ge K_N$) extend by $0$; both sums are in $L^2(P)$ because weights are bounded and increments are Gaussian. At $t = 0$, every increment is $0$ and both limits hold trivially.
- **Note about `ham` pretty-printing:** The generated `## Formal status` block omits `[ℱ (τ N j)]`, whereas the challenge file explicitly states `(ham : ∀ N j, Measurable[ℱ (τ N j)] (a N j))` in both theorems.
- **Witnesses and dependencies:** No existential witness.

## Table of binders and hypotheses

Applies to both `tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh` and `tendsto_eLpNorm_sum_mul_mul_inc_of_mesh`:

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier. |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. |
| `{B : ℝ≥0 → Ω → ℝ}` | source | 1-dimensional Brownian motion $B_t$. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$. |
| `{P : Measure Ω}` | source | Underlying probability measure (implied by `IsPreBrownianReal`). |
| `(hB : IsFilteredPreBrownianReal B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Filtered pre-Brownian motion started at $0$. |
| `(t : ℝ≥0)` | source | Upper endpoint of $[0, t]$. |
| `{τ : ℕ → ℕ → ℝ≥0}` | source | Partition points $\tau_{N, j}$. |
| `{K : ℕ → ℕ}` | source | Number of cells $K_N$ in partition $N$. |
| `(hτ : ∀ N, Monotone (τ N))` | source | $\tau_{N, 0} \le \tau_{N, 1} \le \cdots$. |
| `(hτ0 : ∀ N, τ N 0 = 0)` | source | Each partition starts at $0$. |
| `(hτK : ∀ N, τ N (K N) = t)` | source | Each partition ends at $t$. |
| `(hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop (𝓝 0))` | source | Mesh tends to $0$. |
| `{a : ℕ → ℕ → Ω → ℝ}` | source | Weights $a_{N, j}$ standing for the bounded adapted coefficients in the proof of Thm 4.1.2. |
| `(ham : ∀ N j, Measurable[ℱ (τ N j)] (a N j))` | source | Each $a_{N, j}$ is $\mathcal{F}_{\tau_{N, j}}$-measurable (unused indices extend by `0`). |
| `{M : ℝ}` | source | Common bound constant for all weights. |
| `(hab : ∀ N j ω, \lvert a N j ω \rvert ≤ M)` | source | Uniform boundedness of the weights. |

### Fields of `IsFilteredPreBrownianReal B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianReal : IsPreBrownianReal B P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Increments $B_t - B_s$ are independent of $\mathcal{F}_s$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
