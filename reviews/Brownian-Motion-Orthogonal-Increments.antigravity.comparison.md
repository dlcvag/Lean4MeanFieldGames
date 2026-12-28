Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 2.2, (2.2.12), printed p. 14:

> $E^x[(B_{t_i} - B_{t_{i-1}})(B_{t_j} - B_{t_{j-1}})] = 0$ when $t_i < t_j$. (2.2.12)

where the product of two vectors is their Euclidean dot product.

## Declaration

`Challenges.AnalysisBase.Stochastic.BrownianMotionMoments` states:

```lean
theorem IsPreBrownianMotion.integral_inner_sub_sub_eq_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    {r s u v : ℝ≥0} (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) :
    ∫ ω, ⟪B s ω - B r ω, B v ω - B u ω⟫_ℝ ∂P = 0
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Underlying measurable sample space $\Omega$. |
| `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb R^n$. |
| `{B}`, `{x}`, `{P}` | source | Process $B$, starting point $x \in \mathbb R^n$, measure $P^x$. |
| `hB : IsPreBrownianMotion B x P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Coordinate definition of pre-Brownian motion; only laws are used, covering Brownian motion. |
| `{r s u v : ℝ≥0}`, `hrs : r ≤ s`, `hsu : s ≤ u`, `huv : u ≤ v` | source | Disjoint ordered intervals $[r, s]$ and $[u, v]$, generalizing $t_{i-1} < t_i \le t_{j-1} < t_j$. |

## Conclusion and non-vacuity

- The integrand `⟪B s ω - B r ω, B v ω - B u ω⟫_ℝ` is Bochner integrable under `hB` (since each $B_t - x$ is in $L^2(P)$ via `Brownian-Motion-Covariance` / `Brownian-Motion-Mean`), so the zero integral is genuine and not the Bochner junk value $0$.
- `⟪·, ·⟫_ℝ` matches the Euclidean dot product.
- Edge cases (degenerate intervals and $n = 0$) hold cleanly.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Motion-Orthogonal-Increments.md` matches the Lean declaration and Øksendal (2.2.12) accurately.

## Verdict

Verdict: PASS.
