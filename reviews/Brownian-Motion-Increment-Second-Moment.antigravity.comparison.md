Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 2.2, (2.2.10), printed p. 13:

> Moreover, $E^x[(B_t - B_s)^2] = n(t - s)$ if $t \ge s$. (2.2.10)

where $(B_t - B_s)^2$ denotes the squared Euclidean norm of $B_t - B_s$.

## Declaration

`Challenges.AnalysisBase.Stochastic.BrownianMotion` states:

```lean
theorem IsPreBrownianMotion.integral_norm_sub_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ‖B t ω - B s ω‖ ^ 2 ∂P = n * ((t : ℝ) - s)
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Underlying measurable sample space $\Omega$. |
| `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb R^n$. |
| `{B}`, `{x}`, `{P}` | source | Process $B$, starting point $x \in \mathbb R^n$, measure $P^x$. |
| `hB : IsPreBrownianMotion B x P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Coordinate definition of pre-Brownian motion; only laws are used, covering Brownian motion. |
| `{s t : ℝ≥0}`, `hst : s ≤ t` | source | Times $0 \le s \le t$ matching (2.2.10). |

## Conclusion and non-vacuity

- Real subtraction `((t : ℝ) - s)` matches $t - s \ge 0$ (not truncated `ℝ≥0` subtraction).
- `‖B t ω - B s ω‖ ^ 2` is always integrable under `hB` (by `memLp_eval` / `integrable_inner_sub_start`), so the Bochner integral is genuine and not the junk value $0$.
- Edge cases `s = t` and `n = 0` hold cleanly.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Motion-Increment-Second-Moment.md` matches the Lean declaration and Øksendal (2.2.10) accurately.

## Verdict

Verdict: PASS.
