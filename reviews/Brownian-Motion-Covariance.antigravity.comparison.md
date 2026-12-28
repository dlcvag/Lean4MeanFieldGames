Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 2.2, (2.2.9), printed p. 13:

> and $E^x[(B_t - x)^2] = nt$, $E^x[(B_t - x)(B_s - x)] = n \min(s, t)$. (2.2.9)

where $(B_t - x)(B_s - x)$ denotes the Euclidean dot product and $(B_t - x)^2$ its squared Euclidean norm.

## Declarations

`Challenges.AnalysisBase.Stochastic.BrownianMotionMoments` states:

1. `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_inner_sub_start`:
```lean
theorem IsPreBrownianMotion.integrable_inner_sub_start {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    (s t : ℝ≥0) : Integrable (fun ω ↦ ⟪B t ω - x, B s ω - x⟫_ℝ) P
```

2. `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_inner_sub_start`:
```lean
theorem IsPreBrownianMotion.integral_inner_sub_start {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    (s t : ℝ≥0) : ∫ ω, ⟪B t ω - x, B s ω - x⟫_ℝ ∂P = n * min (s : ℝ) t
```

3. `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_start_sq`:
```lean
theorem IsPreBrownianMotion.integral_norm_sub_start_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    (t : ℝ≥0) : ∫ ω, ‖B t ω - x‖ ^ 2 ∂P = n * (t : ℝ)
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Underlying measurable sample space $\Omega$. |
| `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb R^n$. |
| `{B}`, `{x}`, `{P}` | source | Process $B$, starting point $x \in \mathbb R^n$, measure $P^x$. |
| `hB : IsPreBrownianMotion B x P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Coordinate definition of pre-Brownian motion; only laws are used, covering Brownian motion. |
| `s t : ℝ≥0` (or `t : ℝ≥0`) | source | Arbitrary nonnegative times $s, t \ge 0$. |

## Conclusion and non-vacuity

- `integrable_inner_sub_start` guarantees that both Bochner integrals are genuine (not the junk value $0$), including the $s = t$ case `‖B t ω - x‖ ^ 2 = ⟪B t ω - x, B t ω - x⟫_ℝ`.
- `⟪·, ·⟫_ℝ` and `‖·‖ ^ 2` match the Euclidean dot product and squared Euclidean norm.
- Both `n = 0` and `s = 0` or `t = 0` hold cleanly.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Motion-Covariance.md` matches all three declarations and accurately explains the non-vacuity integrability lemma.

## Verdict

Verdict: PASS.
