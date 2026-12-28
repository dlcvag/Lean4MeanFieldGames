Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 2.2, (2.2.14), printed pp. 14–15, and Exercise 2.8, pp. 17–18:

> For Brownian motion $B_t$ it is not hard to prove that (See Exercise 2.8)
> $$E^x[\lvert B_t - B_s \rvert^4] = n(n + 2)\lvert t - s \rvert^2. \quad (2.2.14)$$
> So Brownian motion satisfies Kolmogorov's condition (2.2.13) with $\alpha = 4$, $D = n(n + 2)$ and $\beta = 1$.

## Declarations

`Challenges.AnalysisBase.Stochastic.BrownianMotionFourthMoment` states:

1. `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_norm_sub_pow_four`:
```lean
theorem IsPreBrownianMotion.integrable_norm_sub_pow_four {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (s t : ℝ≥0) :
    Integrable (fun ω ↦ ‖B t ω - B s ω‖ ^ 4) P
```

2. `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_pow_four`:
```lean
theorem IsPreBrownianMotion.integral_norm_sub_pow_four {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (s t : ℝ≥0) :
    ∫ ω, ‖B t ω - B s ω‖ ^ 4 ∂P = n * (n + 2) * ((t : ℝ) - s) ^ 2
```

3. `AnalysisBase.Stochastic.IsPreBrownianMotion.isKolmogorovProcess`:
```lean
theorem IsPreBrownianMotion.isKolmogorovProcess {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (hBm : ∀ t, Measurable (B t)) :
    IsKolmogorovProcess B P 4 2 (n * (n + 2))
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Underlying measurable sample space $\Omega$. |
| `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb R^n$. |
| `{B}`, `{x}`, `{P}` | source | Process $B$, starting point $x \in \mathbb R^n$, measure $P^x$. |
| `hB : IsPreBrownianMotion B x P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Coordinate definition of pre-Brownian motion; only laws are used, covering Brownian motion. |
| `s t : ℝ≥0` | source | Arbitrary times $s, t \ge 0$. |
| `hBm : ∀ t, Measurable (B t)` (in `isKolmogorovProcess`) | standing | Øksendal p. 9 and Definition 2.1.4 (p. 10) require random variables to be measurable; needed for Mathlib's `IsKolmogorovProcess.measurablePair`. |

## Conclusion and non-vacuity

- `integrable_norm_sub_pow_four` guarantees the Bochner integral in `integral_norm_sub_pow_four` is genuine (not the junk value $0$).
- `((t : ℝ) - s) ^ 2` uses real subtraction and equals $\lvert t - s \rvert^2$.
- `IsKolmogorovProcess B P 4 2 (n * (n + 2))` uses the lower Lebesgue integral `∫⁻` of `edist ^ 4` and holds globally for all $s, t \ge 0$ (stronger than on each $[0, T]$).
- All three statements hold cleanly for $n = 0$ and $s = t$.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Motion-Fourth-Moment.md` matches all three declarations and Øksendal (2.2.14) / p. 15 accurately.

## Verdict

Verdict: PASS.
