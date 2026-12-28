Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 2.2, Definition 2.2.1, printed p. 12:

> Such a process is called (a version of) Brownian motion starting at $x$ (observe that $P^x(B_0 = x) = 1$).

where $P^x$ is a probability measure on $(\Omega, \mathcal F)$.

## Declarations

`Challenges.AnalysisBase.Stochastic.BrownianMotion` states:

1. `AnalysisBase.Stochastic.IsPreBrownianMotion.isProbabilityMeasure`:
```lean
theorem IsPreBrownianMotion.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) :
    IsProbabilityMeasure P
```

2. `AnalysisBase.Stochastic.IsPreBrownianMotion.ae_eq_start`:
```lean
theorem IsPreBrownianMotion.ae_eq_start {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) :
    ∀ᵐ ω ∂P, B 0 ω = x
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Underlying measurable sample space $\Omega$. |
| `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb R^n$. |
| `{B}`, `{x}`, `{P}` | source | Process $B$, starting point $x \in \mathbb R^n$, measure $P^x$. |
| `hB : IsPreBrownianMotion B x P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Coordinate definition of pre-Brownian motion; ruling ST1 adopts it and does not bundle `IsProbabilityMeasure P`, which is proved here. |

## Conclusion and non-vacuity

- `isProbabilityMeasure` establishes $P(\Omega) = 1$ (even for $n = 0$, from independence of the empty family).
- `ae_eq_start` expresses $P^x(B_0 = x) = 1$ cleanly for all $n \ge 0$.
- No junk values or hidden vacuity arise.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Motion-Start.md` matches both declarations and Øksendal Definition 2.2.1 accurately.

## Verdict

Verdict: PASS.
