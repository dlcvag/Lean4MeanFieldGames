Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 2.2, (2.2.8), printed p. 13:

> Hence $E^x[B_t] = x$ for all $t \ge 0$. (2.2.8)

## Declarations

`Challenges.AnalysisBase.Stochastic.BrownianMotionMoments` states:

1. `AnalysisBase.Stochastic.IsPreBrownianMotion.memLp_eval`:
```lean
theorem IsPreBrownianMotion.memLp_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (B t) p P
```

2. `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_eval`:
```lean
theorem IsPreBrownianMotion.integrable_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0) :
    Integrable (B t) P
```

3. `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_eval`:
```lean
theorem IsPreBrownianMotion.integral_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0) :
    ∫ ω, B t ω ∂P = x
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Underlying measurable sample space $\Omega$. |
| `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb R^n$. |
| `{B}`, `{x}`, `{P}` | source | Process $B$, starting point $x \in \mathbb R^n$, measure $P^x$. |
| `hB : IsPreBrownianMotion B x P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Coordinate definition of pre-Brownian motion; only laws are used, covering Brownian motion. |
| `t : ℝ≥0` | source | Any time $t \ge 0$. |
| `{p : ℝ≥0∞}`, `hp : p ≠ ∞` (in `memLp_eval`) | source | Exponent for the auxiliary finite-moment lemma; $p = \infty$ is mathematically excluded because $B_1 \sim N(0, 1)$ is unbounded (proved in the note's Fidelity section). |

## Conclusion and non-vacuity

- `integrable_eval` explicitly guarantees that `B t` is Bochner integrable, so `integral_eval` is not the Bochner junk value $0$.
- `memLp_eval` holds for every finite $p \in [0, \infty)$, and the exclusion of $p = \infty$ is genuine and explicitly disclosed.
- Both `t = 0` and `n = 0` hold cleanly.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Motion-Mean.md` matches all three declarations and explicitly discloses the $p \ne \infty$ proof for `memLp_eval`.

## Verdict

Verdict: PASS.
