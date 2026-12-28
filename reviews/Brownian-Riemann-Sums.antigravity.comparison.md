Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 3.1, Example 3.1.1, printed pp. 23–24, using (3.1.8) with $S = 0$ and $t_k = \min(k \cdot 2^{-n}, T)$:

- $\varphi_1(t, \omega) = \sum_{j \ge 0} B_{j \cdot 2^{-n}}(\omega) \mathcal X_{[j \cdot 2^{-n}, (j+1)2^{-n})}(t)$ gives $E\bigl[\int_0^T \varphi_1\,dB_t\bigr] = 0$;
- $\varphi_2(t, \omega) = \sum_{j \ge 0} B_{(j+1)2^{-n}}(\omega) \mathcal X_{[j \cdot 2^{-n}, (j+1)2^{-n})}(t)$ gives $E\bigl[\int_0^T \varphi_2\,dB_t\bigr] = T$.

## Declarations

`Challenges.AnalysisBase.Stochastic.BrownianRiemannSums` states:

1. `AnalysisBase.Stochastic.integral_sum_left_mul_inc_dyadic`:
```lean
theorem integral_sum_left_mul_inc_dyadic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n N : ℕ) :
    ∫ ω, ∑ j ∈ Finset.range N, B ((j : ℝ≥0) / 2 ^ n) ω *
        (B (min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) T) ω - B (min ((j : ℝ≥0) / 2 ^ n) T) ω) ∂P = 0
```

2. `AnalysisBase.Stochastic.integral_sum_right_mul_inc_dyadic`:
```lean
theorem integral_sum_right_mul_inc_dyadic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n N : ℕ)
    (hN : T ≤ (N : ℝ≥0) / 2 ^ n) :
    ∫ ω, ∑ j ∈ Finset.range N, B (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω *
        (B (min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) T) ω - B (min ((j : ℝ≥0) / 2 ^ n) T) ω) ∂P =
      (T : ℝ)
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `{mΩ : MeasurableSpace Ω}` | source | Underlying measurable sample space $(\Omega, \mathcal F)$. |
| `{B : ℝ≥0 → Ω → ℝ}`, `{P : Measure Ω}` | source | Real Brownian motion started at $0$ and probability measure $P = P^0$. |
| `hB : IsPreBrownianReal B P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Mathlib's real pre-Brownian motion started at $0$; only finite-dimensional laws are used, covering Brownian motion. |
| `(T : ℝ≥0)`, `(n N : ℕ)` | source | Endpoint $T \ge 0$, dyadic level $n$, and truncation $N$ of the sum over $j \ge 0$ (terms vanish once $j 2^{-n} \ge T$). |
| `hN : T ≤ (N : ℝ≥0) / 2 ^ n` (part 2) | source | Ensures the finite sum includes all nonzero terms on $[0, T]$. |

## Conclusion and non-vacuity

- Each summand is a product of two $L^2(P)$ Gaussian variables, hence genuinely integrable; the zero Bochner integral in part 1 is non-vacuous.
- Coefficients $B_{j2^{-n}}$ and $B_{(j+1)2^{-n}}$ match (3.1.8) for $\varphi_1$ and $\varphi_2$ exactly and yield the exact same means $0$ and $T$.
- `T = 0` and `n = 0` hold cleanly.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Riemann-Sums.md` matches both declarations and clearly notes the finite sum truncation and the difference between $B_{j2^{-n}}$ and $B_{t_j}$ on cut intervals.

## Verdict

Verdict: PASS.
