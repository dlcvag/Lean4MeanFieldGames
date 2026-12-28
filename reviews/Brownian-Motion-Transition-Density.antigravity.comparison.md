Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 2.2, printed p. 12:

- Transition density: $p(t, x, y) = (2\pi t)^{-n/2}\exp\bigl(-\lvert x - y \rvert^2 / (2t)\bigr)$ for $y \in \mathbb R^n$, $t > 0$, with the convention $p(0, x, y)\,dy = \delta_x(y)$.
- Normalization (before (2.2.2)): $\int_{\mathbb R^n} p(t, x, y)\,dy = 1$ for all $t \ge 0$.
- Single-time law ((2.2.2) with $k = 1$): $P^x(B_{t_1} \in F_1) = \int_{F_1} p(t_1, x, x_1)\,dx_1$ for every Borel set $F_1 \subseteq \mathbb R^n$.

## Declarations

`Challenges.AnalysisBase.Stochastic.BrownianMotionTransition` states:

1. `AnalysisBase.Stochastic.lintegral_transitionDensity`:
```lean
theorem lintegral_transitionDensity (n : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal (transitionDensity n t x y) = 1
```

2. `AnalysisBase.Stochastic.IsPreBrownianMotion.map_eval_eq_withDensity`:
```lean
theorem IsPreBrownianMotion.map_eval_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {t : ℝ≥0} (ht : 0 < t) :
    P.map (B t) = volume.withDensity fun y ↦ ENNReal.ofReal (transitionDensity n t x y)
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `lintegral_transitionDensity`: `(n : ℕ)` | source | Ambient dimension $n$ of $\mathbb R^n$. |
| `lintegral_transitionDensity`: `{t : ℝ}`, `ht : 0 < t` | source | Positive time $t > 0$ (the case $t = 0$ is the book's point-mass convention $\delta_x$, which has mass $1$ trivially and is not a Lebesgue density). |
| `lintegral_transitionDensity`: `(x : EuclideanSpace ℝ (Fin n))` | source | Base point $x \in \mathbb R^n$. |
| `map_eval_eq_withDensity`: `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Underlying measurable sample space $\Omega$. |
| `map_eval_eq_withDensity`: `{n : ℕ}` | source | Ambient dimension $n$. |
| `map_eval_eq_withDensity`: `{B}`, `{x}`, `{P}` | source | Process $B$, starting point $x$, measure $P^x$. |
| `map_eval_eq_withDensity`: `hB : IsPreBrownianMotion B x P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Coordinate definition of Brownian motion; ruling ST1 derives (2.2.2) from it. |
| `map_eval_eq_withDensity`: `{t : ℝ≥0}`, `ht : 0 < t` | source | Positive time $t > 0$ (at $t = 0$ the law is $\delta_x$, handled by `Brownian-Motion-Start`). |

## Conclusion and non-vacuity

- For $t > 0$, `transitionDensity n t x y` is strictly positive, so `∫⁻` of `ENNReal.ofReal` matches the Lebesgue integral over $\mathbb R^n$, and the equality `= 1` also establishes finiteness.
- In `map_eval_eq_withDensity`, `IsPreBrownianMotion` ensures `AEMeasurable (B t) P` (each coordinate `B t · i - x i` is a.e. measurable as a real pre-Brownian motion), so `P.map (B t)` is the genuine pushforward law (not the zero junk measure).
- Equality of measures `P.map (B t) = volume.withDensity ...` is equivalent to $P(B_t \in F) = \int_F p(t, x, y)\,dy$ for every Borel set $F \subseteq \mathbb R^n$, matching (2.2.2) for $k = 1$.
- Both statements work for $n = 0$ as well as all $n \ge 1$.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Motion-Transition-Density.md` accurately matches both declarations and clearly notes the $t = 0$ point-mass convention.

## Verdict

Verdict: PASS.
