Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 2.2, printed pp. 12–15:

- Applying Kolmogorov's extension theorem (Theorem 2.1.5) to the transition-density measures (2.2.1) gives "a probability space $(\Omega, \mathcal F, P^x)$ and a stochastic process $\{B_t\}_{t \ge 0}$ on $\Omega$" with the finite-dimensional distributions (2.2.2), called Brownian motion starting at $x$ (Definition 2.2.1).
- Applying Kolmogorov's continuity theorem (Theorem 2.2.3) with the fourth-moment identity (2.2.14), $E^x[\lvert B_t - B_s \rvert^4] = n(n+2)\lvert t - s \rvert^2$, shows that "it has a continuous version. From now on we will assume that $B_t$ is such a continuous version."
- In Chapter 3, the Itô integral requires a filtration $(\mathcal F_t)_{t \ge 0}$ for which $B$ is a Brownian motion (Definition 3.1.2 and p. 14 after (2.2.11)).
- Ruling ST5 of `docs/STOCHASTIC_PLAN.md` (17 December 2026) requires proving the existence of Brownian motion before the chapter enters the book of results.

## Declarations

`Challenges.AnalysisBase.Stochastic.BrownianExistence` states three theorems:

1. `AnalysisBase.Stochastic.exists_isBrownianReal`:
```lean
theorem exists_isBrownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable (B t)) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsBrownianReal B P
```

2. `AnalysisBase.Stochastic.exists_isBrownianMotion`:
```lean
theorem exists_isBrownianMotion (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable (B t)) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsBrownianMotion B x P
```

3. `AnalysisBase.Stochastic.exists_isFilteredPreBrownianReal`:
```lean
theorem exists_isFilteredPreBrownianReal :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (ℱ : Filtration ℝ≥0 mΩ),
      IsProbabilityMeasure P ∧ Measurable (Function.uncurry B) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsFilteredPreBrownianReal B ℱ P
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `exists_isBrownianReal`: none | source | Unconditional existence of a real Brownian motion started at $0$ (case $n = 1$, $x = 0$ of Section 2.2). |
| `exists_isBrownianMotion`: `(n : ℕ)` | source | Ambient dimension $n$ of $\mathbb R^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `exists_isBrownianMotion`: `(x : EuclideanSpace ℝ (Fin n))` | source | Starting point $x \in \mathbb R^n$ of Definition 2.2.1. |
| `exists_isFilteredPreBrownianReal`: none | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST5) | Non-vacuity witness showing that the standing hypotheses of the Chapter 3 Itô integral theorems (joint measurability, continuous paths, `IsFilteredPreBrownianReal`) are jointly satisfiable. |

## Conclusion and non-vacuity

- All three statements are pure existence theorems constructing probability spaces in `Type` with genuine probability measures (`IsProbabilityMeasure P`), so none is vacuous.
- `IsBrownianMotion` follows the coordinate formulation of ruling ST1 (`docs/SPEC_CHANGES.md`, 16 December 2026; `docs/STOCHASTIC_PLAN.md`, ST1), whose equivalence with Øksendal's joint laws (2.2.2) is proved in `Brownian-Motion-Finite-Dimensional-Laws` and `Brownian-Motion-Coordinates`.
- Requiring every path `t ↦ B t ω` to be continuous is stronger than almost-sure path continuity, and `StronglyMeasurable (B t)` matches Øksendal's random-variable measurability convention (equivalent to `Measurable` in $\mathbb R$ and $\mathbb R^n$).
- `exists_isFilteredPreBrownianReal` uses the natural filtration (without null sets, which is explicitly disclosed in the note); it witnesses that `IsFilteredPreBrownianReal`, joint measurability, and path continuity hold simultaneously.
- No arbitrary junk values enter; the witnesses are valid for all $n \ge 0$ and all $x \in \mathbb R^n$.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Motion-Existence.md` matches all three declarations, accurately documents the countable Kolmogorov + dyadic chaining route versus the earlier Lévy–Ciesielski plan, and notes the natural filtration without null sets.

## Verdict

Verdict: PASS.
