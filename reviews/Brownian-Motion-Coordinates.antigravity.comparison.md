Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 2.2, (2.2.15), printed p. 15, Exercise 2.11, printed p. 18, and Definition 2.2.1, printed p. 12:

> If $B_t = (B_t^{(1)}, \dots, B_t^{(n)})$ is $n$-dimensional Brownian motion, then the 1-dimensional processes $\{B_t^{(j)}\}_{t \ge 0}$, $1 \le j \le n$ are independent, 1-dimensional Brownian motions. (2.2.15)

In Definition 2.2.1 (p. 12), Brownian motion starting at $x$ is defined by the finite-dimensional laws (2.2.2) with the convention $p(0, x, y)\,dy = \delta_x(y)$ (and $P^x(B_0 = x) = 1$).

## Declarations

`Challenges.AnalysisBase.Stochastic.BrownianMotionCoordinates` states:

1. `AnalysisBase.Stochastic.isPreBrownianMotion_of_measure_forall_mem_eq_lintegral`:
```lean
theorem isPreBrownianMotion_of_measure_forall_mem_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ᵐ ω ∂P, B 0 ω = x)
    (hB : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), StrictMono t → t 0 = 0 →
      ∀ F : Fin k → Set (EuclideanSpace ℝ (Fin n)), (∀ j, MeasurableSet (F j)) →
        P {ω | ∀ j, B (t j.succ) ω ∈ F j} =
          ∫⁻ y in Set.univ.pi F, ∏ j : Fin k, ENNReal.ofReal (transitionDensity n
            (t j.succ - t j.castSucc : ℝ)
            ((Fin.cons x y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) j.castSucc) (y j))) :
    IsPreBrownianMotion B x P
```

2. `AnalysisBase.Stochastic.isBrownianMotion_of_measure_forall_mem_eq_lintegral`: same hypotheses plus `(hBc : ∀ᵐ ω ∂P, Continuous (B · ω))`, concluding `IsBrownianMotion B x P`.

3. `AnalysisBase.Stochastic.isPreBrownianMotion_iff_measure_forall_mem_eq_lintegral`: equivalence `IsPreBrownianMotion B x P ↔ (∀ᵐ ω ∂P, B 0 ω = x) ∧ hB` under `(hBm : ∀ t, Measurable (B t))`.

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Underlying measurable sample space $\Omega$. |
| `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb R^n$. |
| `{B}`, `{x}`, `{P}` | source | Process $B$, starting point $x \in \mathbb R^n$, measure $P^x$ (probability measure follows from `hB`). |
| `hBm : ∀ t, Measurable (B t)` | standing | Øksendal p. 9 and Definition 2.1.4 (p. 10) define stochastic processes as families of measurable random variables. |
| `hB0 : ∀ᵐ ω ∂P, B 0 ω = x` | source | Definition 2.2.1's $P^x(B_0 = x) = 1$, needed separately because the strict-time density formula omits $t_1 = 0$. |
| `hB` | source | Finite-dimensional laws (2.2.2) at strict times $0 = t_0 < t_1 < \cdots < t_k$, matching `Brownian-Motion-Finite-Dimensional-Laws` (weaker than also requiring ties, which follow from the strict case). |
| `hBc : ∀ᵐ ω ∂P, Continuous (B · ω)` (in part 2) | source | Almost-sure path continuity (the continuous version assumed from p. 15 on). |

## Conclusion and non-vacuity

- Together with `Brownian-Motion-Finite-Dimensional-Laws` and `Brownian-Motion-Start`, these theorems establish the exact equivalence between Øksendal's (2.2.2) definition and the library's coordinate definition ST1 (`docs/SPEC_CHANGES.md`, 16 December 2026; `docs/STOCHASTIC_PLAN.md`, ST1).
- `hB` guarantees `IsProbabilityMeasure P` (from the $k = 0$ case) and all positive-time marginals; `hB0` fixes the value at $t = 0$.
- Real subtraction and `Fin.cons x y` ensure all arguments to `transitionDensity` have strictly positive time arguments, avoiding junk values.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Motion-Coordinates.md` matches all three declarations and clearly explains the separation of `hB0`, the strict-time form of `hB`, and the equivalence with ST1.

## Verdict

Verdict: PASS.
