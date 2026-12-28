Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 3.2, Theorem 3.2.4 (Doob's martingale inequality), printed p. 31:

> If $M_t$ is a martingale such that $t \to M_t(\omega)$ is continuous a.s., then for all $p \ge 1$, $T \ge 0$ and all $\lambda > 0$,
> $$P\Bigl[\sup_{0 \le t \le T} \lvert M_t \rvert \ge \lambda\Bigr] \le \frac{1}{\lambda^p} \cdot E[\lvert M_T \rvert^p].$$

## Declaration

`Challenges.AnalysisBase.Stochastic.DoobMaximal` states:

```lean
theorem doob_maximal_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) {p : ℝ} (hp : 1 ≤ p) (T : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖M t ω‖ₑ} ≤
      ENNReal.ofReal (1 / ε ^ p) * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `{mΩ : MeasurableSpace Ω}`, `{n : ℕ}`, `{M}`, `{ℱ}`, `{P}`, `[IsProbabilityMeasure P]` | source | Probability space, filtration, dimension $n$, and $\mathbb R^n$-valued process $M$. |
| `hM : Martingale M ℱ P` | source | Mathlib's `Martingale`, matching Definition 3.2.2 (i)–(iii) (implies integrability). |
| `hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω` | source | Almost-sure path continuity. |
| `{p : ℝ}`, `hp : 1 ≤ p`, `(T : ℝ≥0)`, `{ε : ℝ}`, `hε : 0 < ε` | source | Parameters $p \ge 1$, $T \ge 0$, and $\lambda > 0$ (renamed `ε` since `λ` is a Lean keyword). |

## Conclusion and non-vacuity

- Both the supremum $\sup_{0 \le t \le T} \lvert M_t \rvert$ and the expectation $E[\lvert M_T \rvert^p]$ are taken in `ℝ≥0∞` (via `‖·‖ₑ` and `∫⁻`), avoiding Bochner junk values and handling the case $E[\lvert M_T \rvert^p] = \infty$ without an extra $L^p$ hypothesis.
- On the a.s. continuous event, the supremum over `[0, T]` agrees with the supremum over a countable dense subset, so the outer measure `P` coincides with the probability of the measurable event.
- Works cleanly for `T = 0` and `n = 0`.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Doob-Maximal-Inequality.md` matches the declaration and Øksendal Theorem 3.2.4 accurately.

## Verdict

Verdict: PASS.
