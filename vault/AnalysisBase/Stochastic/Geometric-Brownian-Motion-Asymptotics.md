---
type: "theorem"
title: "Long-time behaviour of geometric Brownian motion"
summary: "For a real Brownian motion B and N_t = N_0 exp((r - α²/2)t + αB_t): N_t → ∞ a.s. if r > α²/2 and N_0 > 0; N_t → 0 a.s. if r < α²/2; and if r = α²/2, α ≠ 0 and N_0 > 0, N_t is above every C and below every c > 0 at arbitrarily large times, a.s. (Øksendal, Example 5.1.1 (i)–(iii))."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "iterated-logarithm", "oksendal"]
aliases: ["Oksendal Example 5.1.1 (i)-(iii)", "asymptotics of geometric Brownian motion", "population growth model, long-time behaviour"]
lean: ["AnalysisBase.Stochastic.tendsto_geometricBrownian_atTop", "AnalysisBase.Stochastic.tendsto_geometricBrownian_zero", "AnalysisBase.Stochastic.frequently_geometricBrownian_ge_and_le"]
challenge: "Challenges.AnalysisBase.Stochastic.GeometricBrownianMotionAsymptotics"
task: "OKSENDAL-GEOMETRIC-BROWNIAN-MOTION-ASYMPTOTICS"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be a real Brownian motion started at $0$ (the finite-dimensional laws of Brownian motion, and almost surely continuous paths), with each $B_t$ measurable, let $r,\alpha\in\mathbb R$, let $N_0$ be a real random variable, and let
$$N_t=N_0\exp\big((r-\tfrac12\alpha^2)t+\alpha B_t\big)\qquad(t\ge0),\qquad(5.1.5)$$
the solution of the population growth equation $dN_t=rN_t\,dt+\alpha N_t\,dB_t$ of [[Geometric-Brownian-Motion]].

1. If $r>\frac12\alpha^2$ and $N_0>0$ almost surely, then $N_t\to\infty$ as $t\to\infty$, almost surely.
2. If $r<\frac12\alpha^2$, then $N_t\to0$ as $t\to\infty$, almost surely.
3. If $r=\frac12\alpha^2$, $\alpha\ne0$ and $N_0>0$ almost surely, then almost surely, for every $C\in\mathbb R$ and every $c>0$, there are arbitrarily large times $t$ with $N_t\ge C$, and arbitrarily large times $t$ with $N_t\le c$.

## Why it matters

The three cases show how the noise changes the long-time behaviour of the population model: the deterministic model $dN_t=rN_t\,dt$ grows exactly when $r>0$, while the Itô solution grows only when $r>\frac12\alpha^2$, and dies out when $0<r<\frac12\alpha^2$. Øksendal contrasts this with the Stratonovich solution, which grows exactly when $r>0$.

## Proof idea

The book derives the three cases from the explicit formula (5.1.5) and the law of the iterated logarithm ([[Iterated-Logarithm]]), and gives no further detail. Write $h(t)=\sqrt{2t\log\log t}$.

1. The upper half of the law, for $B$ and for $-B$, which is again a Brownian motion, gives almost surely $|B_t|\le2h(t)$ for all large $t$. Since $h(t)/t\to0$, $B_t/t\to0$, so the exponent $(r-\frac12\alpha^2)t+\alpha B_t=t\big(r-\frac12\alpha^2+\alpha B_t/t\big)$ tends to $+\infty$ in case 1 and to $-\infty$ in case 2.
2. In case 3, $N_t=N_0e^{\alpha B_t}$. The lower half of the law, for $B$ and for $-B$, gives almost surely $B_t\ge\frac12h(t)$ for arbitrarily large $t$, and $B_t\le-\frac12h(t)$ for arbitrarily large $t$. Since $h(t)\to\infty$ and $\alpha\ne0$, $\alpha B_t$ takes arbitrarily large and arbitrarily negative values at arbitrarily large times.

## Fidelity

Øksendal (6th edition), Example 5.1.1, printed pp. 67–68: as $t\to\infty$, the Itô solution $N_t$ almost surely (i) tends to $\infty$ if $r>\frac12\alpha^2$, (ii) tends to $0$ if $r<\frac12\alpha^2$, and (iii) takes arbitrarily large and arbitrarily small values if $r=\frac12\alpha^2$. The book deduces this from the formula (5.1.5) for $N_t$ and the law of the iterated logarithm (Theorem 5.1.2). Differences, all deliberate:

- *The process.* The statements are about the formula (5.1.5), as the book's sentence says. That (5.1.5) solves the equation, and that it is the only solution, are [[Geometric-Brownian-Motion]].
- *The initial value.* The book says "$N_0$ given", and Problem 1 of Chapter 1 (p. 1), to which the example returns, makes $N_0$ a constant, the size of the population at time $0$. Statements 1 and 3 assume $N_0>0$ almost surely, as for a population: with $N_0=0$ the process is $0$, and with $N_0<0$ it tends to $-\infty$ in case 1. The book's derivation of (5.1.5) through $\ln N_t$ also takes $N_t>0$. Statement 2 needs no sign. $N_0$ may be random, and need not be measurable or independent of $B$, since everything is path by path.
- *Fluctuation.* "Fluctuate between arbitrary large and arbitrary small values" is read for a positive process: values above every $C$ and values in $(0,c]$ for every $c>0$, at arbitrarily large times, that is $\limsup_{t\to\infty}N_t=\infty$ and $\liminf_{t\to\infty}N_t=0$.
- *$\alpha\ne0$ in statement 3.* Read literally, (iii) is false for $\alpha=0$: then $r=0$ and $N_t=N_0$ for all $t$, which does not fluctuate. Statement 3 assumes $\alpha\ne0$. This is row 3 of the misprint list `paper_registry/misprints/Oksendal2003.md`, and the finding `OKS-GBM-FLUCTUATION-NOISE` of the record.
- *The Brownian motion* is Mathlib's real Brownian motion started at $0$, with each $B_t$ measurable, as in [[Iterated-Logarithm]], rather than the Brownian motion for a filtration of [[Geometric-Brownian-Motion]]: the statements are about the paths of $B$ only.
- The Stratonovich solution (5.1.6) and the book's remark on its behaviour are not formalized, since the project has no Stratonovich integral.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.GeometricBrownianMotionAsymptotics`

**Lean:** `AnalysisBase.Stochastic.tendsto_geometricBrownian_atTop`, in `AnalysisBase.Stochastic.GeometricBrownianMotionAsymptotics`

```lean
AnalysisBase.Stochastic.tendsto_geometricBrownian_atTop.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω} {B : NNReal → Ω → ℝ}
  (hB : ProbabilityTheory.IsBrownianReal B P) (hBm : ∀ (t : NNReal), Measurable (B t)) {r α : ℝ}
  (hr : α ^ 2 / 2 < r) {N₀ : Ω → ℝ} (hN₀ : ∀ᵐ (ω : Ω) ∂P, 0 < N₀ ω) {N : NNReal → Ω → ℝ}
  (hN : ∀ (t : NNReal) (ω : Ω), N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * ↑t + α * B t ω)) :
  ∀ᵐ (ω : Ω) ∂P, Filter.Tendsto (fun t => N t ω) Filter.atTop Filter.atTop
```

**Proof record:** [[Geometric-Brownian-Motion-Asymptotics.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
