---
type: "theorem"
title: "Lebesgue Differentiation Theorem"
summary: "For every locally integrable function f : ℝᵈ → ℝ (d ≥ 1), almost every point x is a Lebesgue point of f and the averages of f over closed balls shrinking to x converge to f(x)."
tags: ["lp-spaces", "measure-theory", "lebesgue-differentiation", "lebesgue-points"]
aliases: ["Lebesgue-Differentiation-Theorem", "Folland Theorem 3.18", "Folland Theorem 3.20", "Evans-Gariepy Theorem 1.33"]
lean: ["AnalysisBase.Lp.lebesgue_differentiation_theorem"]
challenge: "Challenges.AnalysisBase.Lp.MaximalFunction"
sources: ["FollandRealAnalysis", "evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 1$ and let $f : \mathbb{R}^d \to \mathbb{R}$ be locally integrable with respect to Lebesgue measure $\mu$ on $\mathbb{R}^d$. Then for $\mu$-almost every $x \in \mathbb{R}^d$:

1. the averages of $f$ over closed balls shrinking to $x$ converge to $f(x)$:
   $$\lim_{r \to 0^+} \frac{1}{\mu(\overline{B}(x, r))} \int_{\overline{B}(x, r)} f(y) \, d\mu(y) = f(x);$$
2. $x$ is a Lebesgue point of $f$:
   $$\lim_{r \to 0^+} \frac{1}{\mu(\overline{B}(x, r))} \int_{\overline{B}(x, r)} \|f(y) - f(x)\| \, d\mu(y) = 0.$$

## Why it matters

The Lebesgue differentiation theorem recovers a locally integrable function almost everywhere from its local averages and identifies almost every point as a Lebesgue point, which is fundamental for mollification, Sobolev traces, and geometric measure theory.

## Proof idea

Lebesgue measure on $\mathbb{R}^d$ is a uniformly locally doubling measure, so specializing Mathlib's doubling-measure differentiation theorems (`IsUnifLocDoublingMeasure.ae_tendsto_average` and `IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`) to centered closed balls $\overline{B}(x, r)$ as $r \to 0^+$ yields both conclusions immediately.

## Fidelity

- **Source:** G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed. (Wiley, 1999), Chapter 3, Section 3.4, Theorem 3.18 (convergence of the ball averages, printed p. 97) and Theorem 3.20 (almost every point is a Lebesgue point, printed p. 98); L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (CRC Press, 2015), Chapter 1, Section 1.7.1, Theorems 1.32 and 1.33, printed pp. 53 to 54 (Theorem 1.32, convergence of the averages, begins on p. 53 and ends on p. 54, and Theorem 1.33, convergence of the mean oscillation, is on p. 54).
- **Differences:** Combines both the average convergence and the Lebesgue-point property into a single statement on `EuclideanSpace ℝ (Fin d)` for real-valued locally integrable functions.
- **Vacuity check:** `LocallyIntegrable f volume` guarantees that `f` is integrable on every compact closed ball `closedBall x r`, so all set averages `⨍ y in closedBall x r, ...` are genuine and non-vacuous.

**Scope: a restricted case of the sources.** Folland's Theorem 3.21 (printed p. 98) goes further than the balls used here: the limit holds for every family $\{E_r\}$ that shrinks nicely to $x$ (Borel sets $E_r \subseteq B(r, x)$ with $\mu(E_r) \ge a \, \mu(B(r, x))$ for a fixed $a > 0$), at every Lebesgue point. This note states only the case $E_r = \overline{B}(x, r)$, with closed balls, real-valued $f$ and the exponent $1$.  Theorems 1.32 and 1.33 of Evans and Gariepy are stated for every Radon measure $\mu$ on $\mathbb{R}^n$, with Theorem 1.33 for every exponent $1\le p<\infty$. This note proves only the case of Lebesgue measure and $p=1$ (the combined conclusion is Theorem 1.32 together with Theorem 1.33 for $p=1$). It says nothing for a Radon measure such as $\delta_0$: for $f=1_{\{0\}}$ the source gives the conclusion at the point $0$, which carries all the mass of $\delta_0$, while a statement about Lebesgue measure discards $\{0\}$ as a null set. It is a restricted case in the sense of section 7 of `plan.md` and does not count as the sources' full result.

## References

- [@FollandRealAnalysis, Theorem 3.21, p. 98] restricted: Folland states the limit for every family $\{E_r\}$ that shrinks nicely to $x$ (Borel sets $E_r \subseteq B(r,x)$ with $m(E_r) \ge a\, m(B(r,x))$), at every point of the Lebesgue set, and for complex-valued $f \in L^1_{loc}$ on $\mathbb{R}^n$. Ours is the case of closed balls, real-valued $f$, and combines Theorems 3.18 (averages, p. 97) and 3.20 (Lebesgue points, p. 98): the two conclusions are the statement for $E_r$ a ball and equation (3.19). Folland's $B(r,x)$ is the open ball, and ours the closed ball, which differs only by a null set but is not literally covered. Anchor: "The Lebesgue Differentiation Theorem".
- [@evansgariepy2015, Theorem 1.32, p. 53, and Theorem 1.33, p. 54] restricted: both are stated for every Radon measure $\mu$ on $\mathbb{R}^n$ (Theorem 1.33 for every exponent $1 \le p < \infty$), and ours is Lebesgue measure and the exponent $p = 1$. Ours is real-valued and states the two conclusions together. Anchor: "Lebesgue points for Radon measures".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MaximalFunction`

**Lean:** `AnalysisBase.Lp.lebesgue_differentiation_theorem`, in `AnalysisBase.Lp.MaximalFunction`

```lean
AnalysisBase.Lp.lebesgue_differentiation_theorem {d : ℕ} [NeZero d]
  {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MeasureTheory.LocallyIntegrable f MeasureTheory.volume) :
  ∀ᵐ (x : EuclideanSpace ℝ (Fin d)),
    Filter.Tendsto (fun r => ⨍ (y : EuclideanSpace ℝ (Fin d)) in Metric.closedBall x r, f y)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) ∧
      Filter.Tendsto
        (fun r => ⨍ (y : EuclideanSpace ℝ (Fin d)) in Metric.closedBall x r, ‖f y - f x‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

**Proof record:** [[Lebesgue-Differentiation-Theorem.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
