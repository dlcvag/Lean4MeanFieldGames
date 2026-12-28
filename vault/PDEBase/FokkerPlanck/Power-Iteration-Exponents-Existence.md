---
type: "theorem"
title: "Admissible exponents for the Fokker–Planck power iteration exist"
summary: "For d > 2, p > d/2 and r > 2p/(2p - d) there are θ > 1 and q with 1 < q < d/(d-2) such that κ given by GPV (4.23) satisfies 1/p + 1/q = 1 and rκ = 1 (GPV Remark 4.16)."
tags: ["analysis", "fokker-planck", "lp-spaces"]
aliases: []
lean: ["PDEBase.FokkerPlanck.powerIteration_exponents_exist"]
challenge: "Challenges.PDEBase.FokkerPlanck.PowerIteration"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ with $d > 2$, $p > \frac d2$ and $r > \frac{2p}{2p - d}$. Then there are real numbers $\theta, q, \kappa$ with $\theta > 1$, $1 < q < \frac{d}{d-2}$,
$$
\kappa = \frac{d + 2q - dq}{q\,((\theta - 1)d + 2)}, \qquad \frac1p + \frac1q = 1, \qquad r\kappa = 1.
$$

## Why it matters

It shows that the hypotheses of GPV Proposition 4.15 can be met for every drift integrability $p > d/2$, with any exponent $r$ above the threshold $\frac{2p}{2p-d}$; see [[Power-Iteration-Exponent-Relations]].

## Proof idea

Take $q = \frac{p}{p - 1}$, the conjugate exponent; $p > \frac d2$ gives $1 < q < \frac{d}{d-2}$. Then solve $r\kappa = 1$ for $\theta$: $\theta = 1 + \frac{r(d + 2q - dq) - 2q}{qd}$. The condition $\theta > 1$ is $r(d + 2q - dq) > 2q$, and with $q = \frac{p}{p-1}$ this is $r > \frac{2p}{2p - d}$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.4.2, Remark 4.16, printed p. 43.
2. Differences from the source: the book says "there exists $\theta, q > 1$ such that (4.22), (4.23), and (4.26) hold simultaneously" and leaves the computation as elementary. The Lean also returns $\kappa$, defined by (4.23), and states (4.26) as $\frac1p + \frac1q = 1$, $r\kappa = 1$; the condition $r > 1$ of (4.26) follows from [[Power-Iteration-Exponent-Relations]].
3. Vacuity check: the divisions in the hypothesis and in (4.23) are by $2p - d > 0$, $d - 2 > 0$, $q > 0$ and $(\theta - 1)d + 2 > 0$. The hypotheses are satisfiable (for $d = 3$, $p = 2$ the threshold is $4$ and $r = 10$ works, with $q = 2$, $\theta = 2$, $\kappa = \frac{1}{10}$), and the conclusion is an existence statement with all constraints nontrivial.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.PowerIteration`

**Lean:** `PDEBase.FokkerPlanck.powerIteration_exponents_exist`, in `PDEBase.FokkerPlanck.PowerIteration`

```lean
PDEBase.FokkerPlanck.powerIteration_exponents_exist {d : ℕ} {p r : ℝ} (hd : 2 < ↑d)
  (hp : ↑d / 2 < p) (hr : 2 * p / (2 * p - ↑d) < r) :
  ∃ θ q κ,
    1 < θ ∧
      1 < q ∧
        q < ↑d / (↑d - 2) ∧
          κ = (↑d + 2 * q - ↑d * q) / (q * ((θ - 1) * ↑d + 2)) ∧ 1 / p + 1 / q = 1 ∧ r * κ = 1
```

**Proof record:** [[Power-Iteration-Exponents-Existence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
