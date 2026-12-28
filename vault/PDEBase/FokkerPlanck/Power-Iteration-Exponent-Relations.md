---
type: "theorem"
title: "Exponent relations of the Fokker–Planck power iteration"
summary: "For d > 2, θ > 1 and 1 < q < d/(d-2), the interpolation exponent κ of GPV (4.23) is characterized by 1/(qβ_{n+1}) = κ/β_n + 2(1-κ)/(2*β_{n+1}), lies in (0, 1), and the exponents p, r of (4.26) satisfy p > d/2, r > 1 and 1/r + (1 - κ) = 1."
tags: ["analysis", "fokker-planck", "lp-spaces"]
aliases: []
lean: ["PDEBase.FokkerPlanck.powerIteration_kappa_eq", "PDEBase.FokkerPlanck.powerIteration_kappa_bounds", "PDEBase.FokkerPlanck.powerIteration_exponents_valid"]
challenge: "Challenges.PDEBase.FokkerPlanck.PowerIteration"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ with $d > 2$, $2^* = \frac{2d}{d-2}$, $\theta > 1$, and put
$$
\kappa_{\theta, q} = \frac{d + 2q - dq}{q\,((\theta - 1)d + 2)}.
$$

1. (Formula (4.23).) If $q > 1$, $\beta_n > 0$ and $\beta_{n+1} = \theta\beta_n$, then for every real $\kappa$
$$
\frac{1}{q\beta_{n+1}} = \frac{\kappa}{\beta_n} + \frac{2(1 - \kappa)}{2^*\beta_{n+1}} \iff \kappa = \kappa_{\theta, q}.
$$
2. If $1 < q < \frac{d}{d-2}$ and $\kappa = \kappa_{\theta, q}$, then $0 < \kappa < 1$.
3. If moreover $p, r$ satisfy (4.26), $\frac1p + \frac1q = 1$ and $r\kappa = 1$, then $p > 1$, $p > \frac d2$, $r > 1$, $\frac{1}{1 - \kappa} > 1$ and $\frac1r + (1 - \kappa) = 1$.

## Why it matters

These are the exponent bookkeeping of the polynomial $L^p$ iteration for the Fokker–Planck equation: $\kappa$ is the Hölder interpolation weight in [[Fokker-Planck-Power-Interpolation]], and $p, r$ are the exponents of the drift norm in GPV Proposition 4.15. Item 3 says that the drift is measured in $L^p$ with $p > d/2$, the natural threshold for this iteration.

## Proof idea

Item 1: multiply the identity by $q\beta_{n+1} = q\theta\beta_n$ and solve the resulting linear equation for $\kappa$. Item 2: the numerator $d + 2q - dq = d - q(d - 2)$ is positive because $q < \frac{d}{d-2}$, the denominator is positive because $\theta > 1$, and $\kappa < 1$ reduces to $d + 2q - dq < q(\theta - 1)d + 2q$, i.e. $d(1 - q) < q(\theta - 1)d$, true since $q > 1$. Item 3: $p = \frac{q}{q - 1} > 1$, and $p > \frac d2$ is equivalent to $q < \frac{d}{d-2}$; $r = 1/\kappa > 1$ by item 2; the last two claims are algebra.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.4.2, (4.21)–(4.23) and (4.26), printed pp. 42.
2. Differences from the source: the book chooses "$0 \le \kappa \le 1$" with the interpolation identity and then gives formula (4.23); the Lean proves the equivalence of the identity with (4.23) (item 1) and that $\kappa$ is strictly between $0$ and $1$ under (4.22) (item 2). Item 3 makes explicit the facts about $p$, $r$ and $\frac{1}{1-\kappa}$ (the book's $r'$, with $r'(1 - \kappa) = 1$) that the proof of Proposition 4.15 uses. The book writes $\beta_{n+1} = \theta\beta_n$ with $\beta_0 > 1$; item 1 needs only $\beta_n > 0$.
3. Vacuity check: every division is by a quantity the hypotheses make nonzero ($q$, $\beta_n$, $\beta_{n+1} = \theta\beta_n > 0$, $d - 2 > 0$, $(\theta - 1)d + 2 > 0$; in item 3, $1 - \kappa > 0$ by item 2). The hypotheses are satisfiable, for example $d = 3$, $\theta = 2$, $q = 2$: then $\kappa = \frac{1}{10}$, $p = 2$, $r = 10$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.PowerIteration`

**Lean:** `PDEBase.FokkerPlanck.powerIteration_kappa_eq`, in `PDEBase.FokkerPlanck.PowerIteration`

```lean
PDEBase.FokkerPlanck.powerIteration_kappa_eq {d : ℕ} {θ q βn βnext κ : ℝ} (hd : 2 < ↑d) (hθ : 1 < θ)
  (hq : 1 < q) (hβn : 0 < βn) (hβnext : βnext = θ * βn) :
  1 / (q * βnext) = κ / βn + 2 * (1 - κ) / (2 * ↑d / (↑d - 2) * βnext) ↔
    κ = (↑d + 2 * q - ↑d * q) / (q * ((θ - 1) * ↑d + 2))
```

**Proof record:** [[Power-Iteration-Exponent-Relations.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
