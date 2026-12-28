---
type: "theorem"
title: "The parameter lemma (Lemma 7.2)"
summary: "Below the exponent of Assumption A10, the parameters of the Lipschitz estimate of the superquadratic paper can be chosen."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["SuperquadraticMFGParameters.Theorems.exists_parameters"]
challenge: "Challenges.Papers.GomesPimentelSanchezMorgado2016.ParameterLemma"
task: "GPSM16-PARAMETER-LEMMA"
sources: ["gomesTimedependentMeanfieldGames2016a"]
authored_by: ["claude"]
---

## Statement

Let $d > 2$, $0\le\mu < 1$ and $0 < \alpha < \dfrac{2}{d(1+\mu)-2}$ be real numbers. Then there are real numbers $\beta_0,\theta,\tilde\theta,\upsilon,\tilde\upsilon$ with
- $1\le\beta_0 < \dfrac{d(1+\mu)}{d(1+\mu)-2}$, $\theta > 1$, $\tilde\theta > 1$, $0\le\upsilon\le1$ and $0\le\tilde\upsilon\le1$;
- $p > d$ and $\tilde p > \dfrac d2$, where $p=\dfrac{\theta\beta_0}{(\theta+\upsilon-\theta\upsilon)\,\alpha}$ and $\tilde p=\dfrac{\tilde\theta\beta_0}{(\tilde\theta+\tilde\upsilon-\tilde\theta\tilde\upsilon)\,\alpha}$;
- $\dfrac{2(1+\mu)\alpha}{(1-\mu)\beta_0}\Big(\dfrac{r\upsilon}{\theta}+\dfrac{\tilde r\tilde\upsilon}{\tilde\theta}\Big) < 1$, where $r=\dfrac{d(\theta-1)+2}{2}$ and $\tilde r=\dfrac{d(\tilde\theta-1)+2}{2}$.

## Why it matters

It closes the Lipschitz estimate of the paper: Lemma 7.1 bounds $\|Du\|_\infty$ by a constant plus a power of itself, and the last inequality above says that the power is less than 1. The range of $\alpha$ is Assumption A10 of the paper.

## Proof idea

The paper's, with explicit choices. Put $M=1+\mu$ and $w=\alpha(dM-2)$, so $0 < w < 2$, and $\beta_0=\dfrac{dM\lambda}{dM-2}$ with $\lambda < 1$. It is enough to find $\theta,\tilde\theta > 1$ and $\upsilon,\tilde\upsilon$ with
- (I) $(\theta+\upsilon-\theta\upsilon)\,w < M\theta$, and
- (II) $(\upsilon+\tilde\upsilon)\,w < 2-M$,

because every condition of the lemma is then a strict lower bound on $\lambda$ that is less than 1, and $\lambda$ can be taken between the largest of them and 1. The step from (II) uses $d(\theta-1)+2\le d\theta$, which is where $d\ge2$ enters.

Three cases, with $\tilde\theta=2$ throughout:
- $w\le 2-M$: $\theta=2$, $\upsilon=\frac12$, $\tilde\upsilon=\frac14$.
- $2-M < w\le M$: $\theta=2$, $\upsilon=\dfrac{2-M}{2w}$, $\tilde\upsilon=\dfrac{2-M}{4w}$.
- $M < w < 2$: $\upsilon=\dfrac{w+2-2M}{2w}$, $\theta=1+\dfrac{w+2-2M}{2-w}$, $\tilde\upsilon=\dfrac{2-w}{4w}$.

## Fidelity

This is Lemma 7.2 of the paper (`techlemma`, `super-April2015.tex`, l. 1304–1322). The formulas for $r$ and $p$ are its (7) and (8), from Theorem 2.1, written out in the statement. There are two differences.

- **$\alpha > 0$ is a hypothesis.** The paper's lemma states only the upper bound on $\alpha$. Positivity is its assumption on the coupling $g(m)=m^\alpha$, and the lemma is false without it: for $\alpha < 0$ the number $p$ is negative, and for $\alpha=0$ it is undefined (Lean's value is $0$).
- **The dimension is a real number.**

The paper's (8) also asks $p > 1$; this follows from $p > d$. The paper's proof says "for $\lambda$ sufficiently close to 1" and, in its three cases, "choose" or "fix" the parameters in open ranges; the Lean proof makes one explicit choice in each case, listed above, and takes $\lambda$ by a strict-inequality argument. The proof in the paper has misprints that do not affect it: "$0 < \mu < 1$" for $0\le\mu < 1$, "$\nu$" for $\upsilon$ in Case II, and "$v$" for $\upsilon$ in Case I.

The proof here was formalized before the statement was reviewed, on the owner's instruction of 19 November 2026.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesPimentelSanchezMorgado2016.ParameterLemma`

**Lean:** `SuperquadraticMFGParameters.Theorems.exists_parameters`, in `Papers.GomesPimentelSanchezMorgado2016.ParameterLemma`

```lean
SuperquadraticMFGParameters.Theorems.exists_parameters {d μ α : ℝ} (hd : 2 < d) (hμ₀ : 0 ≤ μ)
  (hμ₁ : μ < 1) (hα₀ : 0 < α) (hα : α < 2 / (d * (1 + μ) - 2)) :
  ∃ β₀ θ θ' υ υ',
    1 ≤ β₀ ∧
      β₀ < d * (1 + μ) / (d * (1 + μ) - 2) ∧
        1 < θ ∧
          1 < θ' ∧
            0 ≤ υ ∧
              υ ≤ 1 ∧
                0 ≤ υ' ∧
                  υ' ≤ 1 ∧
                    d < θ * β₀ / (θ + υ - θ * υ) / α ∧
                      d / 2 < θ' * β₀ / (θ' + υ' - θ' * υ') / α ∧
                        2 * (1 + μ) * α / ((1 - μ) * β₀) *
                            ((d * (θ - 1) + 2) / 2 * υ / θ + (d * (θ' - 1) + 2) / 2 * υ' / θ') <
                          1
```

**Proof record:** [[GPSM16-Lemma-Parameters.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
