---
type: "theorem"
title: "The parameter lemma (Lemma 2.1)"
summary: "Every coupling exponent below the printed threshold is admissible."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["SubquadraticMFGParameters.Theorems.admissible_of_lt_threshold"]
challenge: "Challenges.Papers.GomesPimentelSanchezMorgado2015.ParameterLemma"
task: "GPSM15-PARAMETER-LEMMA"
sources: ["gomesTimeDependentMeanFieldGames2015"]
authored_by: ["claude"]
---

## Statement

Let $d>2$, $1<\gamma<2$ and $0<\alpha< T(\gamma,d)$, where $T$ is the [[GPSM15-Threshold|threshold]]. Then $\alpha$ is [[GPSM15-Admissible-Exponents|admissible]] for $(d,\gamma)$.

## Why it matters

Assumption A10 of the paper restricts the coupling exponent to the range this lemma provides, and the main theorem of the paper is proved under A10. The paper's own proof of the lemma is a computation in Mathematica, referred to a thesis.

## Proof idea

By hand, with explicit witnesses; the full argument is in `docs/drafts/2026-11-18-gpsm-lemma-2-1.md`, Sections 3 and 4.

Take $\lambda=0$. Then the system reduces to two unknowns, a ratio $\rho$ and $\sigma=1/a$, with conditions that are linear in $\sigma$ once $\rho$ is fixed. There are three cases.
- If $\alpha(d-2)<2$: $\upsilon=0$, so (49) and (50) are trivial.
- If $\alpha(d-2)\ge2$ and $\frac{c\,\alpha(d-2)}{2}<\rho_b$, with $c=\frac{2(\gamma-1)}{\gamma}$ and $\rho_b=\frac{2(2-\gamma)}{\gamma(4-\gamma)}$: take $\rho=\frac{c\,\alpha(d-2)}{2}$ and $\sigma=\frac{1}{d(\alpha+1)}$.
- Otherwise: the interval of admissible $\sigma$ is not empty exactly when a quadratic in $\rho$ is positive, and at $\rho=\rho_b$ that is the inequality $\alpha<T$. One Newton step from $\rho_b$ gives a ratio strictly below $\rho_b$ where it is still positive.

The printed threshold is exactly the boundary of this family with $\zeta=1$. The pitfall is that every condition is strict and the extremal choices lie on the boundary, so each choice has to be moved strictly inside.

## Fidelity

This is Lemma 2.1 of the paper (`techlemma`, `cpde_final.tex`, l. 516–522), with two differences beyond those of [[GPSM15-Admissible-Exponents]].

- **The range.** The paper asserts that some $\alpha_{\gamma,d}$ strictly greater than $T(\gamma,d)$ works for all $\alpha<\alpha_{\gamma,d}$. The statement here covers $\alpha<T(\gamma,d)$ only. The paper's stronger claim is true (admissible exponents exist at $T$ and slightly above; see Section 5 of the document above), but it is not formalized.
- **Hypotheses.** The paper states only $d>2$. The ranges $1<\gamma<2$ and $\alpha>0$ are its standing assumptions (A7 and A4), and are explicit here. A7 has the smaller range $1+\frac1{d+1}<\gamma<2$.

The proof here was written and formalized before the statement was reviewed, on the owner's instruction of 18 and 19 November 2026.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesPimentelSanchezMorgado2015.ParameterLemma`

**Lean:** `SubquadraticMFGParameters.Theorems.admissible_of_lt_threshold`, in `Papers.GomesPimentelSanchezMorgado2015.ParameterLemma`

```lean
SubquadraticMFGParameters.Theorems.admissible_of_lt_threshold {d γ α : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ)
  (hγ₂ : γ < 2) (hα : 0 < α) (h : α < SubquadraticMFGParameters.threshold d γ) :
  SubquadraticMFGParameters.Admissible d γ α
```

**Proof record:** [[GPSM15-Lemma-Parameters.proof]]

## Lean dependencies

- [[GPSM15-Admissible-Exponents]]
- [[GPSM15-Threshold]]
<!-- generated:end -->
