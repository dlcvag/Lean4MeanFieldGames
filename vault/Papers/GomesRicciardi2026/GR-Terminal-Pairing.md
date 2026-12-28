---
type: "definition"
title: "The pairing of the terminal density with the terminal cost"
summary: " < m(T), u_T> as the paper's formula: the integral of w . grad u_T plus the integrals of u_T against m_0 and j."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.terminalPairing", "GomesRicciardiChallenge.gradField"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

For a [[GR-Box-And-Cylinder|box and cylinder]], data $m_0$, $j$, $u_T$ and a vector field $w$ on space-time, the **terminal pairing** is
$$\langle m(T),u_T\rangle=\iint_{Q_T}w\cdot\nabla u_T\,dx\,dt+\int_\Omega u_T\,m_0\,dx+\int_0^T\!\!\int_{\partial\Omega}j\,u_T\,d\sigma\,dt,$$
with the [[GR-Box-Measures|lateral measure]] in the last integral, and $\nabla u_T(x)$ the vector of partial derivatives $Du_T(x)(e_i)$.

## Why it matters

It is the term $\int_\Omega m(T,x)\,u_T(x)\,dx$ of the energy equality in a [[GR-Weak-Solution|weak solution]], with $w=-mH_p(x,\nabla u)$.

## Fidelity

The paper defines the distribution $m(T)$ through a normal-trace theorem (`pro33`, `generalformula`, l. 974–996), and writes the pairing as $\int m(T)u_T$ (l. 815). Evaluating its formula `defmt` (l. 994) at $\varphi=u_T$ and using the transport equation gives the right side above, which is what Remark `remark35` records (l. 1080). The challenge takes the formula as the definition (`docs/drafts/GomesRicciardi2026/DESIGN.md`, question 6). It is weaker than the paper's in that the pairing is continuous only in the Lipschitz norm of the test, and the proofs show more than the paper states: for almost every $t$ the pairing at time $t$ is $\int m(t,x)\varphi(x)\,dx$. The owner decided this on 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 4).

$\nabla u_T$ is evaluated only on the open box, where $u_T$, being $C^1$ on the closed box, is differentiable. In the lateral integral, $u_T$ is evaluated on $\partial\Omega$, where it is continuous.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.terminalPairing`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.terminalPairing {N : ℕ} (a b : GomesRicciardiChallenge.Point N) (T : ℝ)
  (m0 : GomesRicciardiChallenge.Point N → ℝ) (j : GomesRicciardiChallenge.SpaceTime N → ℝ)
  (uT : GomesRicciardiChallenge.Point N → ℝ)
  (w : GomesRicciardiChallenge.SpaceTime N → GomesRicciardiChallenge.Point N) : ℝ
```

## Lean dependencies

- [[GR-Box-And-Cylinder]]
<!-- generated:end -->
