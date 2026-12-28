---
type: "definition"
title: "The mean-field game operator under power growth"
summary: "On the cone of nonnegative densities, the continuous functional of a test pair given by the stationary mean-field game's weak formulation; zero off the cone."
tags: ["mfg", "power-growth", "variational-inequality", "monotone-operators"]
aliases: []
lean: ["MFG.Weak.PowerGrowth.A"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $(H, D_pH)$ satisfy [[Power-Growth-Monotone-Hypothesis|regularity and monotonicity]] and carry a [[Power-Growth-Hypothesis|simple power-growth structure]] with exponents $\alpha$, $\beta$, and let $V : \mathbb{R}^d \to \mathbb{R}$ be in $L^{\bar\beta'}$ of the unit cube $Q = [0,1)^d$, with $\bar\beta' = (\beta+1)/\beta$ ([[Power-Growth-Exponents]], [[Power-Growth-Coordinate-Setting]]). Let $X$ and $K$ be as in [[Power-Growth-Product-Space]], built on the [[Torus-Measure]] and the [[Torus-Sobolev-Space]]. The mean-field game operator $A : X \to X^*$ is defined as follows. For $w \in K$, $A(w)$ is the continuous linear functional on $X$ with
$$
\langle A(w), z \rangle = \int_Q \Bigl(\bigl(-u - H^{\mathrm{fin}}(x, Du, m) + V\bigr)\,\eta + F(x, Du, m) \cdot Dv + (m - 1)\,v\Bigr)\,dx
$$
for every $z \in X$, where $m$, $u$, $Du$ are the representatives of $w$, and $\eta$, $v$, $Dv$ those of $z$, on coordinate space, and $H^{\mathrm{fin}}$ and $F$ are the [[Power-Growth-Boundary-Extensions|extensions]] of $H$ and $m D_pH$ to zero density. For $w \notin K$, $A(w) = 0$.

The integral is finite for every $z$ and is a continuous linear function of $z$; a functional is determined by its values, so this defines $A(w)$ uniquely.

## Why it matters

It encodes the stationary mean-field game $-u - H(x, Du, m) + V = 0$, $-\operatorname{div}(m D_pH(x, Du, m)) + m - 1 = 0$ on the torus: a pair $w \in K$ with $\langle A(w), v - w \rangle \ge 0$ for all $v \in K$ is a solution of the variational inequality that the existence theory produces. It is monotone on $K$ under the monotonicity hypothesis, and with the [[Power-Growth-Value-Regularizer|value regularizer]] it becomes coercive.

## Behaviour

`MFG.Weak.PowerGrowth.A_apply` is the formula above on $K$, and `A_of_not_mem` the value $0$ off $K$; `isMonotoneOperator_A` proves monotonicity on $K$. All are in `MFG.Weak.PowerGrowthOperator`. That the formula defines a continuous functional is `exists_operator_functional` in `MFG.Weak.PowerGrowthPairing`, which uses all the hypotheses; `integrable_operator_integrand` shows that the integrand is integrable, so the integral is never Lean's value $0$ for a nonintegrable function.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), the operator of equation `defAepsi` with $\varepsilon = 0$ (lines 916–930 of the revised source), defined on $\mathcal{K}$ for $(m, u) \in \mathcal{K}$ and $(\eta, \nu) \in L^{\bar\beta} \times W^{1,\bar\gamma}$.
- The paper's $A$ is defined on $\mathcal{K}$ only; here it is a total map, zero off $K$. Solutions and monotonicity only involve points of $K$.
- At $m = 0$ the paper uses its extensions $H(x, p, 0)$ and $m D_pH$ of (H2) and (H3); here they are $H^{\mathrm{fin}}$ and $F$, which agree with them for almost every $x$ under these hypotheses.
- The integral over $\mathbb{T}^d$ is written as an integral of representatives over $Q$. The potential $V$ is a function on $\mathbb{R}^d$ in $L^{\bar\beta'}(Q)$; periodicity of $V$ is not assumed, and only its values on $Q$ enter.
- The definition is in `MFG.Spec.Weak.PowerGrowthOperator`. It selects the functional with `Classical.choose`, which is harmless since the functional is unique.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Weak.PowerGrowth.A`, in `MFG.Spec.Weak.PowerGrowthOperator`

```lean
MFG.Weak.PowerGrowth.A {d : ℕ}
  {H : MFG.Systems.PowerGrowth.Point d → MFG.Systems.PowerGrowth.Point d → ℝ → ℝ}
  {DpH :
    MFG.Systems.PowerGrowth.Point d →
      MFG.Systems.PowerGrowth.Point d → ℝ → MFG.Systems.PowerGrowth.Point d}
  {V : MFG.Systems.PowerGrowth.Field d} (hmon : MFG.Systems.PowerGrowth.HypothesisMonotone H DpH)
  (hpow : MFG.Systems.PowerGrowth.HypothesisPowerGrowth H DpH)
  (hV :
    MFG.Systems.PowerGrowth.MemLpPer (ENNReal.ofReal (MFG.Systems.PowerGrowth.betaBar' hpow.β)) V)
  (w : MFG.Weak.PowerGrowth.X hpow) : StrongDual ℝ (MFG.Weak.PowerGrowth.X hpow)
```

## Lean dependencies

- [[Power-Growth-Coordinate-Setting]]
- [[Power-Growth-Exponents]]
- [[Power-Growth-Hypothesis]]
- [[Power-Growth-Monotone-Hypothesis]]
- [[Power-Growth-Product-Space]]
- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
