---
type: "definition"
title: "Test pairs and integrand of the variational inequality"
summary: "Admissible pairs (mu, upsilon) with initial and terminal conditions, and the first integrand of the inequality."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.IsVITestPair", "TimeDependentMFGChallenge.IsVITestPair.mk", "TimeDependentMFGChallenge.viIntegrand"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $T$, $m_0$, $u_T$ be as in [[GU-Problem-Setting]], with $m_0,u_T$ [[GU-Unit-Cube|fields]]. A pair $(\mu,\upsilon)$, with $\mu$ a [[GU-Cylinder|space-time field]] and $\upsilon$ a [[GU-Test-Function|test function]], is a **test pair** if
- $\mu$ is continuous on $\mathbb{R}\times\mathbb{R}^d$ and periodic in space;
- $\mu(t,x)\ge0$ for all $x$ and all $t\in[0,T]$;
- $\mu(0,x)=m_0(x)$ for all $x$;
- $\upsilon(T,x)=u_T(x)$ for all $x$.

For data $H$, $D_pH$, $m$, $Du$ and a test pair, the **integrand** is
$$
F(z)=(\mu-m)\bigl(\upsilon_t-H(z,D\upsilon,\mu)\bigr)+\mu\,D_pH(z,D\upsilon,\mu)\cdot(D\upsilon-Du),
$$
with $\upsilon_t$ and $D\upsilon$ the classical time derivative and spatial gradient.

## Why it matters

They are the quantifiers and integrand in the variational inequality of [[GU-VI-Solution]].

## Fidelity

The test pairs are those of Definition 1.3 (`def.weak.sol`), `main.tex`, l. 338: $(\mu,\upsilon)\in C(\bar Q;\mathbb{R}_0^+)\times C^1(\bar Q)$ with $\mu(0,\cdot)=m_0$ and $\upsilon(T,\cdot)=u_T$. The integrand is the first integrand of (`weak-sol`), l. 333. Differences:

- **Extensions.** $\mu$ is continuous on all of $\mathbb{R}\times\mathbb{R}^d$ and periodic in space, nonnegative only for $0\le t\le T$; $\upsilon$ is as in [[GU-Test-Function]]. $C(\bar Q)$ and $C^1(\bar Q)$ are replaced by restrictions of these. The initial and terminal conditions hold at every $x$, not only on the cube, which for periodic data is the same.
- **No lower bound on $\mu$.** $\mu$ is not bounded away from $0$ and need not be differentiable.
- **Argument of $H$.** $H$ and $D_pH$ are evaluated at $\mu(z)\ge0$ only for $z$ in the cylinder (almost everywhere), where $\mu\ge0$.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.IsVITestPair`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.IsVITestPair {d : ℕ} (T : ℝ) (m₀ uT : TimeDependentMFGChallenge.Field d)
  (μ : TimeDependentMFGChallenge.STField d)
  (υ : TimeDependentMFGChallenge.Cylinder.TestFunction d) : Prop
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Test-Function]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
