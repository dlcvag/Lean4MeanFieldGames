---
type: "definition"
title: "MFG-solution"
summary: "A density and a BV value function solving the Hamilton–Jacobi inequality, the transport equation and the energy inequality."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.IsMFGSolution", "TimeDependentMFGChallenge.IsMFGSolution.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $T$, $H$, $D_pH$, $m_0$, $u_T$ be as in [[GU-Problem-Setting]], $m,u$ [[GU-Cylinder|space-time fields]], $Du$ a gradient field, $\nu$ a finite signed measure, $u_0,u^{\rm tr}_T$ fields, with $u_t^{\rm ac}$ as in [[GU-Time-Derivative-Parts]]. The tuple $(m,u,Du,\nu,u_0,u^{\rm tr}_T)$ is an **MFG-solution** if:

1. $m\in L^1(Q)$ and $m\ge0$ a.e.;
2. $(u,Du,\nu,u_0,u^{\rm tr}_T)$ is a [[GU-BV-Function|bounded-variation datum]];
3. $m\,D_pH(\cdot,Du,m)\in L^1(Q;\mathbb{R}^d)$, and $m\bigl(u_t^{\rm ac}-D_pH(\cdot,Du,m)\cdot Du\bigr)\in L^1(Q)$;
4. $u_t^{\rm s}\ge0$; $-u_t^{\rm ac}+H(\cdot,Du,m)\le0$ a.e. in $Q$; and $-u_t^{\rm ac}+H(\cdot,Du,m)=0$ a.e. on $\{m>0\}$;
5. for every [[GU-Test-Function|test function]] $\varphi$ with $\varphi(T,\cdot)=0$,
$$\int_Q m\bigl(-\varphi_t+D_pH(z,Du,m)\cdot D\varphi\bigr)\,dz=\int_{[0,1)^d}m_0(x)\,\varphi(0,x)\,dx;$$
6. $u^{\rm tr}_T\le u_T$ almost everywhere on the [[GU-Unit-Cube|cube]];
7. $$\int_{[0,1)^d}m_0\,(u_T-u_0)\,dx\;\le\;\int_Q m\bigl(u_t^{\rm ac}+D_pH(z,Du,m)\cdot(\nabla u_T-Du)\bigr)\,dz,$$
with $\nabla u_T$ the [[GU-Classical-Gradient|classical gradient]].

## Why it matters

It is the solution concept of Problem 1: the conclusion of [[GU-Theorem-Weak-Is-Strong]], and the object of [[GU-Regular-MFG-Pair]], [[GU-Value-Class]] and [[GU-Theorem-Strong-Exists]].

## Fidelity

This is Definition 1.1 (`def.strong.sol`), `main.tex`, l. 243–282. Items 1–5 of the paper correspond as follows: item 1 is points 1–3 (with $Du\in L^1$ inside point 2); item 2 is point 4; item 3 is point 5; item 4 is point 6; item 5 is point 7. Differences:

- **Distributional inequality: a stated restriction, ruled by the owner on 26 November 2026.** The paper states $-u_t+H\le0$ in the sense of distributions, and says it is equivalent to the pair $u_t^{\rm s}\ge0$ and $-u_t^{\rm ac}+H\le0$ a.e. (l. 261–264). That inequality, and the equivalence, presuppose $H(\cdot,Du,m)\in L^1_{\rm loc}(Q)$, which the paper leaves implicit. The Lean definition is the pair, and it does not list that integrability, so it is not part of point 4 above. Without it the pair is weaker than the distributional inequality: for $d=1$, $T=1$, $H((t,x),p,r)=-1/|t-\tfrac12|$ and all other data $0$, the zero tuple satisfies the pair, but $H(\cdot,Du,m)$ is not locally integrable, so the distributional inequality is meaningless. The owner ruled to keep the definition as it is and to state the implicit integrability as a restriction rather than add it (`docs/audits/2026-11-26-gu-definition-objections.md`, Rulings). It is recorded as the finding `GU-MFG-SOLUTION-H-INTEGRABILITY` in `paper_registry/GomesUcer2026.toml`.
- **Transport.** The test functions need not vanish at $t=0$, which encodes $m(0)=m_0$, and vanish at $t=T$, as in the paper. The integrand is integrable by points 1 and 3 and the boundedness of the tests, so the integral is not $0$ by convention.
- **Terminal condition.** $u(T,\cdot)\le u_T$ is for the trace $u^{\rm tr}_T$ of [[GU-BV-Function]], not a pointwise value.
- **Integrals.** Every integral is of an integrable function. The left side of point 7 is integrable because $m_0$ and $u_T$ are continuous and periodic, hence bounded, and $u_0\in L^1$. The integrand on the right side of point 7 is $m\bigl(u_t^{\rm ac}-D_pH\cdot Du\bigr)$, integrable by point 3 as a whole (not term by term), plus $m\,D_pH\cdot\nabla u_T$, integrable because $\nabla u_T$ is bounded and $m\,D_pH\in L^1$ (point 3).
- **Data.** The definition is for given derivative data $Du,\nu,u_0,u^{\rm tr}_T$ of $u$, unique up to null sets, not "for $u$".
- **$m$, $u$ are functions.** Conditions hold almost everywhere.

**Point for the author.** The distributional inequality of Definition 1.1 (l. 257–264) presupposes $H(\cdot,Du,m)\in L^1_{\rm loc}(Q)$, which the definition doesn't list. The formalization takes the pair of conditions as the definition (ruling above). Is that the intended reading?

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.IsMFGSolution`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.IsMFGSolution {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d)
  (m₀ uT : TimeDependentMFGChallenge.Field d) (m u : TimeDependentMFGChallenge.STField d)
  (Du : TimeDependentMFGChallenge.STGradient d)
  (ν : MeasureTheory.SignedMeasure (TimeDependentMFGChallenge.SpaceTime d))
  (u0 uEnd : TimeDependentMFGChallenge.Field d) : Prop
```

## Lean dependencies

- [[GU-BV-Function]]
- [[GU-Classical-Gradient]]
- [[GU-Cylinder]]
- [[GU-Test-Function]]
- [[GU-Time-Derivative-Parts]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
