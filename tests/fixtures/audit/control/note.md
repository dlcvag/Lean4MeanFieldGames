---
type: "theorem"
title: "Bounded weights preserve integrability"
---

## Statement

Let $\mu \in L^\infty(Q)$ and $f \in L^1(Q)$, where $Q = [0,1)^d$. Then $\mu f \in L^1(Q)$, and $\left| \int_Q \mu f \right| \le \Vert \mu \Vert_{L^\infty(Q)} \int_Q |f|$.

## Fidelity

This is Lemma 1.3, on the unit cube, which the source identifies with the torus. The source's hypothesis $\operatorname{ess\,inf}\mu > 0$ is dropped: it isn't used, so the statement is more general, which is harmless. Both sides are genuine: $\mu f$ is integrable by the first conclusion, so the left integral isn't a junk value, and $\Vert \mu \Vert_{L^\infty}$ is finite because $\mu \in L^\infty$.
