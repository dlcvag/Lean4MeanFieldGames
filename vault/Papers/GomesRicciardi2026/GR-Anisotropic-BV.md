---
type: "definition"
title: "Value functions of bounded variation with integrable spatial gradient"
summary: "A function on the cylinder with integrable gradient, a measure as time derivative, and traces at t = 0, t = T and on the lateral boundary, tied to it by Green's identities."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.IsAnisoBV", "GomesRicciardiChallenge.IsAnisoBV.mk"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

Let $a,b\in\mathbb{R}^N$ and $T\in\mathbb{R}$, with the [[GR-Box-And-Cylinder|box and cylinder]] and their [[GR-Box-Measures|measures]]. A function $u$ on space-time is **of bounded variation with integrable spatial gradient**, with witnesses $g$, $\tau$, $u_0$, $u_T^{\rm tr}$ and $u_{\rm lat}$, if:
- $u$ and each component of $g:\mathbb{R}\times\mathbb{R}^N\to\mathbb{R}^N$ are integrable on the cylinder;
- $\tau$ is a finite signed measure on space-time that gives measure $0$ to every measurable set disjoint from the open cylinder;
- $u_0$ and $u_T^{\rm tr}$ are integrable on $\Omega$, and $u_{\rm lat}$ is integrable for the lateral measure $dt\otimes\sigma$;
- for every [[GR-Test-Functions|$C^1$ test]] $\varphi$,
$$\iint_{Q_T}u\,\varphi_t\,dx\,dt=-\int\varphi\,d\tau+\int_\Omega u_T^{\rm tr}(x)\,\varphi(T,x)\,dx-\int_\Omega u_0(x)\,\varphi(0,x)\,dx,$$
with the [[GR-Signed-Integral|integral against $\tau$]];
- for every $C^1$ test $\varphi$ and every coordinate $i$,
$$\iint_{Q_T}\big(u\,\partial_{x_i}\varphi+g_i\,\varphi\big)\,dx\,dt=\int_0^T\!\!\int_{\{x_i=b_i\}}u_{\rm lat}\,\varphi-\int_0^T\!\!\int_{\{x_i=a_i\}}u_{\rm lat}\,\varphi,$$
the integrals on the right being against $dt$ times the face measure.

So $g$ is the spatial gradient $\nabla u$, $\tau$ the time derivative $u_t$, $u_0$ and $u_T^{\rm tr}$ the traces $u(0)$ and $u(T)$, and $u_{\rm lat}$ the trace on the lateral boundary.

## Why it matters

It is the class of the value function in a [[GR-Weak-Solution|weak solution]], Definition `defmfg` of the paper, and the traces are the $u(0)$, $u(T)$ and lateral $u$ that appear in the energy equality.

## Fidelity

The paper asks $u\in BV(Q_T)$ (l. 780), and uses $\nabla u\in L^1$, $u_t$ a measure (l. 800), and $u\in L^1(0,T;W^{1,1}(\Omega))$ (`cor:strong_grad`, l. 2012). The challenge asks the gradient in space to be a function and the time derivative to be a measure, which is the form the paper's solutions have, since item 4 of Definition `defmfg` puts $|\nabla u|^r$ in $L^1$.

- **Witnesses.** BV is stated with its derivatives and traces as witnesses tied to $u$ by integration by parts against every $C^1$ test, none of which vanishes on the boundary. The traces are then unique up to null sets of their measures (`docs/drafts/GomesRicciardi2026/DESIGN.md`, section 3). The proofs show the class equals the library's `HasBoxBV` with its traces. The owner decided this on 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 2).
- **Carried by the open cylinder.** The condition on $\tau$ makes $u_t$ a measure on $(0,T)\times\Omega$; the jumps at $t=0$ and $t=T$ are the traces, not part of $\tau$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.IsAnisoBV`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.IsAnisoBV {N : ℕ} (a b : GomesRicciardiChallenge.Point N) (T : ℝ)
  (u : GomesRicciardiChallenge.SpaceTime N → ℝ)
  (g : GomesRicciardiChallenge.SpaceTime N → GomesRicciardiChallenge.Point N)
  (τ : MeasureTheory.SignedMeasure (GomesRicciardiChallenge.SpaceTime N))
  (u0 uEnd : GomesRicciardiChallenge.Point N → ℝ) (uLat : GomesRicciardiChallenge.SpaceTime N → ℝ) :
  Prop
```

## Lean dependencies

- [[GR-Box-And-Cylinder]]
- [[GR-Box-Measures]]
- [[GR-Signed-Integral]]
- [[GR-Test-Functions]]
<!-- generated:end -->
