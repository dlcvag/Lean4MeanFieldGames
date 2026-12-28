---
type: "definition"
title: "Weak solution of the MFG system (Definition defmfg)"
summary: "A value function of bounded variation and a nonnegative density in L^q satisfying the Hamilton-Jacobi inequality, the terminal condition, equality where m > 0, the transport equation and the energy equality."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.IsWeakSolution", "GomesRicciardiChallenge.IsWeakSolution.mk"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

Let the data $a,b,T,H,H_p,f,m_0,j,u_T$ and exponents $q,r$ be given, with the [[GR-Box-And-Cylinder|box and cylinder]] and their [[GR-Box-Measures|measures]]. The definition itself assumes nothing of the data. It is the paper's notion of weak solution when the data satisfy the [[GR-Standing-Assumptions|standing assumptions]] and the initial density and inflow are [[GR-Positive-Data|strictly positive and bounded]], as in the main theorem; for other data it may differ from the paper's (see the last paragraph of this section). A pair $(u,m)$ of functions on space-time, with witnesses $g,\tau,u_0,u_T^{\rm tr},u_{\rm lat}$, is a **weak solution** if, writing $w=-m\,H_p(x,g)$:
- $u$ is a [[GR-Anisotropic-BV|function of bounded variation with integrable spatial gradient]] with gradient $g$, time derivative $\tau$, traces $u_0$ at $t=0$ and $u_T^{\rm tr}$ at $t=T$, and lateral trace $u_{\rm lat}$;
- $m\in L^q$ of the cylinder, and $m\ge0$ almost everywhere on it;
- $(1+m)|g|^r$ is integrable on the cylinder;
- **Hamilton–Jacobi inequality:** for every nonnegative [[GR-Test-Functions|test $\varphi$ that is $C^1$ in time]], $H(x,g)\varphi$ and $f(t,x,m)\varphi$ are integrable on the cylinder and
$$\iint_{Q_T}\big(u\,\varphi_t+H(x,g)\,\varphi\big)\le\iint_{Q_T}f(t,x,m)\,\varphi+\int_\Omega u_T(x)\,\varphi(T,x)\,dx;$$
- **terminal condition:** $u_T^{\rm tr}=u_T$ almost everywhere on $\Omega$;
- **equality where $m>0$:** for almost every $(t,x)$ in the cylinder with $m(t,x)>0$, $-\tau^{ac}(t,x)+H(x,g(t,x))=f(t,x,m(t,x))$, with $\tau^{ac}$ the [[GR-Signed-Integral|absolutely continuous density]] of $\tau$;
- **transport equation:** for every [[GR-Test-Functions|Lipschitz test]] $\xi$, $m\,\xi_t$ and $w\cdot\nabla\xi$ are integrable on the cylinder and
$$\iint_{Q_T}\big(m\,\xi_t+w\cdot\nabla\xi\big)+\int_\Omega\xi(0,x)\,m_0(x)\,dx+\int_0^T\!\!\int_{\partial\Omega}j\,\xi=0;$$
- **energy equality:** $m\big(H^*(x,H_p(x,g))+f(t,x,m)\big)$ is integrable on the cylinder, with $H^*$ the [[GR-Legendre-Transform|Legendre transform]], and
$$\int_\Omega u_0\,m_0\,dx+\int_0^T\!\!\int_{\partial\Omega}j\,u_{\rm lat}=\langle m(T),u_T\rangle+\iint_{Q_T}m\big(H^*(x,H_p(x,g))+f(t,x,m)\big),$$
with $\langle m(T),u_T\rangle$ the [[GR-Terminal-Pairing|terminal pairing]] of $w$.

The integrals in the energy equality other than the last one, and those in the Hamilton–Jacobi inequality and the transport equation other than the ones named, carry no integrability condition of their own. Under the standing assumptions and positive data they are integrable, and $H^*$ is finite at points of $\Omega$. For other data, $H^*$ is the real supremum, which is $0$ where the supremum is unbounded, so the energy equality can then hold where the paper's action is infinite: for $H(x,p)=-p^2$, $f(t,x,m)=m-1$, $m_0=1$, $j=0$, $u_T=0$, the pair $u=0$, $m=1$ with zero witnesses satisfies every clause, while the paper's $m\,L(x,w/m)$ is $+\infty$.

## Why it matters

It is the notion of solution of both halves of the main theorem, [[GR-Theorem-Mainalt-Existence]] and [[GR-Theorem-Mainalt-Uniqueness]].

## Fidelity

This is Definition `defmfg` (`final_version.tex`, l. 779–818), item by item.

- **Space.** $(u,m)\in BV(Q_T)\times L^q(Q_T)$ (l. 780), with $m\ge0$, which the paper takes from the setting (l. 388); see [[GR-Anisotropic-BV]] for the form of BV.
- **Item 1.** The inequality is the paper's own reading in the sense of distributions (l. 789–795), with its test class; $u(T)=u_T$ is the terminal condition. The paper's argument that some solution attains it is incomplete; the proofs show it by another route (finding `GR-TERMINAL-TRACE` in the record).
- **Item 2.** As printed (l. 796–800). Where $m=0$ nothing is asked.
- **Item 3.** The transport equation in the weak form of l. 489–492 with $w=-mH_p(x,\nabla u)$ (l. 801–809), with $W^{1,\infty}$ tests vanishing at $t=T$.
- **Item 4.** As printed (l. 810).
- **Item 5.** The energy equality `dual_eq` (l. 811–816) with $\alpha=f(t,x,m)$ and $m\,L(x,w/m)=m\,H^*(x,H_p(x,\nabla u))$, which the paper notes at l. 822–824 (at $m=0$ both sides are $0$). The pairing with $m(T)$ is the [[GR-Terminal-Pairing|formula]] of the paper rather than a normal trace.
- **Rulings.** The owner decided on 24 November 2026 to accept, as recommended (`docs/GR_GU_QUESTIONS.md`, recorded at the top of that file as the decision of that date): BV stated with the witnesses $g,\tau,u_0,u_T^{\rm tr},u_{\rm lat}$ tied to $u$ by Green's identities (question 2); the value $f(t,x,0)$ fixed by right-continuity (question 3); the pairing $\langle m(T),u_T\rangle$ by the paper's formula with the flux $w=-mH_p(x,g)$ (question 4); the space of Definition `defmfg` with $m\ge0$ (question 5); and $W^{1,\infty}$ tests in the transport equation (question 6).
- **Scope.** The definition has no hypotheses on the data, but it is faithful to Definition `defmfg` only for data satisfying Assumption `hp`, as the paper's own setting is, and Assumption `hp3`, as in `thm:mainalt`. Codex's audit of 1 December 2026 gave the counterexample now in the Statement for data outside that scope. Both main theorems assume `hp` and `hp3`, so the theorem notes are unaffected.
- **Integrability.** The integrands that could fail to be integrable within that scope carry an explicit integrability condition: $H(x,g)\varphi$ and $f(t,x,m)\varphi$ in item 1, $m\,\xi_t$ and $w\cdot\nabla\xi$ in item 3, and $m(H^*(x,H_p(x,g))+f(t,x,m))$ in item 5; the paper's remark at l. 819–826 says they follow from item 4 and the growth assumptions. The remaining integrands are integrable once `hp` and `hp3` hold, with no condition stated: $u\,\varphi_t$ because $u$ is integrable and $\varphi_t$ is continuous, hence bounded on the closed cylinder; $u_0 m_0$ and $j\,u_{\rm lat}$ because the traces are integrable and $m_0$, $j$ are bounded by `hp3`; $\xi(0,\cdot)m_0$, $j\,\xi$, $u_T m_0$ and $j\,u_T$ because all these factors are bounded; and $w\cdot\nabla u_T$ because $\nabla u_T$ is bounded and $|H_p(x,p)|\le C(1+|p|^{r-1})$ for a convex $H$ with $r$-growth, so $|w|\le C\,m(1+|g|^r)$, which item 4 and $m\in L^q$ make integrable. This is an argument for the note, not a Lean proof.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.IsWeakSolution`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.IsWeakSolution {N : ℕ} (a b : GomesRicciardiChallenge.Point N) (T : ℝ)
  (H : GomesRicciardiChallenge.Point N → GomesRicciardiChallenge.Point N → ℝ)
  (Hp :
    GomesRicciardiChallenge.Point N →
      GomesRicciardiChallenge.Point N → GomesRicciardiChallenge.Point N)
  (f : ℝ → GomesRicciardiChallenge.Point N → ℝ → ℝ) (m0 : GomesRicciardiChallenge.Point N → ℝ)
  (j : GomesRicciardiChallenge.SpaceTime N → ℝ) (uT : GomesRicciardiChallenge.Point N → ℝ) (q r : ℝ)
  (u m : GomesRicciardiChallenge.SpaceTime N → ℝ)
  (g : GomesRicciardiChallenge.SpaceTime N → GomesRicciardiChallenge.Point N)
  (τ : MeasureTheory.SignedMeasure (GomesRicciardiChallenge.SpaceTime N))
  (u0 uEnd : GomesRicciardiChallenge.Point N → ℝ) (uLat : GomesRicciardiChallenge.SpaceTime N → ℝ) :
  Prop
```

## Lean dependencies

- [[GR-Anisotropic-BV]]
- [[GR-Box-And-Cylinder]]
- [[GR-Box-Measures]]
- [[GR-Legendre-Transform]]
- [[GR-Signed-Integral]]
- [[GR-Terminal-Pairing]]
- [[GR-Test-Functions]]
<!-- generated:end -->
