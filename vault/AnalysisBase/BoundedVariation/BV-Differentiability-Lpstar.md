---
type: "theorem"
title: "Differentiability of functions of locally bounded variation in the L^{1*} sense, and its L^1 form"
summary: "For f of locally bounded variation on R^n, at almost every point the L^{1*} average (n at least 2) and the L^1 average of f(y) - f(x) - Df(x).(y - x) over B(x,r) are o(r), where Df is the density of the absolutely continuous part of the derivative measure."
tags: ["analysis", "bounded-variation", "differentiability", "fine-properties"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_ae_lpstar_differentiable", "AnalysisBase.BoundedVariation.bv_ae_l1_differentiable"]
challenge: "Challenges.AnalysisBase.BoundedVariation.BVDifferentiability"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $E = \mathbb{R}^d$ carry its Euclidean norm and Lebesgue measure $\mathcal{L}^d$, and let $f : E \to \mathbb{R}$ be of locally bounded variation: for every open $V \subseteq E$ with compact closure, $f$ is integrable on $V$ and has finite variation $V_V(f) < \infty$ in the sense of [[Bounded-Variation]]. This is the hypothesis $f \in BV_{\mathrm{loc}}(\mathbb{R}^d)$, see [[BV-Loc-Structure-Theorem]].

The derivative $[Df]$ of $f$ is not defined in this statement. It enters through data that satisfy the conclusions of [[BV-Loc-Structure-Theorem]] and [[BV-Loc-Lebesgue-Decomposition]] with $U = E$. Such data exist for every $f \in BV_{\mathrm{loc}}(\mathbb{R}^d)$. They are:

* a Borel measure $\mu$ on $E$ with $\mu(K) < \infty$ for every compact $K$, and a map $\sigma : E \to E$ that is $\mu$-almost everywhere equal to a strongly measurable map, with $|\sigma| = 1$ $\mu$-almost everywhere, such that
$$\int_E f \,\operatorname{div}\varphi \,dx = -\int_E \varphi \cdot \sigma \,d\mu \qquad \text{for every } \varphi \in C^1_c(E; E),$$
so that the derivative measure is $[Df] = \sigma\mu$;
* a Borel set $N \subseteq E$ with $\mathcal{L}^d(N) = 0$ such that the restriction of $\mu$ to $E \setminus N$ is absolutely continuous with respect to $\mathcal{L}^d$ (the singular part of $[Df]$ is carried by $N$);
* a locally integrable map $g : E \to E$ such that for every compact $K$ and every Borel set $A \subseteq K$,
$$\int_{A \setminus N} \sigma \,d\mu = \int_A g \,dx .$$

Then $[Df] = \mathcal{L}^d g + \sigma(\mu \llcorner N)$ is the decomposition into an absolutely continuous and a singular part, and $g$ is the density $Df$ of the absolutely continuous part (up to a null set, because two locally integrable maps with the same integrals over all such $A$ agree almost everywhere). The conclusions do not depend on the choice of the data.

Write $B(x,r)$ for the open ball and, for $x \in E$ and $r > 0$,
$$u_x(y) = f(y) - f(x) - g(x)\cdot(y - x).$$
The averages below are taken in $[0, \infty]$, so a non-integrable integrand gives the value $\infty$, which does not tend to $0$.

1. **($L^1$ form, every $d \ge 0$.)** For $\mathcal{L}^d$-almost every $x \in E$,
$$\frac{1}{r}\;\frac{1}{\mathcal{L}^d(B(x,r))}\int_{B(x,r)} |u_x(y)|\,dy \longrightarrow 0 \qquad (r \to 0^+).$$
2. **($L^{1*}$ form, $d \ge 2$.)** Let $1^* = d/(d-1)$. For $\mathcal{L}^d$-almost every $x \in E$,
$$\frac{1}{r}\left(\frac{1}{\mathcal{L}^d(B(x,r))}\int_{B(x,r)} |u_x(y)|^{1^*}\,dy\right)^{1/1^*} \longrightarrow 0 \qquad (r \to 0^+).$$

## Why it matters

The $L^1$ form is the estimate $(\star\star)$ on which [[BV-Approximate-Differentiability]] is built: it gives approximate differentiability almost everywhere, and identifies the approximate derivative with $Df$. The $L^{1*}$ form says that near almost every point a function of bounded variation is approximated by its tangent plane in the critical Lebesgue norm.

## Proof idea

The proof follows the book's five steps. Where the Lean departs from the printed text it says so here.

**Step 1, good points.** The Lean carries the point $x$ instead of translating it to $0$. Mathlib's Besicovitch differentiation theorems give, for almost every $x$: (a) $\mathcal{L}^d(B)^{-1}\int_B |f - f(x)| \to 0$ and (b) the same with $g$ and $g(x)$, over closed balls $B$ centred at $x$ with radius tending to $0$; and (c) $\mu(\bar B(x,r) \cap N)/\mathcal{L}^d(\bar B(x,r)) \to 0$, from the Radon–Nikodym derivative of $\mu \llcorner N$ with respect to $\mathcal{L}^d$, which vanishes almost everywhere since $\mu \llcorner N$ is singular. (The printed (c) is the density of the total variation $\|[Df]_s\|$, which is the same quantity because $|\sigma| = 1$.) The pairing identity $\int \psi\cdot\sigma\,d\mu = \int \psi\cdot g\,dx + \int_N \psi\cdot\sigma\,d\mu$ for continuous compactly supported $\psi$ is derived first, from the density of $\mu \llcorner N^c$ with respect to $\mathcal{L}^d$. A consequence used silently in the book, $\mu(\bar B(x,\rho)) \le (|g(x)| + 2)\,\mathcal{L}^d(\bar B(x,\rho))$ for small $\rho$, follows from (b), (c) and $|\sigma| = 1$.

**Steps 2 and 3, mollification and the ray formula.** Let $\eta_\epsilon$ be a standard smooth mollifier supported in $B(0,\epsilon)$ and $f^\epsilon = f \star \eta_\epsilon$ (a convolution on the right, $\int f(y)\eta_\epsilon(z - y)\,dy$). The Lean takes $\epsilon = 1/(n+1)$ and $n \to \infty$, where the book lets $\epsilon \to 0$. The derivative of the mollification is
$$Df^\epsilon(z)\,w = \int \eta_\epsilon(z - y)\,\langle w, \sigma(y)\rangle\,d\mu(y),$$
which follows from the integration by parts identity with the field $y \mapsto \eta_\epsilon(z-y)w$ (the book writes $Df^\epsilon = D\eta_\epsilon * [Df]$ without stating this). For a test function $\phi \in C^1_c(B(x,r))$ with $|\phi| \le 1$ the fundamental theorem of calculus along rays from $x$, Fubini and the change of variables $z = x + s(y - x)$ give the printed identity $(\star)$: $\int \phi\,(f^\epsilon - f^\epsilon(x) - Df(x)\cdot(\cdot - x))\,dy = \int_0^1 J_\epsilon(s)\,ds$.

**Step 4, the limit $\epsilon \to 0$.** For each $s$, integration by parts against the field $z \mapsto \phi(x + (z-x)/s)(z - x)$ and the convergence $f^\epsilon \to f$ in $L^1_{\mathrm{loc}}$ (from [[Mollifier-Tendsto-Lp]]) give $J_\epsilon(s) \to s^{-d-1}\bigl(\int \Psi_s\cdot(g - g(x))\,dz + \int_N \Psi_s \cdot \sigma \,d\mu\bigr)$, with $\Psi_s(z) = \phi(x + (z-x)/s)(z-x)$. The domination of $J_\epsilon(s)$ uniformly in $s \in (0,1]$ is the printed estimate on p. 259. The Lean proves it for $\epsilon \le r$ and small $r$, from the bound on $\mu(\bar B(x,\rho))$ above, which is enough for the limit. Dominated convergence in $s$ and $f^\epsilon(x) \to f(x)$ (Mathlib's Lebesgue differentiation for approximate identities) give
$$\left|\int \phi\,u_x\,dy\right| \le r \int_0^1 \bigl(\text{average of } |g - g(x)| \text{ and of } \mu \llcorner N \text{ over } B(x, rs)\bigr)\,ds,$$
which is at most $2\delta\, r\,\mathcal{L}^d(B(r))$ for small $r$, by (b) and (c). **Departure from the book.** The printed text says "take the supremum over all $\phi$" and moves on. The Lean proves the $L^1$ duality this uses: if $|\int \phi u| \le M$ for every $\phi \in C^1_c(B)$ with $|\phi| \le 1$ then $\int_B |u| \le M$. Smooth compactly supported $\phi_k \to \operatorname{sign} u$ in $L^1(B)$ (density of $C^\infty_c(B)$ in $L^1(B)$), a subsequence converges almost everywhere, and $\sin(\pi\phi_k/2)$ is smooth, bounded by $1$, supported where $\phi_k$ is, and tends to $\operatorname{sign} u$. This proves the $L^1$ form.

**Step 5, the $L^{1*}$ form.** The variation of $u_x$ in $B(x,r)$ is at most $\int_{B(x,r)} |g - g(x)|\,dy + \mu(B(x,r)\cap N)$, since $[Du_x] = (g - g(x))\mathcal{L}^d + \sigma(\mu\llcorner N)$ (tested against unit fields, using $\int \operatorname{div}\varphi = 0$ and $\int \langle \ell, y - x\rangle \operatorname{div}\varphi\,dy = -\int \langle \ell, \varphi\rangle\,dy$). The Poincaré inequality [[BV-Poincare-Ball]] ($d \ge 2$) bounds the $L^{1*}$ norm of $u_x - \bar u_x$ by $C_2$ times this variation, and the mean $|\bar u_x|$ is at most the $L^1$ average of $|u_x|$. Dividing by $\mathcal{L}^d(B)^{(d-1)/d}$, which is $r$ times a constant, gives $o(r)$ from (b), (c) and the $L^1$ form.

**The case $d = 1$ of the $L^1$ form, and $d = 0$.** The proof of the $L^1$ form does not use $d \ge 2$. For $d = 0$ the space is a point and the integrand is $0$.

## Fidelity

This is Evans and Gariepy (2015), Section 6.1.1, Theorem 6.1, printed p. 258, with the proof on pp. 258 to 260 (the $L^1$ form is the display $(\star\star)$ on p. 260). The page images of pp. 257 to 260 were read. The book's hypothesis on p. 257 is "Assume $f \in BV_{\mathrm{loc}}(\mathbb{R}^n)$" with the notation $[Df] = [Df]_{\mathrm{ac}} + [Df]_{\mathrm s} = \mathcal{L}^n \llcorner Df + [Df]_{\mathrm s}$ and $Df \in L^1_{\mathrm{loc}}(\mathbb{R}^n; \mathbb{R}^n)$. The differences:

- **Dimension.** The book writes $1^* = n/(n-1)$ and never says that $n \ge 2$. For $n = 1$ this is undefined (it would be $\infty$), and the proof's Step 5 uses Theorem 5.10(ii), whose proof and the library's [[BV-Poincare-Ball]] need $n \ge 2$. The formal statement of the $L^{1*}$ form therefore assumes $d \ge 2$. For $d \le 1$ the real number $d/(d-1)$ is $0$ in Lean (division by zero is $0$), and the exponent $0$ would make the statement about something else, which is why the hypothesis is explicit. The $L^1$ form holds in every dimension and is stated without the hypothesis, because Steps 1 to 4 do not use it. At the endpoint $n = 1$, with $1^* = \infty$ and the average read as an essential supremum, the theorem also holds. It needs a different proof, since Theorem 5.10(ii) is not available, and is the separate result [[BV-Differentiability-Dimension-One]].
- **$Df$ and $[Df]_s$ are given as data.** The book defines $Df$ in Section 5.1 (printed pp. 196 and 197) as the density of the absolutely continuous part of $[Df]$ in the Lebesgue decomposition. The statement here does not define it. It assumes $(\mu, \sigma, N, g)$ with the properties above, which is what [[BV-Loc-Structure-Theorem]] and [[BV-Loc-Lebesgue-Decomposition]] produce, so that $Df = g$ almost everywhere, and $\|[Df]_s\|(B(x,r)) = \mu(B(x,r) \cap N)$ (see the proof of Step 1). The existence of such data for every $f \in BV_{\mathrm{loc}}$ is proved in the solution file and in those two notes.
- **$BV_{\mathrm{loc}}$.** The book's definition is in Section 5.1, with $U = \mathbb{R}^n$. The formal hypothesis is membership in $BV(V)$ for every open $V$ with compact closure, which is equivalent by [[BV-Loc-Structure-Theorem]] (its Lean part `bvLoc_iff_memBV`).
- **Point values.** $f(x)$ is the value of the given function, so changing $f$ on a null set changes the set of good points by a null set and no average. Both forms hold for the given $f$, which need only be integrable on bounded open sets.
- **Balls.** The statement uses open balls and the book's $B(x,r)$ is the closed ball (its list of notation, at the end of the book). The two averages are equal for $d \ge 1$ because spheres are Lebesgue-null, and for $d = 0$ trivially. The proof works with closed balls in Step 1 and converts.
- **$o(r)$ and the form of the average.** The book writes $(\fint \cdots)^{1/1^*} = o(r)$. The formal statement is convergence to $0$ in $[0, \infty]$ of $r^{-1}$ times the average, with the average a lower integral divided by $\mathcal{L}^d(B)$. Finiteness of the average for small $r$ is therefore part of the claim. There is no junk value: $\mathcal{L}^d(B(x,r)) \in (0, \infty)$ for $r > 0$, and the outer exponent $(d-1)/d$ is positive.
- **The measures $\mu$ and (c).** The printed (c) is $\|[Df]_s\|(B(x,r))/r^n \to 0$ and the Lean uses $\mu(\bar B(x,r) \cap N)/\mathcal{L}^d(\bar B(x,r)) \to 0$. They differ by the constant $\mathcal{L}^d(B(0,1))$ and by closed versus open balls, which changes no limit.
- **Steps 2 to 4 as printed.** The book asserts $f^\epsilon(0) \to f(0)$, $Df^\epsilon = D\eta_\epsilon * [Df]$ and the bound $\|[Df]\|(B(rs + \epsilon)) \le C(rs+\epsilon)^n$ without a reason. The Lean supplies each of them (see the Proof idea). The printed bound on p. 259 is stated for $0 < \epsilon, s \le 1$, with a constant that may depend on $x$ and $r$. The Lean proves it only for $\epsilon \le r$ and small $r$, which is all the proof uses.
- **The supremum over $\phi$** is the duality described in the Proof idea, which the book does not state.

Misprints (see `paper_registry/misprints/EvansGariepy2015.md`): row 11, in the first display on p. 260, where $|[Df]|_{\mathrm s}|$ stands for $|[Df]_{\mathrm s}|$. The statement is not affected.

Vacuity check: the hypotheses are met by $f = 0$, $\mu = 0$, $N = \emptyset$, $g = 0$, and by the data of every $f \in BV_{\mathrm{loc}}$. They cannot be met by a wrong $g$: for given $\mu, \sigma, N$ the last condition determines $g$ almost everywhere. Integrals in the hypotheses are of integrable functions: $f \operatorname{div}\varphi$ is integrable because $f$ is locally integrable and $\operatorname{div}\varphi$ is continuous with compact support, and $\sigma$ on a set inside a compact is integrable because $\mu$ is finite on compact sets and $|\sigma| = 1$ almost everywhere.

## References

- [@evansgariepy2015, Theorem 6.1, p. 258] variant: the $L^{1*}$ form for $n \ge 2$ only, and the $L^1$ form $(\star\star)$ of p. 260 for every $n$, with $Df$ and $[Df]_s$ given as data and open balls in the averages. Anchor: "Differentiability for BV functions".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.BVDifferentiability`

**Lean:** `AnalysisBase.BoundedVariation.bv_ae_lpstar_differentiable`, in `AnalysisBase.BoundedVariation.BVDifferentiability`

```lean
AnalysisBase.BoundedVariation.bv_ae_lpstar_differentiable {d : ℕ} (hd : 2 ≤ d)
  {f : AnalysisBase.BoundedVariation.E d → ℝ}
  (hf :
    ∀ (V : Set (AnalysisBase.BoundedVariation.E d)),
      IsOpen V → IsCompact (closure V) → AnalysisBase.BoundedVariation.MemBV V f)
  {μ : MeasureTheory.Measure (AnalysisBase.BoundedVariation.E d)}
  {σ g : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d}
  {N : Set (AnalysisBase.BoundedVariation.E d)}
  (hμK : ∀ (K : Set (AnalysisBase.BoundedVariation.E d)), IsCompact K → μ K < ⊤)
  (hσm : MeasureTheory.AEStronglyMeasurable σ μ)
  (hσ : ∀ᵐ (x : AnalysisBase.BoundedVariation.E d) ∂μ, ‖σ x‖ = 1)
  (hrep :
    ∀ (φ : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          ∫ (x : AnalysisBase.BoundedVariation.E d), f x * AnalysisBase.BoundedVariation.div φ x =
            -∫ (x : AnalysisBase.BoundedVariation.E d), inner ℝ (φ x) (σ x) ∂μ)
  (hN : MeasurableSet N) (hN0 : MeasureTheory.volume N = 0)
  (hac : (μ.restrict Nᶜ).AbsolutelyContinuous MeasureTheory.volume)
  (hg : MeasureTheory.LocallyIntegrable g MeasureTheory.volume)
  (hdec :
    ∀ (K : Set (AnalysisBase.BoundedVariation.E d)),
      IsCompact K →
        ∀ (A : Set (AnalysisBase.BoundedVariation.E d)),
          MeasurableSet A →
            A ⊆ K →
              ∫ (x : AnalysisBase.BoundedVariation.E d) in A ∩ Nᶜ, σ x ∂μ =
                ∫ (x : AnalysisBase.BoundedVariation.E d) in A, g x) :
  ∀ᵐ (x : AnalysisBase.BoundedVariation.E d),
    Filter.Tendsto
      (fun r =>
        ENNReal.ofReal r⁻¹ *
          (⨍⁻ (y : AnalysisBase.BoundedVariation.E d) in Metric.ball x r,
              ‖f y - f x - inner ℝ (g x) (y - x)‖ₑ ^ (↑d / (↑d - 1)) ∂MeasureTheory.volume) ^
            ((↑d - 1) / ↑d))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

**Proof record:** [[BV-Differentiability-Lpstar.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
