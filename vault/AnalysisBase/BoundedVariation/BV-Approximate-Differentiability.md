---
type: "theorem"
title: "Approximate differentiability of functions of locally bounded variation"
summary: "A function of locally bounded variation on R^n is approximately differentiable at almost every point, its approximate derivative is the density Df of the absolutely continuous part of its derivative measure, and the same holds for a locally integrable function with a locally integrable weak gradient."
tags: ["analysis", "bounded-variation", "differentiability", "fine-properties", "approximate-differentiability"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_ae_approxDifferentiableAt", "AnalysisBase.BoundedVariation.bv_ae_hasApproxFDerivAt_density", "AnalysisBase.BoundedVariation.bv_ae_hasApproxFDerivAt_of_weakGradient"]
challenge: "Challenges.AnalysisBase.BoundedVariation.BVDifferentiability"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$ and $E = \mathbb{R}^d$ with its Euclidean norm and Lebesgue measure $\mathcal{L}^d$. A map $F : E \to \mathbb{R}^1$ has the linear map $L : E \to \mathbb{R}^1$ as **approximate derivative** at $x$ if for every $\varepsilon > 0$
$$\lim_{r \to 0^+} \frac{\mathcal{L}^d\bigl(\bar B(x,r) \cap \{y : \varepsilon|y - x| < |F(y) - F(x) - L(y - x)|\}\bigr)}{\mathcal{L}^d(\bar B(x,r))} = 0,$$
as in [[Has-Approx-FDeriv-At]]; $F$ is **approximately differentiable** at $x$ ([[Approx-Differentiable-At]]) if some $L$ exists, and then $L$ is unique ([[Approx-FDeriv-Unique]]). A real function $f$ is viewed as the map $y \mapsto f(y)e_0$ with values in $\mathbb{R}^1$, and a vector $v \in E$ as the linear map $w \mapsto \langle v, w\rangle e_0$.

1. **(Theorem 6.4.)** Let $f : E \to \mathbb{R}$ be of locally bounded variation: for every open $V$ with compact closure, $f$ is integrable on $V$ with finite variation in the sense of [[Bounded-Variation]]. Then $f$ is approximately differentiable at $\mathcal{L}^d$-almost every point.
2. **(Remark (i).)** Under the same hypothesis let $(\mu, \sigma, N, g)$ be data for the derivative of $f$: a Borel measure $\mu$ finite on compact sets; a map $\sigma$, $\mu$-almost everywhere equal to a strongly measurable map, with $|\sigma| = 1$ $\mu$-almost everywhere and $\int f \operatorname{div}\varphi\,dx = -\int \varphi\cdot\sigma\,d\mu$ for every $\varphi \in C^1_c(E;E)$; a Borel set $N$ with $\mathcal{L}^d(N) = 0$ and $\mu \llcorner (E \setminus N) \ll \mathcal{L}^d$; and a locally integrable map $g$ with $\int_{A \setminus N} \sigma\,d\mu = \int_A g\,dx$ for every compact $K$ and Borel $A \subseteq K$. (These are the conclusions of [[BV-Loc-Structure-Theorem]] and [[BV-Loc-Lebesgue-Decomposition]] with $U = E$, so $[Df] = \sigma\mu = \mathcal{L}^d g + \sigma(\mu\llcorner N)$ and $g = Df$ is the density of the absolutely continuous part.) Then for almost every $x$, the map $w \mapsto \langle g(x), w\rangle$ is the approximate derivative of $f$ at $x$. In the book's notation, $\operatorname{ap} Df = Df$ almost everywhere.
3. **(Remark (ii).)** Let $f : E \to \mathbb{R}$ and $h : E \to E$ be locally integrable with $\int f \operatorname{div}\varphi\,dx = -\int \varphi \cdot h\,dx$ for every $\varphi \in C^1_c(E;E)$ (so $h$ is the weak gradient of $f$). Then for almost every $x$, $w \mapsto \langle h(x), w\rangle$ is the approximate derivative of $f$ at $x$. Since only $h \in L^1_{\mathrm{loc}}$ is assumed, this covers every $W^{1,p}_{\mathrm{loc}}(\mathbb{R}^d)$, $1 \le p \le \infty$.

## Why it matters

It shows that functions of bounded variation, and Sobolev functions, have a pointwise first-order approximation in the sense of density, which is the starting point of the fine properties of BV functions. Part 2 identifies the pointwise derivative with the absolutely continuous part of the distributional one.

## Proof idea

Part 2 is proved first, then parts 1 and 3 follow from it.

**Part 2.** The proof uses the $L^1$ form of [[BV-Differentiability-Lpstar]]: for almost every $x$, with $u(y) = f(y) - f(x) - \langle g(x), y - x\rangle$, one has $r^{-1}\fint_{B(x,r)}|u| \to 0$. The book's own proof (p. 264) also uses this form, quoted as $(\star)$ there. **Departure from the book.** The book argues by contradiction with a sequence $r_j$ and the annuli $B(x,r_j) \setminus B(x,\sigma r_j)$. The Lean argues directly with Chebyshev's inequality, in every dimension, and without contradiction. Fix $\varepsilon > 0$ and $\sigma \in (0,1)$ (small). For $r > 0$ every point $y$ of $\bar B(x,r)$ with $\varepsilon|y - x| < |u(y)|$ either lies in $\bar B(x,\sigma r)$, or has $|y - x| \ge \sigma r$ and so $|u(y)| > \varepsilon\sigma r$. Hence the measure of the set is at most $\sigma^d\,\mathcal{L}^d(\bar B(x,r))$ plus $(\varepsilon\sigma r)^{-1}\int_{B(x,2r)}|u|$, and the second term, divided by $\mathcal{L}^d(\bar B(x,r))$, is at most $2^{d+1}(\varepsilon\sigma)^{-1}$ times the quantity $\fint_{B(x,2r)}|u|/(2r)$, which tends to $0$. The radius $2r$ avoids the null sphere. Choosing $\sigma$ then $r$ small makes the ratio small. For $d = 0$ the set is empty. The identification of the vector $g(x)$ with the linear map is a one-line computation with the norm of a vector of $\mathbb{R}^1$.

**Part 1.** By [[BV-Loc-Structure-Theorem]] and [[BV-Loc-Lebesgue-Decomposition]] with $U = E$ there are data as in part 2, and part 2 gives the approximate derivative.

**Part 3.** The data of part 2 are built directly. Let $h'$ be a Borel map with $h' = h$ almost everywhere. Put $\mu = |h'|\,\mathcal{L}^d$, which is finite on compact sets, $\sigma = h'/|h'|$ (and $0$ where $h' = 0$, a $\mu$-null set), $N = \emptyset$ and $g = h$. Then $|\sigma| = 1$ $\mu$-almost everywhere, and $\int \varphi\cdot\sigma\,d\mu = \int \varphi \cdot h'\,dx$, so the identity of the hypothesis is the weak gradient identity; $\mu \ll \mathcal{L}^d$; and $\int_A \sigma\,d\mu = \int_A h\,dx$. Part 2 applies. **Departure from the book.** The book obtains Remark (ii) from $W^{1,p}_{\mathrm{loc}} \subset BV_{\mathrm{loc}}$ and the uniqueness of the data; the Lean builds the data and does not need the inclusion or uniqueness.

## Fidelity

This is Evans and Gariepy (2015), Section 6.1.3, Definition 6.1 (printed p. 262), Theorem 6.4 and its Remarks (i) and (ii) (p. 263 for the statement of Theorem 6.4, p. 264 for the Remarks and the proof, p. 265 for the end of the proof). The page images of pp. 262 to 265 were read. The differences:

- **Definition 6.1.** The book defines approximate differentiability through the approximate limit of Section 1.7, $\operatorname{ap\,lim}_{y\to x}|f(y) - f(x) - L(y-x)|/|y-x| = 0$, for $f : \mathbb{R}^n \to \mathbb{R}^m$. The library's definition, used here, is the density form: the set where $\varepsilon|y-x| < |f(y) - f(x) - L(y-x)|$ has density $0$ at $x$ in closed balls, for every $\varepsilon > 0$. For $y \ne x$ it is the same condition as "the quotient exceeds $\varepsilon$", and at $y = x$ the book's quotient is undefined while the library's condition is false there. The equivalence is [[Has-Approx-Limit]]'s one (see `hasApproxFDerivAt_iff_hasApproxLimit`). Theorem 6.3's uniqueness is [[Approx-FDeriv-Unique]].
- **Sign.** The formal condition uses $L(y - x)$, as Definition 6.1 on p. 262 does. Misprint row 6 of `paper_registry/misprints/EvansGariepy2015.md` is the sign in Definition 6.2 (printed p. 265), $L(x-y)$ in place of $L(y-x)$; Definition 6.2 is for classical differentiability and is not used by these statements, and Definition 6.1, Theorem 6.4 and its proof all use $y - x$, which is the reading used.
- **Scalar functions.** The book states Theorem 6.4 for $f \in BV_{\mathrm{loc}}(\mathbb{R}^n)$, real valued, and Definition 6.1 for $\mathbb{R}^m$-valued maps. The formal statements view $f$ as the $\mathbb{R}^1$-valued map $f e_0$, so that the library's definition applies; the norm of $a e_0$ is $|a|$.
- **$\operatorname{ap} Df = Df$ (Remark (i)).** The book's $Df$ is defined in Section 5.1; here it is the given $g$, with $(\mu, \sigma, N, g)$ as data, see [[BV-Differentiability-Lpstar]]. Remark (i) says "$\operatorname{ap} Df = Df$ almost everywhere". The formal statement says that the linear map given by $g(x)$ is an approximate derivative, which by uniqueness is $\operatorname{ap} Df(x)$, so it is the same. The three parts are stated separately because Remarks (i) and (ii) are claims about the same theorem.
- **Remark (ii).** The book says $W^{1,p}_{\mathrm{loc}} \subset BV_{\mathrm{loc}}$ for $1 \le p \le \infty$ and concludes that every Sobolev function is approximately differentiable with approximate derivative equal to the weak derivative. The formal statement is for $f$ and $h$ locally integrable with the weak gradient identity, which includes all $W^{1,p}_{\mathrm{loc}}$; it does not use the Sobolev space structure of the library. "Equals its weak derivative" is the statement that $h(x)$ is the approximate derivative.
- **The proof.** The book uses the form $(\star)$, the $L^1$ estimate of Theorem 6.1, which is true in every dimension, so Theorem 6.4 has no restriction on $n$; the formal statements have none either. The proof of Remark (i) is the one described above (Chebyshev, in place of contradiction). The book's conclusion "$\operatorname{ap\,limsup} = 0$" is the density statement above.

Misprints: row 6 on p. 265, mentioned above, and row 12, an opening parenthesis with no closing one in Remark (ii) on p. 264. No statement formalized here changes.

Vacuity check: the data of part 2 exist for every $f \in BV_{\mathrm{loc}}$ and the hypotheses are met by $f = 0$, $\mu = 0$, $N = \emptyset$, $g = 0$. Part 3's hypotheses are met by $f = 0 = h$, and by every $C^1$ function and its gradient. In the defining ratio the denominator $\mathcal{L}^d(\bar B(x,r))$ is positive and finite for $r > 0$, so no junk value occurs.

## References

- [@evansgariepy2015, Theorem 6.4, p. 263] variant: the three statements are the theorem and its two remarks, for real valued $f$ viewed in $\mathbb{R}^1$, with the derivative data given as hypotheses for Remark (i) and the weak gradient for Remark (ii). Anchor: "BV and approximate differentiability".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.BVDifferentiability`

**Lean:** `AnalysisBase.BoundedVariation.bv_ae_approxDifferentiableAt`, in `AnalysisBase.BoundedVariation.BVDifferentiability`

```lean
AnalysisBase.BoundedVariation.bv_ae_approxDifferentiableAt {d : ℕ}
  {f : AnalysisBase.BoundedVariation.E d → ℝ}
  (hf :
    ∀ (V : Set (AnalysisBase.BoundedVariation.E d)),
      IsOpen V → IsCompact (closure V) → AnalysisBase.BoundedVariation.MemBV V f) :
  ∀ᵐ (x : AnalysisBase.BoundedVariation.E d),
    AnalysisBase.Lp.ApproxDifferentiableAt (fun y => EuclideanSpace.single 0 (f y)) x
```

**Proof record:** [[BV-Approximate-Differentiability.proof]]

## Lean dependencies

- [[Approx-Differentiable-At]]
- [[Bounded-Variation]]
- [[Has-Approx-FDeriv-At]]
<!-- generated:end -->
