---
type: "theorem"
title: "$L^{p^*}$ differentiability almost everywhere for Sobolev functions, $p<n$"
summary: "A function locally in $W^{1,p}$ with $1\\le p<n$ is, at almost every point, approximated by its tangent plane to order $o(r)$ in the $L^{p^*}$ average over balls of radius $r$."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.ae_tendsto_lpstar_of_locally_w1p", "AnalysisBase.Sobolev.ae_tendsto_lpstar_w1p"]
challenge: "Challenges.AnalysisBase.Sobolev.LpDifferentiability"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $N=n+1\ge2$, $1\le p< N$ and $p^*=\dfrac{Np}{N-p}$. Let $f\in W^{1,p}_{\rm loc}(\mathbb R^N)$ with
weak gradient $Df$, in the following local sense: every point has an open neighbourhood $U$ and some
$w\in W^{1,p}(U)$ whose value equals $f$ and whose weak gradient equals $Df$ almost everywhere on
$U$. Then for Lebesgue-almost every $x$,
$$
\left(\frac1{|B(x,r)|}\int_{B(x,r)}\bigl|f(y)-f(x)-Df(x)\cdot(y-x)\bigr|^{p^*}\,dy\right)^{1/p^*}=o(r)
\quad (r\to0^+),
$$
Here $\mathbb R^N$ is the ambient Euclidean space of [[Lipschitz-Boundary]] and $W^{1,p}(U)$ is
the Sobolev space of [[Sobolev-Spaces-Open-Sets]]. The display says that $r^{-1}$ times the left side tends to $0$ in $[0,\infty]$; in particular the averages are
finite for small $r$. The point values $f(x)$ and $Df(x)$ are those of the fixed representatives
$f$ and $Df$. The same holds for $u\in W^{1,p}(\Omega)$ on an open set $\Omega$, for almost every
$x\in\Omega$ (ae_tendsto_lpstar_w1p).

## Why it matters

It sharpens the $L^p$ differentiability of [[Lebesgue-Points-Lp]] for Sobolev functions to the
Sobolev exponent $p^*$. For $p>n$ the stronger pointwise differentiability is
[[Sobolev-Differentiability-Large-Exponent]].

## Proof idea

Fix $x\in\Omega$ which is a Lebesgue point of $f$ (in $L^1$) and a $p$-Lebesgue point of $Df$:
$\frac1{|B_\rho|}\int_{B_\rho}|Df-Df(x)|^p\to0$. Almost every $x$ is such a point
([[Lebesgue-Points-Lp]]). Put $g(y)=f(y)-f(x)-Df(x)\cdot(y-x)$, an element of $W^{1,p}$ of every
ball in $\Omega$ with weak gradient $Df-Df(x)$, and $A(\rho)=\frac1{|B_\rho|}\int_{B_\rho}g$.

1. By [[Ball-Sobolev-Poincare]] applied to $g$ on $B_\rho$, in its unnormalised form,
   $\|g-A(\rho)\|_{L^{p^*}(B_\rho)}\le C_0\|Df-Df(x)\|_{L^p(B_\rho)}$, which is at most
   $C_0(\varepsilon|B_\rho|)^{1/p}$ once the Lebesgue average of $|Df-Df(x)|^p$ over $B_\rho$ is at
   most $\varepsilon$.
2. **Departure from the book (the telescoping step).** The book proves
   $(\frac1{|B_r|}\int|g|^p)^{1/p}=o(r)$, its inequality $(\star)$, by duality with test functions
   $\varphi\in C^1_c(B_r)$ and the formula $g(y)=\int_0^1(Df(sy)-Df(0))\cdot y\,ds$, which for a
   Sobolev function needs an approximation argument. The Lean proof uses instead only Poincaré's
   inequality on balls. By Hölder and $|B_\rho|=2^N|B_{\rho/2}|$ the mean over the half ball differs
   from $A(\rho)$ by $\le 2^NC_0\varepsilon^{1/p}|B_1|^{1/N}\rho$, so
   $|A(\rho)-A(\rho/2)|\le K\varepsilon^{1/p}\rho$ for small $\rho$. Since
   $A(\rho)\to0$ (Lebesgue point of $f$, together with $|Df(x)\cdot(y-x)|\le|Df(x)|\rho$), summing the
   geometric series (`abs_le_of_dyadic`) gives $|A(\rho)|\le2K\varepsilon^{1/p}\rho$.
3. As in the book's step 3, $\|g\|_{L^{p^*}(B_r)}\le\|g-A(r)\|_{L^{p^*}(B_r)}+|A(r)||B_r|^{1/p^*}$.
   Normalising by $|B_r|^{1/p^*}$, and using $|B_r|^{1/p-1/p^*}=|B_r|^{1/N}=r|B_1|^{1/N}$,
   the left side divided by $r$ is at most a constant times $\varepsilon^{1/p}$. Letting
   $\varepsilon\to0$ proves the claim at $x$.
4. The statement on an open set is the pointwise statement at almost every point; the local form
   follows by a countable cover of $\mathbb R^N$ by the neighbourhoods $U$.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition, §6.1.2,
Theorem 6.2, printed p. 260 (proof pp. 261–262). Differences:

- The dimension is $N=n+1$ (the book writes $n$ and $1\le p<n$; here $1\le p<n+1$, which is the
  same range, with $n+1\ge2$).
- $W^{1,p}_{\rm loc}(\mathbb R^N)$ is given by its pointwise local form (neighbourhood $U$ and an
  element of the library space `W1p volume U p` with value $f$ and gradient $Df$ a.e. on $U$). This
  is implied by the book's definition (take a ball around each point, a compact subset) and implies
  it (partition of unity), so the hypothesis is not weakened.
- The gradient is $\mathbb R^N$-valued by the Riesz identification, so $Df(x)\cdot(y-x)$ is the
  inner product `⟪g x, y - x⟫`.
- The averages are over open balls (the book writes $B(x,r)$, whose boundary is null), in
  `lintegral` form, and "$=o(r)$" is the tendsto of $r^{-1}\cdot(\ldots)^{1/p^*}$ to $0$ in
  $[0,\infty]$. Nothing is vacuous: no real integral of a possibly non-integrable function and no
  `fderiv` occurs in the conclusion.
- The proof departs from the book in step 2, as described above. The book's step 3 cites "Theorem
  4.9, (ii)", which is the single statement of Theorem 4.9 (misprint 5 of
  `paper_registry/misprints/EvansGariepy2015.md`); it is used as in the book, through
  [[Ball-Sobolev-Poincare]]. Step 1 of the book (Lebesgue points of $f$ and $Df$) is as in the book.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LpDifferentiability`

**Lean:** `AnalysisBase.Sobolev.ae_tendsto_lpstar_of_locally_w1p`, in `AnalysisBase.Sobolev.LpDifferentiability`

```lean
AnalysisBase.Sobolev.ae_tendsto_lpstar_of_locally_w1p {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
  (hpn : p < ↑n + 1) [Fact (1 ≤ ENNReal.ofReal p)] {f : AnalysisBase.Domains.Ambient (n + 1) → ℝ}
  {g : AnalysisBase.Domains.Ambient (n + 1) → AnalysisBase.Domains.Ambient (n + 1)}
  (hloc :
    ∀ (x : AnalysisBase.Domains.Ambient (n + 1)),
      ∃ U,
        x ∈ U ∧
          ∃ w,
            ↑↑(TauCeti.W1p.value w) =ᵐ[MeasureTheory.volume.restrict ↑U] f ∧
              ↑↑(TauCeti.W1p.gradient w) =ᵐ[MeasureTheory.volume.restrict ↑U] g) :
  ∀ᵐ (x : AnalysisBase.Domains.Ambient (n + 1)),
    Filter.Tendsto
      (fun r =>
        ENNReal.ofReal r⁻¹ *
          (⨍⁻ (y : AnalysisBase.Domains.Ambient (n + 1)) in Metric.ball x r,
              ‖f y - f x - inner ℝ (g x) (y - x)‖ₑ ^
                ((↑n + 1) * p / (↑n + 1 - p)) ∂MeasureTheory.volume) ^
            ((↑n + 1 - p) / ((↑n + 1) * p)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

**Proof record:** [[Lp-Differentiability-Sobolev.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
