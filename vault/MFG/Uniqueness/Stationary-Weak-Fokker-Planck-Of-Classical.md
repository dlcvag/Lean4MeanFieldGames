---
type: "theorem"
title: "Classical stationary transport equation with a C1 periodic drift implies the weak formulation"
summary: "Project lemma: if m is C2 and periodic and solves -νΔm - div(m b) = 0 pointwise for a C1 periodic drift b, written as b(x) = DpH0(x, Du(x)) with Du the totalised gradient, then m satisfies the weak formulation against every C2 periodic test function."
tags: ["mfg", "uniqueness", "fokker-planck", "stationary", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.stationary_weakFP_of_classical"]
challenge: "Challenges.MFG.Uniqueness.StationaryDensity"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d$ be a natural number, let $\nu \in \mathbb{R}$ (of any sign), let $D_p H_0 : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$ be any map, and let $u, m : \mathbb{R}^d \to \mathbb{R}$ be any functions. Write $D u(x)$ for the totalised gradient of $u$: the vector whose $i$-th entry is the derivative of $u$ at $x$ in the direction $e_i$ when $u$ is (Fréchet) differentiable at $x$, and $0$ when it is not (the [[Euclidean-Spatial-Gradient|spatial gradient]]). Nothing is assumed about $u$: it need not be differentiable, or even continuous. Define the drift field
$$
b(x) = D_p H_0(x, D u(x)), \qquad x \in \mathbb{R}^d.
$$
Assume that:
- $m$ is [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] and $m \in C^2(\mathbb{R}^d)$;
- each component $b_i$, $i \in \{1, \dots, d\}$, is [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] and belongs to $C^1(\mathbb{R}^d)$;
- for every $x \in \mathbb{R}^d$,
$$
-\nu \Delta m(x) - \sum_{i=1}^d \partial_i (m\, b_i)(x) = 0,
$$
where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]] and $\partial_i$ is the $i$-th [[Smooth-Periodic-Function|coordinate partial derivative]].

Then for every [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] test function $\varphi \in C^2(\mathbb{R}^d)$, integrating over the [[Torus-Measure|unit cell]] $(0, 1]^d$,
$$
\int_{(0,1]^d} m(x)\Bigl(-\nu \Delta \varphi(x) + \sum_{i=1}^d b_i(x) \, \partial_i \varphi(x)\Bigr)\, dx = 0.
$$

Since the hypotheses and the conclusion involve $D_p H_0$ and $u$ only through $b$, this is exactly the statement for an arbitrary $C^1$ periodic vector field $b$: every such field has this form (take $u = 0$ and $D_p H_0(x, p) = b(x)$), and the hypotheses ask nothing else of $u$ or $D_p H_0$. It says: a $C^2$ periodic classical solution of the stationary transport equation $-\nu \Delta m - \operatorname{div}(m b) = 0$ with a $C^1$ periodic drift is a weak solution. The notation $D_p H_0(x, D u(x))$ records the intended use, where $u$ is a $C^2$ solution of a Hamilton–Jacobi equation and $D u$ is its genuine gradient; the lemma itself does not require that, and when $u$ is not differentiable $D u$ is not a gradient at all (see Fidelity).

## Why it matters

It bridges pointwise classical solutions of the stationary Fokker–Planck equation, with drift $D_p H_0(x, D u)$, to the weak test-function formulation used by [[Stationary-Lasry-Lions-Pairing]] and [[Stationary-MFG-Unique-Density]].

## Proof idea

Multiply the pointwise Fokker–Planck identity by $\varphi$ and integrate over $(0,1]^d$. Apply [[Periodic-Cell-Laplacian-IBP-C2]] twice to move the Laplacian from $m$ onto $\varphi$, and apply periodic $C^1$ cell integration by parts to each flux coordinate $m\, b_i$, which is $C^1$ and periodic. Boundary terms cancel by periodicity, and no sign of $\nu$, positivity of $m$ or normalization of its mass is used.

## Fidelity

**Project lemma.** No source prints this statement. It is the standard integration by parts that turns the classical stationary Fokker–Planck equation into its weak form, a step toward uniqueness for the stationary system of Gomes, Pimentel, and Voskanyan (2016), equation (1.3), printed p. 9 (`literature/books/GomesPimentelVoskanyan2016.pdf`), in the introduction to Chapter 1, before §1.1 (the earlier locator "§1.1.1" was wrong), and for the representative stationary MFG target of `plan.md` §14. GPV's (1.3) is the system $\frac{|Du|^2}{2} + V(x) = \epsilon \Delta u + F(x, m) + \overline H$, $-\operatorname{div}(m Du) = \epsilon \Delta m$ on $\mathbb{T}^d$, with $\epsilon \ge 0$, $m \ge 0$ and $\int m = 1$; the book does not state the classical-to-weak implication as a result. This note does not count toward that book's coverage.

**The drift is any $C^1$ periodic field.** The Lean statement does not assume $u$ differentiable, so $D u$ is the totalised gradient, $0$ in each direction where $u$ has no Fréchet derivative, and the lemma is really about the field $b(x) = D_p H_0(x, D u(x))$, which is assumed $C^1$ and periodic. For example, in dimension one let $u(x) = 1$ for rational $x$ and $u(x) = 0$ otherwise, $D_p H_0(x, p) = p$, $m = 1$, $\nu = 1$. This $u$ is periodic and nowhere differentiable, so its totalised gradient is $0$ everywhere and $b = 0$; every hypothesis holds and the conclusion reads $0 = 0$, although $u$ has no gradient anywhere. This is not a false statement, since the conclusion is about $b$, but it shows that the hypotheses do not make $D u$ a genuine gradient, and nothing here should be read as a statement about the Hamilton–Jacobi equation for $u$. In the theorems that use this lemma, such as [[Stationary-MFG-Unique-Density]], $u$ is $C^2$ and $D u$ is its genuine gradient.

Other differences from the source's setting: $D_p H_0$ is an arbitrary map, not the momentum gradient of a Hamiltonian (in (1.3) the drift is $D u$, from $H = |p|^2/2$); $\nu$ may be any real number, while the source's diffusion coefficient is $\epsilon \ge 0$ (the integration by parts is linear in $\nu$ and needs no sign); and $m$ need not be nonnegative or have mass $1$.

Vacuity check: `ContDiff ℝ 2 m`, `ContDiff ℝ 2 φ` and the $C^1$ hypothesis on each $b_i$ make every derivative of $m$, $\varphi$ and $m b_i$ in the hypotheses and the conclusion genuine and continuous, so all integrals over `euclideanCell d` are genuine integrals of bounded continuous functions; the only totalised derivative is $D u$, discussed above. The hypotheses are satisfiable without any junk value, for instance with $m = 1$, $u = 0$, $D_p H_0 = 0$, or, with a genuine gradient, by $\nu = 1$, $D_p H_0(x, p) = p$, any $C^2$ periodic $u$ and $m = e^{-u}$, for which the flux $\nabla m + m D u$ vanishes identically (no Lean example). The challenge target is in `Challenges/MFG/Uniqueness/StationaryDensity.lean`; its docstring gives the locator "eq. (1.3), printed p. 9", which is correct.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.StationaryDensity`

**Lean:** `MFG.Uniqueness.stationary_weakFP_of_classical`, in `MFG.Uniqueness.StationaryDensity`

```lean
MFG.Uniqueness.stationary_weakFP_of_classical {d : ℕ} (ν : ℝ)
  (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (u m : EuclideanSpace ℝ (Fin d) → ℝ) (hm_per : AnalysisBase.Domains.IsPeriodic m)
  (hm_reg : ContDiff ℝ 2 m)
  (hDpH₀_per :
    ∀ (i : Fin d),
      AnalysisBase.Domains.IsPeriodic fun x => (DpH₀ x (MFG.Uniqueness.spatialGrad u x)).ofLp i)
  (hDpH₀_c1 : ∀ (i : Fin d), ContDiff ℝ 1 fun x => (DpH₀ x (MFG.Uniqueness.spatialGrad u x)).ofLp i)
  (hFP_classical :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ν * MFG.Uniqueness.spatialLaplacian m x -
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (fun y => m y * (DpH₀ y (MFG.Uniqueness.spatialGrad u y)).ofLp i) x =
        0)
  (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ_per : AnalysisBase.Domains.IsPeriodic φ)
  (hφ_reg : ContDiff ℝ 2 φ) :
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      m x *
        (-ν * MFG.Uniqueness.spatialLaplacian φ x +
          ∑ i,
            (DpH₀ x (MFG.Uniqueness.spatialGrad u x)).ofLp i *
              AnalysisBase.Domains.partialDeriv i φ x) =
    0
```

**Proof record:** [[Stationary-Weak-Fokker-Planck-Of-Classical.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
