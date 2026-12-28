---
type: "theorem"
title: "Poincare--Korn inequality for BD"
summary: "On a bounded connected Lipschitz domain in R^(n+1), a BD field is within a constant times its total deformation of a rigid displacement in L^((n+1)/n)."
tags: ["analysis", "bounded-variation", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bd_poincare_korn"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationLipschitz"
task: "BD-POINCARE-KORN"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded connected open set with Lipschitz boundary, in the sense of [[Lipschitz-Boundary]]. There is $C\ge0$ such that for every $u\in BD(\Omega)$, in the sense of [[Bounded-Deformation]], there is a rigid displacement $r$, in the sense of [[Rigid-Displacement]], with
$$
\lVert u-r\rVert_{L^{(n+1)/n}(\Omega)}\le C\,\lvert\varepsilon(u)\rvert(\Omega).
$$

For $n=0$ the exponent $(n+1)/n$ is $\infty$. Here $\mathbb R^{n+1}$ is the Euclidean space of [[Bounded-Variation]].

## Why it matters

It controls a BD field by its strain alone, modulo the kernel of $\varepsilon$, which is the coercivity needed for plasticity problems with traction or mixed boundary conditions.

## Proof idea

Temam and Strang's proof, p. 19, has three steps. First, Proposition 2.3: on the quotient of $BD(\Omega)$ by the rigid displacements, $\lvert\varepsilon(u)\rvert(\Omega)$ is a norm equivalent to the quotient BD norm. Its proof shows the quotient is complete for $\lvert\varepsilon(u)\rvert(\Omega)$, using [[BD-Kernel-Rigid-Displacements]] and that a distribution with measure strain on $\Omega$ is in $L^1(\Omega)$ (Theorem 2.1), and concludes by the closed graph theorem. Second, since the rigid displacements form a finite-dimensional space, the infimum over $r$ of $\lVert u-r\rVert_{BD}$ is attained, so $\lVert u-r\rVert_{BD}\le C\lvert\varepsilon(u)\rvert(\Omega)$ for some rigid $r$. Third, the continuous embedding $BD(\Omega)\subseteq L^{(n+1)/n}(\Omega)$, Proposition 1.2, which extends Strauss's inequality on the whole space; for $n=0$ it is the bound of an $L^1$ function on an interval by its variation. The first two steps can instead be done by contradiction from [[BD-Compact-Embedding]] and [[BD-Variation-Lower-Semicontinuity]], a deviation from the paper that the owner chose on 11 December 2026, since Theorem 2.1 is a regularity theorem the library does not have. The third step follows the paper's route: extend $u-r$ by zero, which gives a field of bounded deformation on $\mathbb R^{n+1}$ with compact support and $\lvert\varepsilon\rvert(\mathbb R^{n+1})\le C\lVert u-r\rVert_{BD(\Omega)}$ by the Gauss--Green formula of [[BD-Trace-Theorem]], then mollify, and pass to the limit with Fatou's lemma, since mollification does not increase the total deformation. What remains is Strauss's inequality $\lVert\varphi\rVert_{L^{N/(N-1)}}\le C\lVert\varepsilon(\varphi)\rVert_{L^1}$ for $C^1$ fields with compact support, $N=n+1$, proved by a Gagliardo-type argument in three steps. First, along each direction $v$, $\partial_v(\varphi\cdot v)=\varepsilon(\varphi)(v,v)$, so $\lvert\varphi(x)\cdot v\rvert\le\int\lvert\varepsilon(\varphi)(v,v)\rvert(x+tv)\,dt$. Second, take $2N-1$ directions on the moment curve, any $N$ of them independent; by compactness there is $c>0$ such that every $\varphi$ has $N$ of them with $\lvert\varphi\cdot v\rvert\ge c\lvert\varphi\rvert$, so $\lvert\varphi\rvert^{N/(N-1)}\le C\sum_B\prod_{v\in B}\lvert\varphi\cdot v\rvert^{1/(N-1)}$, the sum over the $N$-element subsets $B$. Third, for each $B$ change variables linearly to coordinates along $B$ and apply the Loomis--Whitney (grid-lines) inequality, Mathlib's `lintegral_prod_lintegral_pow_le`. For $n=0$ the first step alone gives the $L^\infty$ bound.

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. Proposition 2.4, p. 18, for $\Omega$ bounded with $C^1$ boundary: for every $u\in BD(\Omega)$ there is a rigid motion $r$ with $\lVert u-r\rVert_{L^{N/(N-1)}(\Omega)}\le c_2(\Omega)\sum_{i,j}\lVert\varepsilon_{ij}(u)\rVert_{M_1(\Omega)}$. The paper does not assume $\Omega$ connected, though its proof uses that the kernel is the finite-dimensional space of rigid motions, which holds only on connected sets; connectedness is assumed here, by the owner's ruling R21 in `pending_decisions.md` (10 December 2026), logged in `docs/SPEC_CHANGES.md`. On two disjoint balls, a field equal to different rigid displacements on each has zero deformation and is not a rigid displacement, so the inequality fails without it. The statement here assumes a Lipschitz boundary, weaker than $C^1$. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. The dimension is written $n+1$ because [[Lipschitz-Boundary]] is stated in that form. The statement is in every dimension. The plane, $n=1$, is the case that matters most for the project; a first proof may be restricted to it if the general case costs much more, and this note will then say so. The exponent is the paper's $N/(N-1)$ with $N=n+1$, as the owner ruled (R22, 10 December 2026), replacing the earlier $L^1$ form. The paper needs $N\ge2$ for the exponent to be finite; for $N=1$ the statement takes the exponent $\infty$, its limit, and stays true since a field of bounded deformation on an interval is a function of bounded variation. The proof replaces the paper's route to Proposition 2.3 (through Theorem 2.1 and the closed graph theorem) by an argument by contradiction from [[BD-Compact-Embedding]], [[BD-Variation-Lower-Semicontinuity]] and [[BD-Kernel-Rigid-Displacements]], by the owner's decision of 11 December 2026. Strauss's inequality is cited in the paper, as (1.23) for Proposition 1.2, without proof. Its original source is M. J. Strauss, *Variations of Korn's and Sobolev's inequalities*, in *Partial Differential Equations*, Proc. Sympos. Pure Math. 23, American Mathematical Society (1973), 207--214, proposed as `straussVariationsKornsSobolevs1973` in `bibliography/proposed.bib`, with a copy in `literature/papers/Strauss1973/`; page numbers are the volume's. Its Theorem 1, p. 207, states $\lVert u\rVert_{L^{p}(\Omega)}\le C\sum_{i,j}\lVert D_ju_i+D_iu_j\rVert_{L^1(\Omega)}$ with $p=n/(n-1)$ for $u\in H^{1,p}_0(\Omega)$ in $\mathbb R^n$, which is the inequality used here, with $N=n+1$ in place of its $n$. Its proof, pp. 208--209, is also of Gagliardo type: it integrates the strain along lines in the directions $(1,\dots,1)$, $e_k$ and $(1,\dots,1)-e_k$, bounds the sum of the components of $u$ by these line integrals, and multiplies the resulting line bounds. The argument here is not taken from it: its second step chooses a good basis among $2N-1$ directions. The proof here is the project's own Gagliardo-type argument, approved by the owner on 11 December 2026. The reference for the statement is J. Van Schaftingen, *Endpoint Sobolev inequalities for vector fields and cancelling operators*, arXiv:2305.00840 (2023), proposed as `vanschaftingenEndpointSobolevInequalities2023` in `bibliography/proposed.bib`, with a copy in `literature/papers/VanSchaftingen2023/`; the argument here does not follow that paper's proof, which goes through cocancelling operators. The paper sums the variations of the $\varepsilon_{ij}(u)$ where this note uses the Frobenius total variation; the two differ by factors depending only on $n$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationLipschitz`

**Lean:** `AnalysisBase.BoundedVariation.bd_poincare_korn`, in `AnalysisBase.BoundedVariation.DeformationLipschitz`

```lean
AnalysisBase.BoundedVariation.bd_poincare_korn {n : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
  (hc : IsConnected Ω) (hL : AnalysisBase.Domains.HasLipschitzBoundary Ω) :
  ∃ C,
    ∀ (u : AnalysisBase.BoundedVariation.E (n + 1) → AnalysisBase.BoundedVariation.E (n + 1)),
      AnalysisBase.BoundedVariation.MemBD Ω u →
        ∃ r,
          AnalysisBase.BoundedVariation.IsRigidMotion r ∧
            MeasureTheory.eLpNorm (u - r) ((↑n + 1) / ↑n) (MeasureTheory.volume.restrict Ω) ≤
              ↑C * AnalysisBase.BoundedVariation.deformationVariation Ω u
```

**Proof record:** [[BD-Poincare-Korn.proof]]

## Lean dependencies

- [[Bounded-Deformation]]
- [[Bounded-Variation]]
- [[Lipschitz-Boundary]]
- [[Rigid-Displacement]]
<!-- generated:end -->
