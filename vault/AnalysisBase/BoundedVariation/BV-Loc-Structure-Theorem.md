---
type: "theorem"
title: "Structure theorem for functions of locally bounded variation"
summary: "A function of locally bounded variation on an open set has a derivative given by a Radon measure on the set and a unit density, whose measure of an open set is the variation, and the pair is unique."
tags: ["analysis", "bounded-variation", "measure-theory"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bvLoc_iff_memBV", "AnalysisBase.BoundedVariation.bvLoc_structure", "AnalysisBase.BoundedVariation.bvLoc_structure_unique"]
challenge: "Challenges.AnalysisBase.BoundedVariation.StructureTheorem"
task: ""
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Use the notation of [[Bounded-Variation]]. Let $d\in\mathbb N$, $E=\mathbb R^d$ with the Euclidean norm and Lebesgue measure, and $U\subseteq E$ open. For an open $V\subseteq E$ and $f:E\to\mathbb R$, a *unit test field in $V$* is a $C^1$ map $\varphi:E\to E$ with compact support, $\operatorname{spt}\varphi\subseteq V$ and $|\varphi(x)|\le1$ for all $x$. Write
$$V_V(f)=\sup_\varphi\max\Bigl(\int_Vf\,\operatorname{div}\varphi\,dx,\,0\Bigr)\in[0,\infty],$$
the supremum over unit test fields in $V$, and say $f$ is BV on $V$, written $\mathrm{MemBV}(V,f)$, when $f$ is Lebesgue integrable on $V$ and $V_V(f)<\infty$. An open $V$ is *compactly inside* $U$ when its closure is compact and contained in $U$.

**(a) $BV_{\rm loc}$ in two readings.** For $U$ open and any $f:E\to\mathbb R$, the following are equivalent: (i) $f$ is locally integrable on $U$ (every point of $U$ has a neighbourhood in $U$ on which $f$ is integrable), and for every open $V$ compactly inside $U$ there is a real $C$ with $\int_Vf\,\operatorname{div}\varphi\,dx\le C$ for all unit test fields $\varphi$ in $V$; (ii) $\mathrm{MemBV}(V,f)$ for every open $V$ compactly inside $U$.

**(b) Structure theorem.** Let $U$ be open and let $f:E\to\mathbb R$ satisfy $\mathrm{MemBV}(V,f)$ for every open $V$ compactly inside $U$. Then there are a Borel measure $\mu$ on $E$ and a map $\sigma:E\to E$ such that

* $\mu(E\setminus U)=0$, and $\mu(K)<\infty$ for every compact $K\subseteq U$;
* $\sigma$ is $\mu$-almost everywhere equal to a strongly measurable map, and $|\sigma(x)|=1$ for $\mu$-almost every $x$;
* for every $C^1$ map $\varphi:E\to E$ with compact support and $\operatorname{spt}\varphi\subseteq U$, the function $x\mapsto\varphi(x)\cdot\sigma(x)$ is $\mu$-integrable and
$$\int_Uf\,\operatorname{div}\varphi\,dx=-\int_E\varphi\cdot\sigma\,d\mu;$$
* for every open $V\subseteq U$ (not only those compactly inside $U$), $\mu(V)=V_V(f)$, as elements of $[0,\infty]$.

**(c) Uniqueness.** Let $U$ be open and $f$ locally integrable on $U$. Suppose $(\mu,\sigma)$ and $(\mu',\sigma')$ both satisfy the first three bullets of (b), each with its own measure, that is: $\mu(E\setminus U)=0=\mu'(E\setminus U)$; both measures finite on compact subsets of $U$; $\sigma,\sigma'$ almost everywhere strongly measurable for $\mu,\mu'$ respectively, with $|\sigma|=1$ $\mu$-a.e. and $|\sigma'|=1$ $\mu'$-a.e.; and both give the integration by parts formula $\int_Uf\operatorname{div}\varphi\,dx=-\int\varphi\cdot\sigma\,d\mu=-\int\varphi\cdot\sigma'\,d\mu'$ for all $C^1$ fields $\varphi$ with compact support in $U$ (integrals over $E$ with respect to $\mu$, $\mu'$ as written, Bochner integrals). Then $\mu=\mu'$ and $\sigma=\sigma'$ $\mu$-almost everywhere. (Local integrability of $f$ is assumed as in the setting of the book; the proof does not use it.)

## Why it matters

This is the entry point of the theory of $BV_{\rm loc}$: the weak derivative of $f$ is the vector-valued Radon measure $[Df]=\sigma\mu$, written $\|Df\|\sigma$ in the book, and $\mu=\|Df\|$ is the variation measure. The Lebesgue decomposition of this measure is in [[BV-Loc-Lebesgue-Decomposition]], and its agreement with the finite theory of [[BV-Derivative]] and [[BV-Derivative-Uniqueness-And-Mass]] is in [[BV-Loc-Gradient-Agreement]]. The Riesz theorem it needs is [[Riesz-Representation-Locally-Bounded]]. Uniqueness is what allows one to speak of *the* variation measure of $f$.

## Proof idea

(a) For (i)$\Rightarrow$(ii): $V$ is compactly inside $U$, so $f$ is integrable on the compact set $\overline V$, hence on $V$, and the real bound $C$ bounds the supremum, which is therefore finite. For (ii)$\Rightarrow$(i): a small ball around a point of $U$ has its closure compactly inside $U$, so $f$ is integrable on it, and $C=V_V(f)$ (as a real number) is a bound.

(b) The proof follows the book's proof (printed p. 195), applied on the locally compact space $U$ with its subspace topology.

1. *The functional* (book, Step 1). On the $C^1$ fields with compact support in $U$, regarded as a subspace of $C_c(U;\mathbb E^d)$ by restriction, put $\Lambda(\varphi)=-\int_Uf\operatorname{div}\varphi\,dx$. It is well defined because $f$ is integrable on the compact support of $\varphi$ and $\operatorname{div}\varphi$ is bounded. If $K\subseteq U$ is compact, choose an open $V$ with $K\subseteq V$ compactly inside $U$. For fields supported in $K$ with sup norm at most $M$, rescaling to a unit test field gives $|\Lambda(\varphi)|\le M\,V_V(f)$, with $V_V(f)$ finite. This is the local bound $(\star)$.
2. *The extension* (book, Step 2). Every $g\in C_c(U;\mathbb E^d)$ supported in a compact $K$ is a uniform limit of $C^1$ fields with supports in one compact subset of $U$ (mollification, `exists_contDiff_approx`). A general lemma, stated for any locally compact Hausdorff $X$, a subspace $T\subseteq C_c(X;F)$ and a locally bounded linear functional on $T$ with this density property, extends the functional to $C_c(X;F)$ with the same local bounds, as the limit along approximating sequences, independent of the sequence by the bound. This is the book's definition of $\bar L$, in a general form.
3. *Riesz on $U$* (book, last sentence of the proof). The locally compact form of [[Riesz-Representation-Locally-Bounded]] is applied on $X=U$, giving a regular measure $\mu_U$ on $U$ and a density $\sigma_U$. The measure is carried to $E$ as the image of $\mu_U$ under the inclusion $U\to E$ (a measurable embedding since $U$ is open), and $\sigma$ is $\sigma_U$ extended by $0$ (after taking a strongly measurable representative). Then $\mu(E\setminus U)=0$, and a compact $K\subseteq U$ is compact in $U$, so $\mu(K)<\infty$.
4. *The integration by parts formula.* For $\varphi\in C^1$ with compact support in $U$, the restriction of $\varphi$ to $U$ lies in the subspace of step 1, so $\int\varphi\cdot\sigma\,d\mu=\bar L(\varphi)=\Lambda(\varphi)=-\int_Uf\operatorname{div}\varphi\,dx$, and integrability is part of the Riesz conclusion.
5. *The variation formula.* For open $V\subseteq U$, $\mu(V)$ is the supremum of $\bar L(g)$ over $g\in C_c(U;\mathbb E^d)$ with $|g|\le1$ and $\operatorname{spt}g\subseteq V$. A unit test field $\varphi$ in $V$ gives the competitor $-\varphi$ with $\bar L(-\varphi)=\int_Vf\operatorname{div}\varphi$, so $V_V(f)\le\mu(V)$. Conversely, if $V_V(f)<\infty$ and $g$ is such a field, take a compact $K\subseteq V$ containing $\operatorname{spt}g$ and, for $\varepsilon>0$, a $C^1$ field $g'$ supported in $K$ with $|g-g'|\le\varepsilon$ (density again). Then $g'/(1+\varepsilon)$ is a unit test field in $V$, so $\bar L(g')\le(1+\varepsilon)V_V(f)$, and the local bound gives $|\bar L(g-g')|\le C_K\varepsilon$. Letting $\varepsilon\to0$ gives $\bar L(g)\le V_V(f)$. If $V_V(f)=\infty$ the inequality $\mu(V)\le V_V(f)$ is trivial.

(c) For each pair, $g\mapsto\int\tilde g\cdot\sigma\,d\mu$ (with $\tilde g$ the extension by zero of $g\in C_c(U;\mathbb E^d)$) is a linear functional on $C_c(U;\mathbb E^d)$. The two functionals agree on the $C^1$ fields, because both equal $-\int_Uf\operatorname{div}\varphi\,dx$, and, since both measures are finite on compact sets, they agree on all of $C_c(U;\mathbb E^d)$ by uniform approximation. The uniqueness half of [[Riesz-Representation-Locally-Bounded]], applied on $X=U$ to the measures $\mu|_U,\mu'|_U$ (comaps along the inclusion), gives equality of the restrictions and $\sigma=\sigma'$ a.e. Since neither measure charges $E\setminus U$, $\mu=\mu'$.

## Fidelity

Evans–Gariepy, revised edition, Definitions 5.1 and 5.2 and Theorem 5.1, printed pp. 194–195, with the notation and Remarks (i)–(iii) on pp. 196–197.

*Definition 5.2(i) (printed p. 194).* The book: $f\in L^1_{\rm loc}(U)$ and, for each open $V\subset\subset U$, $\sup\{\int_Vf\operatorname{div}\phi\,dx\mid\phi\in C^1_c(V;\mathbb R^n),|\phi|\le1\}<\infty$. The Lean has $\mathrm{MemBV}(V,f)$ for each open $V$ with compact closure inside $U$, where the test fields are $C^1$ maps on all of $E$ with compact support inside $V$ (the book's $C^1_c(V;\mathbb R^n)$ extended by zero), $|\varphi|$ is the Euclidean norm, and the supremum is the sup of $\max(\cdot,0)$ in $[0,\infty]$. Part (a) proves that this is the book's definition, with the integrability on $V$ coming from local integrability. The function is defined on $E$ and not on $U$, but only its values on $U$ enter any hypothesis or conclusion.

*Theorem 5.1 (printed pp. 194–195).* The book: for $f\in BV_{\rm loc}(U)$ there are a Radon measure $\mu$ on $U$ and a $\mu$-measurable $\sigma:U\to\mathbb R^n$ with (i) $|\sigma|=1$ $\mu$-a.e. and (ii) $\int_Uf\operatorname{div}\phi\,dx=-\int_U\phi\cdot\sigma\,d\mu$ for all $\phi\in C^1_c(U;\mathbb R^n)$. Differences:

* The book defines Radon measures only on $\mathbb R^n$ (Definition 1.9(iii), printed p. 9) and does not define a Radon measure on $U$. The Lean reads it as a Borel measure on $E$ with $\mu(E\setminus U)=0$ and $\mu(K)<\infty$ for compact $K\subseteq U$. Regularity is not part of the conclusion: it holds automatically for a Borel measure on $U$ that is finite on compact sets (Mathlib), and the proof in fact obtains it.
* $\sigma$ is defined on $E$ and is determined only $\mu$-a.e., so its values off $U$ are irrelevant. "$\mu$-measurable" is rendered as a.e. strong measurability.
* The integral on the right of (ii) is over $E$ rather than $U$, which is the same since $\mu(E\setminus U)=0$. The Lean also concludes that $\varphi\cdot\sigma$ is $\mu$-integrable, which the book leaves implicit.
* The conclusion that $\mu(V)=V_V(f)$ for open $V\subseteq U$ is *Remark (iii)* (printed p. 197) and not part of the printed theorem. The remark has it for each open $V\subset\subset U$, "from the proof of the Riesz Representation Theorem 1.38", with the supremum over $C^1_c$ fields, while Definition 1.30 takes it over $C_c$ fields. The Lean proves it for *every* open $V\subseteq U$, with values in $[0,\infty]$ (including $V=U$ and $V$ of infinite variation), and so it also covers *Remark (ii)* (printed p. 197): for $f\in BV_{\rm loc}(U)\cap L^1(U)$, $f\in BV(U)$ iff $\mu(U)<\infty$. The passage from $C_c$ to $C^1_c$ is by uniform approximation, in step 5; the book does not spell it out.
* *Remark (iii) also states* $\|\partial E\|(V)$ for sets of locally finite perimeter; that is not formalized here. Its second displayed formula has a spurious $f$ in the integrand, recorded as row 2 of `paper_registry/misprints/EvansGariepy2015.md`. It does not affect the formula for $\|Df\|(V)$ that is used.
* Step 2 of the book's proof ("Select any compact set $K\subset U$ ...", printed p. 195) defines $\bar L$ by limits along sequences of $C^1$ approximations. The Lean proves the same extension in a general lemma, uses its local bounds in place of the book's (⋆), and applies it as stated. The last sentence of the book's proof applies Theorem 1.38, stated for $\mathbb R^n$, to the open set $U$. The Lean uses the locally compact form of [[Riesz-Representation-Locally-Bounded]], which the book does not state, on $U$ itself and pushes the measure forward to $E$. This is a reading of the book's last sentence, not a difference in the result.
* The proof of the Riesz step departs from the book as described in [[Riesz-Representation-Locally-Bounded]] (Mathlib's Riesz–Markov–Kakutani measure; Hahn–Banach with $(L^1)^*=L^\infty$ for the density; density of $C_c$ in $L^1$ for $|\sigma|=1$).

*Uniqueness (c)* is not stated in the book. The notation $\|Df\|$ for the measure and $[Df]:=\|Df\|\sigma$ (Notation (i), printed p. 196) presupposes it. The Lean proves it for pairs satisfying the integration by parts formula for $C^1$ fields only (the hypotheses of the existence statement, not the variation formula), and the proof is the one above, by the density of the $C^1$ fields in $C_c$ and the uniqueness in the Riesz theorem, not the book's.

The cases $U=\emptyset$ and $d=0$ are allowed. For $U=\emptyset$ the measure is $0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.StructureTheorem`

**Lean:** `AnalysisBase.BoundedVariation.bvLoc_iff_memBV`, in `AnalysisBase.BoundedVariation.StructureTheorem`

```lean
AnalysisBase.BoundedVariation.bvLoc_iff_memBV {d : ℕ} {U : Set (AnalysisBase.BoundedVariation.E d)}
  (hU : IsOpen U) (f : AnalysisBase.BoundedVariation.E d → ℝ) :
  (MeasureTheory.LocallyIntegrableOn f U MeasureTheory.volume ∧
      ∀ (V : Set (AnalysisBase.BoundedVariation.E d)),
        IsOpen V →
          IsCompact (closure V) →
            closure V ⊆ U →
              ∃ C,
                ∀ (φ : AnalysisBase.BoundedVariation.UnitField d V),
                  ∫ (x : AnalysisBase.BoundedVariation.E d) in V,
                      f x * AnalysisBase.BoundedVariation.div φ.val x ≤
                    C) ↔
    ∀ (V : Set (AnalysisBase.BoundedVariation.E d)),
      IsOpen V → IsCompact (closure V) → closure V ⊆ U → AnalysisBase.BoundedVariation.MemBV V f
```

**Proof record:** [[BV-Loc-Structure-Theorem.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
