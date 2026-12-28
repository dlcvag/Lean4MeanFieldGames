---
type: "theorem"
title: "Riesz representation of locally bounded vector functionals by a Radon measure and a unit density"
summary: "A linear functional on compactly supported continuous vector fields that is bounded on the fields supported in each compact set is integration against a regular measure of a field of unit vectors, and the measure of an open set is the supremum of the functional over fields of norm at most one supported in it; the pair is unique."
tags: ["analysis", "functional-analysis", "measure-theory"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.riesz_representation_radon", "AnalysisBase.FunctionalAnalysis.riesz_representation_radon_locallyCompact", "AnalysisBase.FunctionalAnalysis.riesz_representation_unique"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.LocalVectorRiesz"
task: ""
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Write $\mathbb E^k=\mathbb R^k$ with its Euclidean norm and inner product, and $C_c(X;\mathbb E^m)$ for the real vector space of continuous maps $X\to\mathbb E^m$ with compact support, for a topological space $X$. A *regular* measure on a topological space with its Borel $\sigma$-algebra is one that is finite on compact sets, outer regular on Borel sets, and inner regular on open sets with respect to compact sets (regularity in the sense of Mathlib).

**Existence, on $\mathbb R^n$.** Let $n,m\in\mathbb N$ and let $L:C_c(\mathbb E^n;\mathbb E^m)\to\mathbb R$ be linear. Assume that for every compact $K\subseteq\mathbb R^n$ there is a real number $C_K$ such that $L(f)\le C_K$ for all $f\in C_c(\mathbb E^n;\mathbb E^m)$ with $|f(x)|\le1$ for all $x$ and $\operatorname{spt}f\subseteq K$ (here $\operatorname{spt}f$ is the closure of $\{f\ne0\}$). Then there are a regular measure $\mu$ on the Borel sets of $\mathbb R^n$ and a map $\sigma:\mathbb R^n\to\mathbb E^m$ such that

* $\sigma$ is $\mu$-almost everywhere equal to a strongly measurable map, and $|\sigma(x)|=1$ for $\mu$-almost every $x$;
* for every $f\in C_c(\mathbb E^n;\mathbb E^m)$ the function $x\mapsto f(x)\cdot\sigma(x)$ is $\mu$-integrable and $L(f)=\int f\cdot\sigma\,d\mu$;
* for every open $V\subseteq\mathbb R^n$,
$$\mu(V)=\sup\{L(g)\mid g\in C_c(\mathbb E^n;\mathbb E^m),\ |g|\le1,\ \operatorname{spt}g\subseteq V\}\in[0,\infty],$$
where the supremum is in $[0,\infty]$ and is taken of $\max(L(g),0)$ (the zero field is allowed, so it is at least $0$).

**Existence, on a locally compact space.** The same statement holds with $\mathbb R^n$ replaced by any topological space $X$ that is Hausdorff, locally compact and second countable, with its Borel $\sigma$-algebra. For $X=U$ an open subset of $\mathbb R^n$ this is the form used for [[BV-Loc-Structure-Theorem]]. The case $X=\mathbb R^n$ is the first statement, and the Lean proves it by this one.

**Uniqueness.** Let $L$ be linear on $C_c(\mathbb E^n;\mathbb E^m)$, with no bound assumed. Let $\mu,\mu'$ be Borel measures on $\mathbb R^n$ that are finite on compact sets, and let $\sigma,\sigma'$ be $\mu$-, respectively $\mu'$-almost everywhere strongly measurable with $|\sigma|=1$ $\mu$-a.e. and $|\sigma'|=1$ $\mu'$-a.e. If $L(f)=\int f\cdot\sigma\,d\mu=\int f\cdot\sigma'\,d\mu'$ for all $f\in C_c(\mathbb E^n;\mathbb E^m)$, where the integrals are the Bochner integrals (which exist for every $f$, since $f\cdot\sigma$ is bounded by $\sup|f|$ and supported in the compact set $\operatorname{spt}f$), then $\mu=\mu'$ and $\sigma=\sigma'$ $\mu$-almost everywhere.

## Why it matters

It is the representation step of the structure theorem for functions of locally bounded variation, [[BV-Loc-Structure-Theorem]], where the functional is $\varphi\mapsto-\int_Uf\,\operatorname{div}\varphi\,dx$ and its bound on each compact subset is the local finiteness of the variation. The formula for $\mu(V)$ identifies the variation measure with the variation of the function. Uniqueness makes the pair, and hence the variation measure $\|Df\|$ of the book, a function of $f$.

## Proof idea

The proof is the book's in outline, with three departures that are named here and in the module docstrings. It is carried out once, for a general second countable locally compact Hausdorff space $X$, and the statement on $\mathbb R^n$ is the case $X=\mathbb E^n$.

1. *The variation functional* (book, Steps 4 and 5). For $f\in C_c(X;\mathbb R_{\ge0})$ put $\lambda(f)=\sup\{|L(g)|:|g|\le f\}$. It is finite, since such $g$ are supported in $\operatorname{spt}f$ and bounded by $\sup f$, and the local bound with $g\mapsto\pm g$ gives $|L(g)|\le C_K\sup f$. It is additive: if $g_1,g_2$ are as in the book, then $L(g_1+g_2)$ is at most $\lambda(f_1+f_2)$, and a field $g$ with $|g|\le f_1+f_2$ splits as $g=g_1+g_2$ with $g_i=f_ig/(f_1+f_2)$ (zero where $f_1+f_2=0$). Hence $\lambda$ is an $\mathbb R_{\ge0}$-linear map on $C_c(X;\mathbb R_{\ge0})$.
2. *The measure* (departure 1). The book builds $\mu$ on open sets by $\mu(V)=\sup\{L(g)\}$, checks with Carathéodory's criterion that it is a Radon measure (Claims 1 and 2), and then proves $\lambda(f)=\int f\,d\mu$ (Claim 4). The Lean takes instead $\mu$ to be Mathlib's Riesz–Markov–Kakutani measure of the positive functional $\lambda$ (`NNRealRMK.rieszMeasure`). It is regular and satisfies $\int f\,d\mu=\lambda(f)$ at once. The formula for $\mu(V)$ on open sets is then proved from the inner regularity of $\mu$ on open sets, Urysohn functions, and the definition of $\lambda$. From $\lambda(|g|)=\int|g|\,d\mu$ one gets $|L(g)|\le\int|g|\,d\mu$.
3. *The density* (departure 2, Claim 5). For each standard basis vector $e_j$ the functional $g\mapsto L(g\,e_j)$ on $C_c(X)$ is dominated by the $L^1(\mu)$ norm. It is extended to $L^1(\mu)$ by the Hahn–Banach theorem. Since $\mu$ is $\sigma$-finite ($X$ is $\sigma$-compact and $\mu$ is finite on compact sets), the library's duality $(L^1)^*=L^\infty$ for $\sigma$-finite measures (`AnalysisBase.Lp.exists_representer_of_sigmaFinite`) represents it by $\sigma_j\in L^\infty(\mu)$. Then $\sigma=\sum_j\sigma_je_j$. The book says only that the functional is extended to $L^1$, so this is the same step with the extension made explicit.
4. *The density has norm one* (departure 3, Claim 6). The book approximates $\sigma/|\sigma|$ by continuous fields using Theorem 1.15 (Lusin). The Lean uses the density of $C_c$ in $L^1(\mu)$ instead. The inequality $|L(g)|\le\int|g|\,d\mu$ gives $|\sigma|\le1$ a.e.: it is extended from $C_c$ to all of $L^1(\mu)$ and applied to $1_s\sigma/|\sigma|$. The inequality $\int f\,d\mu=\lambda(f)\le\int f|\sigma|\,d\mu$ for $f\ge0$ gives $|\sigma|\ge1$ a.e. Together $\int_s|\sigma|\,d\mu=\mu(s)$ for measurable $s$ of finite measure, hence $|\sigma|=1$ a.e. A radial retraction onto the closed unit ball keeps approximating fields of norm at most one.
5. *Uniqueness* (not in the book). For a pair $(\mu,\sigma)$ with $|\sigma|=1$ a.e. and $\mu$ finite on compact sets, $\mu(V)=\sup\{\int g\cdot\sigma\,d\mu:|g|\le1,\operatorname{spt}g\subseteq V\}$ for open $V$, from the representation alone: each term $\int g\cdot\sigma\,d\mu$ is at most $\int_V|\sigma|\,d\mu=\mu(V)$, and the converse approximates a cut-off of $\sigma$ in $L^1(\mu)$ by fields of norm at most one, as in step 4. So $\mu$ and $\mu'$ agree on open sets. On $\mathbb R^n$ a Borel measure finite on compact sets is regular (Mathlib), so outer regularity gives $\mu=\mu'$ on all Borel sets. Then $\int h\cdot(\sigma-\sigma')\,d\mu=0$ for all $h\in C_c$, and the density of $C_c$ in $L^1(\mu)$ gives $\sigma=\sigma'$ a.e.

## Fidelity

Evans–Gariepy, revised edition, Theorem 1.38 and Definition 1.30, printed p. 59, with the proof on pp. 60–64 (Steps 1–8, ending at the top of p. 64). The printed theorem is for $L:C_c(\mathbb R^n;\mathbb R^m)\to\mathbb R$ with the bound $(\star)$ for each compact $K$, and concludes that there are a Radon measure $\mu$ on $\mathbb R^n$ and a $\mu$-measurable $\sigma$ with $|\sigma|=1$ $\mu$-a.e. and $L(f)=\int f\cdot\sigma\,d\mu$. Definition 1.30, printed right after it, gives $\mu(V)$ for open $V$ by the supremum above. Differences:

* *Radon.* The book's Definition 1.9(iii), printed p. 9, is a Borel regular measure on $\mathbb R^n$ that is finite on compact sets. The Lean concludes that $\mu$ is regular in Mathlib's sense (finite on compact sets, outer regular, inner regular on open sets). On $\mathbb R^n$ every Borel measure that is finite on compact sets is regular in this sense, so this is the book's condition up to the difference between a measure defined on all subsets and its restriction to the Borel sets. On a general $X$ the statement is for Mathlib's regular measures.
* *Measurability of $\sigma$.* "$\mu$-measurable" is rendered as almost-everywhere strong measurability, which for the finite-dimensional target $\mathbb E^m$ is equivalent.
* *Integrability.* The Lean states that $f\cdot\sigma$ is integrable, so that the integral is not a junk value. The book does not say it, but it follows from $|\sigma|=1$ a.e. and the compact support of $f$.
* *Bound.* The hypothesis is the one-sided $L(f)\le C_K$, the printed sup of $L(f)$ without absolute value. It is equivalent to the bound on $|L(f)|$, by $f\mapsto-f$. The formula for $\mu(V)$ uses the same one-sided supremum as the book, in $[0,\infty]$ with $\max(\cdot,0)$.
* *The formula for $\mu(V)$.* In the book it is Definition 1.30 and the definition of $\mu$ in Step 1. In the Lean it is a conclusion, proved for every open $V$ (including those of infinite measure) from the measure obtained by Riesz–Markov–Kakutani.
* *Edge cases.* $n=0$ and $m=0$ are allowed. For $m=0$, $C_c(\mathbb E^n;\mathbb E^0)$ is $\{0\}$, the only measure with $|\sigma|=1$ a.e. is $\mu=0$ (as $\sigma=0$), and the formula gives $\mu(V)=0$.
* *The locally compact form* is not in the book. The book applies Theorem 1.38 on an open set $U$ in the proof of Theorem 5.1 (printed p. 195, "the Riesz Representation Theorem now completes the proof") although the theorem is stated for $\mathbb R^n$. The Lean states and proves it for $X$ second countable, locally compact and Hausdorff, and recovers the printed statement as the case $X=\mathbb E^n$.
* *Uniqueness* is not stated in the book. The name "the variation measure associated with $L$" in Definition 1.30 presupposes it. The Lean statement assumes no bound on $L$ (it follows from the representation) and no regularity of $\mu,\mu'$ (it holds automatically on $\mathbb R^n$).
* *The proof* departs from the book at three points, listed above: the measure from Mathlib's Riesz–Markov–Kakutani theorem instead of Claims 1, 2 and the first part of Claim 4; the density from Hahn–Banach and $(L^1)^*=L^\infty$ for the book's "extend" in Claim 5; and the density of $C_c$ in $L^1$ instead of Theorem 1.15 in Claim 6. The additivity of $\lambda$ (Claim 3) is the book's.

*Relation to [[Vector-Riesz-Representation]] and [[Vector-Riesz-Test-Fields]].* Those notes treat the finite case: a functional on the *bounded* continuous fields with a single global bound $C$, and a finite vector measure $D$ of total variation at most $C$ (and, for the second, equal to the norm), represented only on the fields $\varphi\,e_i$ of one component. Here the bound depends on the compact set, so $\mu$ may have infinite mass (the functional $f\mapsto\int f\,dx$ on $C_c(\mathbb R;\mathbb R)$ is represented by Lebesgue measure); the target dimension $m$ is independent of $n$; the representation holds on all of $C_c(\mathbb E^n;\mathbb E^m)$ and has the polar form $\sigma\mu$ with $|\sigma|=1$ and the formula for $\mu(V)$; the space may be a general locally compact space. The proofs differ: there the functional is extended positively to the product of $\mathbb R^d$ with the closed unit ball and the scalar Riesz–Markov–Kakutani theorem is applied; here the variation functional $\lambda$ of the book is the positive functional and the density comes from the duality of $L^1$. Neither statement is derived from the other in the Lean. The finite statements are the special case with a global bound, but passing from a functional on $C_b$ to its restriction to $C_c$ and back is not formalized.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.LocalVectorRiesz`

**Lean:** `AnalysisBase.FunctionalAnalysis.riesz_representation_radon`, in `AnalysisBase.FunctionalAnalysis.LocalVectorRiesz`

```lean
AnalysisBase.FunctionalAnalysis.riesz_representation_radon {n m : ℕ}
  (L :
    CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] ℝ)
  (hL :
    ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K →
        ∃ C,
          ∀
            (f :
              CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n))
                (EuclideanSpace ℝ (Fin m))),
            (∀ (x : EuclideanSpace ℝ (Fin n)), ‖f x‖ ≤ 1) → tsupport ⇑f ⊆ K → L f ≤ C) :
  ∃ μ σ,
    μ.Regular ∧
      MeasureTheory.AEStronglyMeasurable σ μ ∧
        (∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂μ, ‖σ x‖ = 1) ∧
          (∀
              (f :
                CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n))
                  (EuclideanSpace ℝ (Fin m))),
              MeasureTheory.Integrable (fun x => inner ℝ (f x) (σ x)) μ ∧
                L f = ∫ (x : EuclideanSpace ℝ (Fin n)), inner ℝ (f x) (σ x) ∂μ) ∧
            ∀ (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → μ V = ⨆ g, ENNReal.ofReal (L ↑g)
```

**Proof record:** [[Riesz-Representation-Locally-Bounded.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
