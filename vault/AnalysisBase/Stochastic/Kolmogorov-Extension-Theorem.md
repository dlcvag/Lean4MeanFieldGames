---
type: "theorem"
title: "Kolmogorov's extension theorem"
summary: "Probability measures on (ℝⁿ)^k given for all distinct times t₁, …, t_k of any parameter set, consistent under permuting and adding times, are the finite-dimensional distributions of a process; more generally, a projective family on finite subproducts of standard Borel spaces has a projective limit."
tags: ["analysis", "stochastic", "kolmogorov", "projective-limit", "oksendal"]
aliases: ["Oksendal Theorem 2.1.5", "Kolmogorov consistency theorem", "Daniell–Kolmogorov theorem"]
lean: ["AnalysisBase.Stochastic.exists_isProjectiveLimit", "AnalysisBase.Stochastic.exists_process_of_consistent"]
challenge: "Challenges.AnalysisBase.Stochastic.KolmogorovExtension"
task: "OKSENDAL-KOLMOGOROV-EXTENSION-THEOREM"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

1. *Projective families.* Let $\iota$ be any index set and $(X_i)_{i\in\iota}$ standard Borel spaces. For each finite $I\subseteq\iota$ let $P_I$ be a probability measure on $\prod_{i\in I}X_i$, such that for finite $J\subseteq I$ the image of $P_I$ under the restriction to the coordinates in $J$ is $P_J$. Then there is a probability measure $\mu$ on $\prod_{i\in\iota}X_i$, with its product $\sigma$-algebra, whose image under the restriction to $I$ is $P_I$ for every finite $I$.
2. *Øksendal's form.* Let $T$ be a set and $n\in\mathbb N$. For all distinct $t_1,\dots,t_k\in T$ let $\nu_{t_1,\dots,t_k}$ be a probability measure on $(\mathbb R^n)^k$, such that for all Borel sets $F_1,\dots,F_k\subseteq\mathbb R^n$
$$
\nu_{t_{\sigma(1)},\dots,t_{\sigma(k)}}(F_1\times\dots\times F_k)=\nu_{t_1,\dots,t_k}(F_{\sigma^{-1}(1)}\times\dots\times F_{\sigma^{-1}(k)})\tag{K1}
$$
for every permutation $\sigma$ of $\{1,\dots,k\}$, and
$$
\nu_{t_1,\dots,t_k}(F_1\times\dots\times F_k)=\nu_{t_1,\dots,t_k,t_{k+1},\dots,t_{k+m}}(F_1\times\dots\times F_k\times\mathbb R^n\times\dots\times\mathbb R^n)\tag{K2}
$$
for all distinct $t_{k+1},\dots,t_{k+m}\in T$ different from $t_1,\dots,t_k$. Then there are a probability space $(\Omega,\mathcal F,P)$ and a process $(X_t)_{t\in T}$ of measurable maps $X_t:\Omega\to\mathbb R^n$ such that
$$
\nu_{t_1,\dots,t_k}(F_1\times\dots\times F_k)=P[X_{t_1}\in F_1,\dots,X_{t_k}\in F_k]
$$
for all distinct $t_1,\dots,t_k\in T$ and all Borel sets $F_i$.

## Why it matters

It is the existence theorem for stochastic processes with prescribed finite-dimensional distributions, for any set of times, in particular for the uncountable $T=[0,\infty)$. Mathlib has the uniqueness of projective limits and products of measures over any index set, and TauCeti has the existence for a countable index set, which [[Brownian-Motion-Existence]] used at the dyadic times. Øksendal constructs Brownian motion with this theorem on p. 12; the project's construction needed only the countable case, followed by [[Kolmogorov-Continuity-Theorem]].

## Proof idea

1. *Projective families.* The sets that depend on finitely many coordinates through a measurable set, the measurable cylinders, form a ring, and $P$ defines an additive content on it, Mathlib's `projectiveFamilyContent`. By Carathéodory's theorem it extends to a measure on the product $\sigma$-algebra once it is $\sigma$-additive, that is, once its value on a decreasing sequence of cylinders with empty intersection tends to $0$. Such a sequence depends on countably many coordinates $u\subseteq\iota$ only. On $\prod_{i\in u}X_i$ the countable Kolmogorov extension theorem (TauCeti, through `Interface/`) gives a measure with the marginals $P_I$, $I\subseteq u$, so the content of the sequence is the measure of a decreasing sequence of sets with empty intersection, and tends to $0$. This adapts the proof of Mathlib's `piContent_tendsto_zero`, which builds products of measures over any index set the same way.
2. *Øksendal's form.* For a finite set $J$ of times, enumerate it and push $\nu$ of the enumeration forward to $\mathbb R^{n\cdot J}$. By (K1) the result doesn't depend on the enumeration, and by (K1) and (K2) these measures form a projective family: list the times of $J\subseteq I$ first in an enumeration of $I$, and drop the others by (K2). A measure on a finite product is determined by its values on boxes. Part 1 gives a measure $\mu$ on $(\mathbb R^n)^T$; take $\Omega=(\mathbb R^n)^T$, $P=\mu$ and $X_t(\omega)=\omega(t)$.

## Fidelity

Øksendal (6th edition), Theorem 2.1.5, printed p. 11: let $\nu_{t_1,\dots,t_k}$ be probability measures on $\mathbb R^{nk}$, one for each choice of $k\in\mathbb N$ and $t_1,\dots,t_k\in T$, that satisfy (K1) for all permutations $\sigma$ of $\{1,2,\dots,k\}$ and (K2) for all $m\in\mathbb N$. Then some process $\{X_t\}$ with values in $\mathbb R^n$, on some probability space $(\Omega,\mathcal F,P)$, has them as its laws: $\nu_{t_1,\dots,t_k}(F_1\times\dots\times F_k)=P[X_{t_1}\in F_1,\dots,X_{t_k}\in F_k]$ for all $t_i\in T$, $k\in\mathbb N$ and Borel sets $F_i$. Differences:

- *Distinct times.* Read literally, with times allowed to repeat, the theorem is false: $\nu_{s_1,\dots,s_k}=N(0,1)^{\otimes k}$ for every sequence of times satisfies (K1) and (K2), but the conclusion with $t_1=t_2=t$ and $F_1=F_2=[0,\infty)$ would give $P[X_t\ge0]=1/4$, while with $k=1$ it gives $1/2$. Both statements here take distinct times, as Kolmogorov's theorem is usually stated (for instance by Kallenberg, whom the book cites), and ask (K1), (K2) and the probability of $\nu$ for distinct times only. This is row 1 of the misprint list `paper_registry/misprints/Oksendal2003.md`, and the finding `OKS-KOLMOGOROV-DISTINCT-TIMES` of the record.
- $\mathbb R^{nk}$ is written $(\mathbb R^n)^k$, functions from $\{1,\dots,k\}$ to $\mathbb R^n$ (`Fin k → EuclideanSpace ℝ (Fin n)`), and the times as a map from $\{1,\dots,k\}$ to $T$, one-to-one. $P$ is a probability measure and each $X_t$ is measurable, the book's convention for random variables.
- $T$ is any type, and the probability space lies in the same universe as $T$; the book's $T$ is a parameter set such as $[0,\infty)$, $[a,b]$ or $\mathbb N$.
- Part 1 is the theorem in the form of projective families, which the proof of part 2 uses and which holds for any standard Borel spaces in place of $\mathbb R^n$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.KolmogorovExtension`

**Lean:** `AnalysisBase.Stochastic.exists_isProjectiveLimit`, in `AnalysisBase.Stochastic.ProjectiveLimit`

```lean
AnalysisBase.Stochastic.exists_isProjectiveLimit.{u_1, u_2} {ι : Type u_1} {X : ι → Type u_2}
  [(i : ι) → MeasurableSpace (X i)] [∀ (i : ι), StandardBorelSpace (X i)]
  (P : (I : Finset ι) → MeasureTheory.Measure ((i : ↥I) → X ↑i))
  [∀ (I : Finset ι), MeasureTheory.IsProbabilityMeasure (P I)]
  (hP : MeasureTheory.IsProjectiveMeasureFamily P) :
  ∃ μ, MeasureTheory.IsProbabilityMeasure μ ∧ MeasureTheory.IsProjectiveLimit μ P
```

**Proof record:** [[Kolmogorov-Extension-Theorem.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
