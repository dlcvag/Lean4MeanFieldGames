---
type: "theorem"
title: "C¹ odd reflection across a box face"
summary: "A function that is C¹ near a closed box and vanishes on the reflecting face has a C¹ odd reflection on the open doubled box."
tags: ["analysis", "sobolev-spaces", "extension", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_odd_reflection_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxReflection"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n\in\mathbb N$, let $i\in\{1,\ldots,n\}$, and let $a,b\in\mathbb R^n$ satisfy
$a_k\le b_k$ for every $k$. Set
$$
Q=\prod_{k=1}^n[a_k,b_k],\qquad
a'_k=\begin{cases}2a_i-b_i&k=i,\\a_k&k\ne i,\end{cases}
\qquad Q'=\prod_{k=1}^n[a'_k,b_k].
$$
Suppose $u:\mathbb R^n\to\mathbb R$ is $C^1$ in an ambient neighborhood of each
point of $Q$ and satisfies
$$
u(x)=0\qquad\text{for every }x\in Q\text{ with }x_i=a_i.
$$
Define
$$
R(x)_k=\begin{cases}2a_i-x_i&k=i,\\x_k&k\ne i,\end{cases}
\qquad
w(x)=\begin{cases}-u(R(x))&x_i< a_i,\\u(x)&x_i\ge a_i.\end{cases}
$$
Then $w$ is $C^1$ on the open set $\operatorname{int}(Q')$. Degenerate boxes
are allowed; in that case this open set is empty.

## Why it matters

Odd reflection preserves a homogeneous boundary value while extending classical
first derivatives across a flat face. It complements [[Box-Even-Reflection]]
when regularity across the face, rather than just a weak derivative identity,
is needed.

## Proof idea

Away from the reflecting hyperplane, use the chain rule. On the relative interior
of the face, the tangential derivatives of $u$ vanish because $u$ vanishes there.
The two signs in the reflected normal derivative cancel. Values and all first
derivatives therefore agree across the face, and the two $C^1$ pieces glue on the
open doubled box.

## Fidelity

The attribution is an adaptation of the reflection argument in Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
§9.2, Lemma 9.2, printed p. 273 (proof pp. 273–275). That lemma concerns even
reflection of a $W^{1,p}$ function on a half-cylinder and its weak derivatives;
it does not state this odd-reflection $C^1$ theorem.

Here the domain is an arbitrary closed coordinate box in $\mathrm{Fin}\,n\to\mathbb R$,
the reflecting face may be any lower coordinate face, and the input is a
globally defined function that is $C^1$ in ambient neighborhoods of the closed
box. Vanishing on the entire closed face is an additional hypothesis. The
conclusion is classical $C^1$ regularity only on the interior of the doubled
box; it asserts neither ambient $C^1$ regularity at its outer boundary nor an
$L^p$ estimate. Degenerate boxes are included and give an empty-interior case.
All definitions in the signature are from Mathlib; no project definition is used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxReflection`

**Lean:** `AnalysisBase.Sobolev.box_odd_reflection_c1`, in `AnalysisBase.Sobolev.BoxReflection`

```lean
AnalysisBase.Sobolev.box_odd_reflection_c1 {n : ℕ} {a b : Fin n → ℝ} (hle : a ≤ b) (i : Fin n)
  {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
  (hface : ∀ x ∈ Set.Icc a b, x i = a i → u x = 0) :
  ContDiffOn ℝ 1 (fun x => if x i < a i then -u (Function.update x i (2 * a i - x i)) else u x)
    (interior (Set.Icc (Function.update a i (2 * a i - b i)) b))
```

**Proof record:** [[Box-Odd-Reflection-C1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
