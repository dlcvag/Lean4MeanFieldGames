---
type: "theorem"
title: "Even reflection across a box face"
summary: "Even reflection of a function that is C¹ near a closed box gives explicit weak partial derivatives and exact extended Lp seminorm scaling on the doubled box."
tags: ["analysis", "sobolev-spaces", "extension"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_even_reflection"]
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
\qquad Q'=\prod_{k=1}^n[a'_k,b_k],\qquad U=\operatorname{int}(Q').
$$
Suppose $u:\mathbb R^n\to\mathbb R$ is $C^1$ in an ambient neighborhood of each
point of $Q$. Define the reflection $R$ by
$$
R(x)_k=\begin{cases}2a_i-x_i&k=i,\\x_k&k\ne i,\end{cases}
\qquad
w(x)=\begin{cases}u(R(x))&x_i< a_i,\\u(x)&x_i\ge a_i.\end{cases}
$$
Writing $\partial_j u(x)=Du(x)e_j$ for the coordinate derivative, define on $Q'$
$$
g_j(x)=\begin{cases}
\sigma_{ij}\,\partial_j u(R(x))&x_i< a_i,\\
\partial_j u(x)&x_i\ge a_i,
\end{cases}
\qquad
\sigma_{ij}=\begin{cases}-1&j=i,\\1&j\ne i.\end{cases}
$$
For every $\varphi:\mathbb R^n\to\mathbb R$ that is $C^1$ in an ambient
neighborhood of each point of $Q'$, whose topological support
$\overline{\{x:\varphi(x)\ne0\}}$ is compact and contained in $U$, and every $j$,
$$
\int_U w(x)\,\partial_j\varphi(x)\,dx
=-\int_U g_j(x)\,\varphi(x)\,dx.
$$
Thus the displayed identity gives the weak partial derivatives on $U$.

For any $p\in[0,\infty]$, use Lebesgue measure and the following extended
seminorm convention for the functions restricted to the indicated boxes, where
they are measurable:
$$
\|f\|_{p,A}=\begin{cases}
0&p=0,\\
\left(\displaystyle\int_A |f(x)|^p\,dx\right)^{1/p}&0< p<\infty,\\
\operatorname*{ess\,sup}_{x\in A}|f(x)|&p=\infty.
\end{cases}
\qquad
c_p=\begin{cases}2^{1/p}&0< p<\infty,\\1&p=0\text{ or }p=\infty.\end{cases}
$$
Then
$$
\|w\|_{p,Q'}=c_p\|u\|_{p,Q},\qquad
\|g_j\|_{p,Q'}=c_p\|\partial_j u\|_{p,Q}\quad(j=1,\ldots,n).
$$
For $0< p<1$ this notation is a quasi-seminorm. Degenerate boxes are allowed.

## Why it matters

Reflection extends functions across a flat boundary with exact control of each
coordinate derivative. This is the classical regularity case needed before an
extension argument for general Sobolev functions.

## Proof idea

Split the doubled box into its two halves, whose overlap has zero Lebesgue
measure. Reflection preserves volume. After changing variables in the reflected
half, integrate by parts on $Q$ with the sum or difference of the test function
and its reflection. The boundary terms cancel at the reflecting face and vanish
at the other faces by the support condition. Folding the doubled box onto $Q$
pushes its measure to twice the measure on $Q$, giving both seminorm equalities.

## Fidelity

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), §9.2, Lemma 9.2, printed p. 273 (proof pp. 273–275; domains on p. 272),
is the closest printed result on even reflection and its weak derivative formulas, but it is not the formalized statement: the formalization covers only the $C^1$ case on closed boxes (below), not the lemma for all of $W^{1,p}$. Its domain
is the half-cylinder $Q_+=\{(x',x_N):|x'|_2<1,\ 0< x_N<1\}$, and its hypothesis
is $u\in W^{1,p}(Q_+)$ for $1\le p\le\infty$. It concludes membership in
$W^{1,p}(Q)$ with bounds of $2$ times the original $L^p$ and $W^{1,p}$ norms.

The formalization instead uses an arbitrary closed coordinate box in
$\mathrm{Fin}\,n\to\mathbb R$, any lower coordinate face, and the stronger
assumption that a globally defined $u$ is $C^1$ near every point of the closed
box. It states the weak identity explicitly against the specified $C^1$ test
functions, rather than constructing a Sobolev-space element. Its seminorms use
restricted Lebesgue measure on the closed boxes; the weak identity uses the open
doubled box. The source's nondegenerate domain is replaced by boxes that may be
degenerate.

The exact seminorm equalities are additional quantitative conclusions. Their
exponent range also includes $0\le p<1$. At $p=0$, the stated zero seminorm is
Mathlib's convention for almost everywhere strongly measurable functions, not
a classical $L^0$ norm; the formal factor $2^{1/p.\mathrm{toReal}}$ is $1$ at both
$p=0$ and $p=\infty$. The relevant derivatives and integrands are controlled by
the ambient $C^1$ hypotheses on compact boxes. All definitions in the signature
are from Mathlib; no project definition is used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxReflection`

**Lean:** `AnalysisBase.Sobolev.box_even_reflection`, in `AnalysisBase.Sobolev.BoxReflection`

```lean
AnalysisBase.Sobolev.box_even_reflection {n : ℕ} {a b : Fin n → ℝ} (hle : a ≤ b) (i : Fin n)
  {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) (p : ENNReal) :
  have a' := Function.update a i (2 * a i - b i);
  have w := fun x => if x i < a i then u (Function.update x i (2 * a i - x i)) else u x;
  have g := fun j x =>
    if x i < a i then
      (if j = i then -1 else 1) * (fderiv ℝ u (Function.update x i (2 * a i - x i))) (Pi.single j 1)
    else (fderiv ℝ u x) (Pi.single j 1);
  (∀ (φ : (Fin n → ℝ) → ℝ),
      (∀ x ∈ Set.Icc a' b, ContDiffAt ℝ 1 φ x) →
        HasCompactSupport φ →
          tsupport φ ⊆ interior (Set.Icc a' b) →
            ∀ (j : Fin n),
              ∫ (x : Fin n → ℝ) in interior (Set.Icc a' b), w x * (fderiv ℝ φ x) (Pi.single j 1) =
                -∫ (x : Fin n → ℝ) in interior (Set.Icc a' b), g j x * φ x) ∧
    MeasureTheory.eLpNorm w p (MeasureTheory.volume.restrict (Set.Icc a' b)) =
        2 ^ (1 / p.toReal) *
          MeasureTheory.eLpNorm u p (MeasureTheory.volume.restrict (Set.Icc a b)) ∧
      ∀ (j : Fin n),
        MeasureTheory.eLpNorm (g j) p (MeasureTheory.volume.restrict (Set.Icc a' b)) =
          2 ^ (1 / p.toReal) *
            MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single j 1)) p
              (MeasureTheory.volume.restrict (Set.Icc a b))
```

**Proof record:** [[Box-Even-Reflection.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
