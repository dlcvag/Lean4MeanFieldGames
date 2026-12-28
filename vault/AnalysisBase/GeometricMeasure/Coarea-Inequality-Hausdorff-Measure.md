---
type: "theorem"
title: "The coarea inequality for Hausdorff measure of an arbitrary set"
summary: "For a Lipschitz map f from R^N to R^m and any subset A of R^N, the slice measures H^k(A meet f^{-1}{y}) have a Borel majorant G whose integral over R^m is at most alpha(k) alpha(m) / alpha(k+m) times Lip(f)^m times H^{k+m}(A)."
tags: ["analysis", "geometric-measure", "measure-theory", "coarea", "lipschitz", "hausdorff-measure"]
aliases: ["Remark after Lemma 3.5"]
lean: ["AnalysisBase.GeometricMeasure.exists_measurable_slice_bound_hausdorff"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.CoareaHausdorffBound"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $N, m, k$ be natural numbers, let $f : \mathbb{R}^N \to \mathbb{R}^m$ be Lipschitz continuous with a Lipschitz constant $K \ge 0$ (so $|f(x) - f(x')| \le K|x - x'|$), and let $A \subseteq \mathbb{R}^N$ be **any** set, not necessarily measurable. Write $\mathcal{H}^d$ for the $d$-dimensional Hausdorff measure on $\mathbb{R}^N$ normalised so that $\mathcal{H}^d = \mathcal{L}^d$ on $\mathbb{R}^d$ (Mathlib's Euclidean Hausdorff measure of dimension $d$; $\mathcal{H}^0$ is counting measure), and $\alpha(d) = \mathcal{L}^d(B(0,1))$ for the volume of the unit ball of $\mathbb{R}^d$. Then there is a Borel function $G : \mathbb{R}^m \to [0, \infty]$ such that

1. $\mathcal{H}^k(A \cap f^{-1}\{y\}) \le G(y)$ for **every** $y \in \mathbb{R}^m$, and
2. $$\int_{\mathbb{R}^m} G(y)\,dy \;\le\; \frac{\alpha(k)\,\alpha(m)}{\alpha(k+m)}\, K^m\, \mathcal{H}^{k+m}(A),$$ with the integral in $[0, \infty]$, $K^0 = 1$ and the arithmetic of $[0, \infty]$ on the right.

This says that the upper integral $\int^* \mathcal{H}^k(A \cap f^{-1}\{y\})\,dy$ of the slice measure, which is the infimum of $\int G$ over Borel majorants $G$, is at most the right-hand side. (The slice function need not be measurable, since $A$ is arbitrary; that is why the integral is an upper integral.) It is the case $l = m$ of the book's inequality, which has the integral with respect to $\mathcal{H}^l$ on $\mathbb{R}^m$; for $l = m$ that is Lebesgue measure on $\mathbb{R}^m$, the case used in the coarea formula.

## Why it matters

It is the inequality of the third line of Step 9 of the proof of the coarea formula, [[Coarea-Formula-Lipschitz]], Case 2. There it is applied to the $1$-Lipschitz projection $p : \mathbb{R}^{m+n} \to \mathbb{R}^m$ and the arbitrary subset $B \cap g^{-1}\{y\}$ of $\mathbb{R}^{m+n}$ of dimension $k + m = n$. It cannot be replaced by [[Lipschitz-Coarea-Slices]] (iii), which is for measurable sets and bounds by Lebesgue measure $\mathcal{L}^N(A)$, not by $\mathcal{H}^{k+m}(A)$.

## Proof idea

The book says that the proof is similar to that of Lemma 3.5 (iii), see [[Lipschitz-Coarea-Slices]], and refers to Federer for details. The Lean proof is that proof with arbitrary sets of small diameter in place of Besicovitch balls. For $j \ge 1$, the definition of Hausdorff measure gives sets $T^j_i$ ($i = 1, 2, \dots$) covering $A$, of diameter at most $1/j$, with $\sum_i \alpha(k+m)(\operatorname{diam} T^j_i/2)^{k+m} \le \mathcal{H}^{k+m}(A) + 1/j$; if $\mathcal{H}^{k+m}(A) = \infty$ any cover by small balls will do: for $K > 0$ the right side is infinite, and for $K = 0$ and $m \ge 1$ every piece below has integral $0$. Put $g^j_i := \alpha(k)(\operatorname{diam} T^j_i/2)^k\,\mathbf{1}_{\overline{f(T^j_i)}}$, a Borel function (a closure is closed, and $f(T)$ itself need not be measurable). For every $y$ the sets $T^j_i \cap f^{-1}\{y\}$ cover $A \cap f^{-1}\{y\}$, and each is contained in $T^j_i$ and so has diameter at most $1/j$; so from the definition of $\mathcal{H}^k$, $\mathcal{H}^k(A \cap f^{-1}\{y\}) \le \liminf_j \sum_i g^j_i(y) =: G(y)$ (only the pieces that meet the slice are used), and $G$ is Borel. By Fatou's lemma $\int G \le \liminf_j \sum_i \int g^j_i$. By the isodiametric inequality in $\mathbb{R}^m$, $\mathcal{L}^m(\overline{f(T)}) \le \alpha(m)(\operatorname{diam}\overline{f(T)}/2)^m \le \alpha(m)(K\operatorname{diam}T/2)^m$, so $\int g^j_i \le \alpha(k)\alpha(m)K^m(\operatorname{diam}T^j_i/2)^{k+m}$. Summing over $i$ gives at most $\frac{\alpha(k)\alpha(m)}{\alpha(k+m)}K^m(\mathcal{H}^{k+m}(A) + 1/j)$ (this is the product in $[0, \infty]$, so $K = 0$ is included), and $j \to \infty$ finishes.

The estimate for one piece is the lemma `piece_term` and the choice of covers is `exists_cover_cost_le`. The difference from the proof of Lemma 3.5 (iii) is that the covering sets are arbitrary rather than balls, so the cost of a piece is $\alpha(d)(\operatorname{diam}/2)^d$ as in the definition of Hausdorff measure and the isodiametric inequality is applied to the closure of the image of the piece.

## Fidelity

This is the Remark after Lemma 3.5 of Evans and Gariepy (2015), printed p. 132, which reads, with $f : \mathbb{R}^n \to \mathbb{R}^m$ Lipschitz (the standing assumption from Lemma 3.5 on): "A proof similar to that of (iii) shows $\int^*_{\mathbb{R}^m}\mathcal{H}^k(A \cap f^{-1}\{y\})\,d\mathcal{H}^l \le \frac{\alpha(k)\alpha(l)}{\alpha(k+l)}(\operatorname{Lip} f)^l\,\mathcal{H}^{k+1}(A)$ for each $A \subseteq \mathbb{R}^n$; see Federer [F, Sections 2.10.25 and 2.10.26]." The differences:

- **Misprint: $\mathcal{H}^{k+1}$.** The printed right side has $\mathcal{H}^{k+1}(A)$; the formal statement has $\mathcal{H}^{k+l}(A)$ (here $\mathcal{H}^{k+m}$), misprint-list row 7 of `paper_registry/misprints/EvansGariepy2015.md` on this branch. Replace $A$ by $\lambda A$ and $f$ by $f(\cdot/\lambda)$, whose Lipschitz constant is $\operatorname{Lip}f/\lambda$: the left side is multiplied by $\lambda^k$ and $(\operatorname{Lip}f)^l\mathcal{H}^{k+j}(A)$ by $\lambda^{k+j-l}$, so the inequality is invariant exactly when $j = l$. For $l > 1$ no choice of the constant saves $k+1$, since a dilation with the constant fixed would break the inequality for suitable $A$ of finite positive measure; the constant $\alpha(k)\alpha(l)/\alpha(k+l)$ also has $k+l$. Step 9 of the proof of Theorem 3.10 (printed p. 138) uses the Remark with $l = m$ to bound by $\mathcal{H}^n$, where $n = (n-m) + m = k + l$.
- **Only the case $l = m$.** The book's integral is with respect to $\mathcal{H}^l$ on $\mathbb{R}^m$ for the same exponent $l$ that appears in $(\operatorname{Lip}f)^l$ and in $\alpha(l)$, for any $l$. The formal statement has $l = m$, where $\mathcal{H}^m = \mathcal{L}^m$ on $\mathbb{R}^m$ is Lebesgue measure; this is the only case used in Step 9. It is not stated for $l \ne m$.
- **No relation between $N$ and $m$.** The book's standing assumption is $n \ge m$ (printed p. 126); the formal statement has none, and the proof does not use one. The exponent $k$ is any natural number.
- **Upper integral.** The book's $\int^*$ is the upper integral. The formal statement says that there is a Borel majorant $G$ of the slice measure with $\int G \le$ the right side. This is equivalent: if $\int^* \le c$, then for each $j$ there is a Borel majorant with integral at most $c + 1/j$, and their pointwise infimum is a Borel majorant with integral at most $c$. Conversely a majorant gives $\int^* \le \int G$.
- **The constant $K$.** $K$ is any Lipschitz constant, in place of $\operatorname{Lip}f$ (the least one); with $K = \operatorname{Lip}f$ it is the book's statement and the general statement follows from it by monotonicity. For $K = 0$ and $\mathcal{H}^{k+m}(A) = \infty$ the right side is $0 \cdot \infty = 0$ in $[0, \infty]$; this is true: $f$ is constant, so $f^{-1}\{y\}$ is empty except for one $y$, and for $m \ge 1$ the slice integral is over a single point of $\mathbb{R}^m$, a null set, while for $m = 0$ the power $K^0 = 1$ makes the right side $\mathcal{H}^k(A)$.
- **$\mathcal{H}^d$.** As in [[Coarea-Formula-Lipschitz]]: the book's normalised Hausdorff measure is Mathlib's Euclidean Hausdorff measure of the same dimension (for $d = 0$ counting measure). $\alpha(d)$ is `volume (ball 0 1)` in $\mathbb{R}^d$, $0 < \alpha(d) < \infty$, so the quotient has no junk value.
- **Not vacuous.** For $f$ the projection $\mathbb{R}^k \times \mathbb{R}^m \to \mathbb{R}^m$ ($K = 1$) and $A = B(0,1)$ the slices are balls of $\mathbb{R}^k$ of radius $\sqrt{1-|y|^2}$, so the left side is $\alpha(k)\int_{B(0,1)}(1-|y|^2)^{k/2}dy$ and the right side is $\alpha(k)\alpha(m)$, both finite and positive. The hypotheses ($f$ Lipschitz, $A$ arbitrary) are satisfiable, there is no division by zero, and no integral is taken of a function outside its domain.

## References

- [@evansgariepy2015, Remark after Lemma 3.5, p. 132] variant: the printed $\mathcal{H}^{k+1}(A)$ is $\mathcal{H}^{k+l}(A)$ (misprint-list row 7), only the case $l = m$ is stated, $K$ is any Lipschitz constant, and the upper integral is a Borel majorant. Anchor: "A proof similar to that of".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.CoareaHausdorffBound`

**Lean:** `AnalysisBase.GeometricMeasure.exists_measurable_slice_bound_hausdorff`, in `AnalysisBase.GeometricMeasure.CoareaHausdorffBound`

```lean
AnalysisBase.GeometricMeasure.exists_measurable_slice_bound_hausdorff {N m k : ℕ} {K : NNReal}
  {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f)
  (A : Set (EuclideanSpace ℝ (Fin N))) :
  ∃ G,
    Measurable G ∧
      (∀ (y : EuclideanSpace ℝ (Fin m)),
          (MeasureTheory.Measure.euclideanHausdorffMeasure k) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
        ∫⁻ (y : EuclideanSpace ℝ (Fin m)), G y ≤
          MeasureTheory.volume (Metric.ball 0 1) * MeasureTheory.volume (Metric.ball 0 1) /
                MeasureTheory.volume (Metric.ball 0 1) *
              ↑K ^ m *
            (MeasureTheory.Measure.euclideanHausdorffMeasure (k + m)) A
```

**Proof record:** [[Coarea-Inequality-Hausdorff-Measure.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
