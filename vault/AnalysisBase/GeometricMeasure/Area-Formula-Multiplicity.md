---
type: "theorem"
title: "The area formula with multiplicity for Lipschitz maps"
summary: "For a Lipschitz map f from R^n to R^m with n at most m and a Lebesgue measurable set A, the integral of the Jacobian over A equals the integral over y in R^m of the number of points of A that f sends to y, against n-dimensional Hausdorff measure."
tags: ["analysis", "geometric-measure", "measure-theory", "area-formula", "lipschitz", "jacobian"]
aliases: ["Area formula"]
lean: ["AnalysisBase.GeometricMeasure.area_formula_with_multiplicity"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.AreaFormulaMultiplicity"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $n \le m$ be natural numbers and let $f : \mathbb{R}^n \to \mathbb{R}^m$ be Lipschitz continuous, with a Lipschitz constant $K \ge 0$. By Rademacher's theorem $f$ is differentiable at $\mathcal{L}^n$-almost every point. At a point $x$ where $Df(x) : \mathbb{R}^n \to \mathbb{R}^m$ exists, the **Jacobian** $Jf(x) = [\![Df(x)]\!]$ is defined as follows: a linear map $L : \mathbb{R}^n \to \mathbb{R}^m$ with $n \le m$ is written $L = O \circ S$ with $S : \mathbb{R}^n \to \mathbb{R}^n$ symmetric and $O : \mathbb{R}^n \to \mathbb{R}^m$ orthogonal (norm preserving), and $[\![L]\!] := |\det S|$. Equivalently $[\![L]\!] = \sqrt{\det(L^* L)}$, the volume of the image of the unit cube, and it is $0$ exactly when $L$ is not injective. In Mathlib it is the norm-determinant of a linear map. Where $f$ is not differentiable the derivative is read as $0$, so the integrand is $0$ if $n \ge 1$ (and $1$ if $n = 0$, where every map is differentiable); this happens only on an $\mathcal{L}^n$-null set and does not affect either side.

Let $\mathcal{H}^d$ be the $d$-dimensional Hausdorff measure normalised so that $\mathcal{H}^d = \mathcal{L}^d$ on $\mathbb{R}^d$, so that $\mathcal{H}^0$ is counting measure. Then for **every** $\mathcal{L}^n$-measurable set $A \subseteq \mathbb{R}^n$, of finite or infinite measure,
$$
\int_A Jf(x)\, dx \;=\; \int_{\mathbb{R}^m} \mathcal{H}^0\big(A \cap f^{-1}\{y\}\big)\, d\mathcal{H}^n(y) ,
$$
where both sides are integrals of non-negative functions with values in $[0, \infty]$. The integrand on the right is the multiplicity function, the number of points of $A$ that $f$ sends to $y$; it is $\mathcal{H}^n$-measurable by [[Lipschitz-Image-Multiplicity]] (ii), so the right side is an ordinary integral. The measure $\mathcal{H}^n$ on $\mathbb{R}^m$ is not $\sigma$-finite for $n < m$.

## Why it matters

The $\mathcal{H}^n$-measure of the image $f(A)$, counted with multiplicity, can be computed by integrating the Jacobian over $A$. If $f$ is injective on $A$ the right side is $\mathcal{H}^n(f(A))$, which gives the length of a curve ($n = 1$), the area of a Lipschitz graph, and the area of a parametrised hypersurface (the book's applications A to D, pp. 123 to 126, are not derived here; the area of a Lipschitz graph, application B, is proved separately in the library). It is the basis of the change of variables [[Change-Of-Variables-Multiplicity]]. Applied to $A = \{Jf = 0\}$ it says that $\mathcal{H}^n(f(\{Jf = 0\})) = 0$, a Sard-type statement; applied to balls it shows that the fibre $f^{-1}\{y\}$ is countable for $\mathcal{H}^n$-almost every $y$ (the book's remark, not formalized). For $n = m$ it is the case $n - m = 0$ of the coarea formula [[Coarea-Formula-Lipschitz]]: both Jacobians are $|\det Df|$ and $\mathcal{H}^0$ is counting measure there (this identification of the two statements is not formalized).

## Proof idea

The Lean proof follows the book (Section 3.3.2, printed pp. 119 to 122), using [[Lipschitz-Image-Multiplicity]] (Lemma 3.2), [[Borel-Decomposition-Injective-Derivative]] (Lemma 3.3) and the area formula for injective maps from TauCeti, which the book proves by Lemma 3.1 and Lemma 3.3 (see the departures).

**Step 1, reductions (the book's Steps 1 and 8).** A null measurable $A$ is almost everywhere equal to a Borel set $M \subseteq A$; take $A' = M \cap \{f \text{ differentiable}\}$, which is Borel and has $\mathcal{L}^n(A \setminus A') = 0$ by Rademacher. Both sides are unchanged when $A$ is replaced by $A'$: on the left a null set does not matter, and on the right the multiplicity functions of $A$ and $A'$ differ by at most that of the null set $A \setminus A'$, which vanishes for $\mathcal{H}^n$-almost every $y$ by [[Lipschitz-Image-Multiplicity]] (iii). Next split the Borel set $A'$ into $A_1 = A' \cap \{Jf > 0\}$ and $A_2 = A' \cap \{Jf = 0\}$ (Borel: the set $\{Jf > 0\}$ of differentiability points is Borel by the library's `measurableSet_differentiable_normDet_pos`). Both sides are additive in $A'$: on the right the fibres $A_i \cap f^{-1}\{y\}$ are Borel since $f$ is continuous, so $\mathcal{H}^0$ is additive, and the integral of a sum with one measurable summand is the sum of the integrals.

**Case 1, $A \subseteq \{Jf > 0\}$, $Df$ existing on $A$ (the book's Steps 2 to 4).** By Lemma 3.3 there are disjoint Borel sets $E_k$ covering $\{Df \text{ exists}, Jf > 0\}$ on each of which $f$ is injective. Put $F_k = A \cap E_k$. At every point of $F_k$ the derivative is injective (since $Jf > 0$). The area formula for maps injective on a measurable set, differentiable there with injective derivative (the interface lemma `lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image`, from TauCeti) gives $\int_{F_k} Jf = \mathcal{H}^n(f(F_k))$. Since $f$ is injective on each $F_k$ and the $F_k$ are disjoint with union $A$, the multiplicity is $N_A = \sum_k \chi_{f(F_k)}$ exactly. Each $f(F_k)$ is null measurable by Lemma 3.2 (i), and so
$$
\int N_A\, d\mathcal{H}^n = \sum_k \mathcal{H}^n(f(F_k)) = \sum_k \int_{F_k} Jf = \int_A Jf .
$$

**Case 2, $A \subseteq \{Jf = 0\}$, $Df$ existing on $A$ (Steps 5 to 7).** The claim is $\mathcal{H}^n(f(A)) = 0$; then $N_A(y) = 0$ unless $y \in f(A)$, so the right side is $0$ (as an almost-everywhere equality), and the left side is $0$ since $Jf = 0$ on $A$. First assume $\mathcal{L}^n(A) < \infty$; the general case follows by writing $A$ as the union of the sets $A \cap B(0, j)$, as $f(A) = \bigcup_j f(A \cap B(0, j))$ (the book says "we may also suppose $\mathcal{L}^n(A) < \infty$" in Step 1, and the bound in Step 7 is empty for infinite measure). Fix $0 < \varepsilon \le 1$ and let $g(x) = (\varepsilon x, f(x)) \in \mathbb{R}^n \times \mathbb{R}^m = \mathbb{R}^{n+m}$ and $p(y, z)$ the projection onto the last $m$ coordinates, so $f = p \circ g$; $g$ is injective and $p$ is $1$-Lipschitz. Then $\mathcal{H}^n(f(A)) \le \mathcal{H}^n(g(A)) = \int_A Jg$. The Jacobian satisfies $Jg \le C \varepsilon$ on $A$ with $C = (K^2 + 1)^{(n-1)/2}$ (the book's Claim #2), so $\mathcal{H}^n(f(A)) \le C \varepsilon \mathcal{L}^n(A) \to 0$ as $\varepsilon \to 0$.

**Departures from the book.**
- *Interface lemma in place of the chain.* The book proves $\int_F Jf = \mathcal{H}^n(f(F))$ for pieces $F$ of Lemma 3.3 by the chain $t^{-2n}\mathcal{H}^n(f(F)) \le \int_F Jf \le t^{2n} \mathcal{H}^n(f(F))$ and $t \to 1^+$ (Step 4, printed pp. 120 to 121). The Lean proof uses TauCeti's theorem, through the interface layer, which is the same statement for an arbitrary measurable set on which $f$ is injective and differentiable with injective derivative. It is proved there by an argument of the same kind: countably many pieces on which $f$ is close to an injective linear map, the area formula for that linear map (Lemma 3.1), a two-sided bound up to a factor $\tau^3$, and $\tau \to 1^+$. So no cubes and no parameter $t$ are needed, and Lemma 3.3 is used only for the covering by Borel sets with $f$ injective.
- *No cubes in Case 1.* The book intersects with the cubes $Q_i \in B_k$ of Lemma 3.2 and states in Claim #1 that $\lim_k \sum_{i,j} \mathcal{H}^n(f(F^i_j)) = \int N_A\, d\mathcal{H}^n$, by the monotone convergence theorem. Since $f$ is injective on each $E_j$, a fibre meets each $E_j \cap A$ in at most one point, so the book's $g_k$ equals $N_A$ for every $k$: the sequence is constant, the claim is an equality for each $k$, and the cubes are not needed. The Lean proof drops them.
- *Case 2, the stacked map and Claim #2.* The map is $g(x) = (\varepsilon x, f(x))$, with the two blocks in the other order from the book's $(f(x), \varepsilon x)$ (the order of the library's matrix lemma). The book computes $\mathcal{H}^n(g(A)) \le \int \mathcal{H}^0(A \cap g^{-1}\{y, z\})\, d\mathcal{H}^n = \int_A Jg$ by Case 1 for $g$ and proves Claim #2 by the Binet–Cauchy formula. The Lean proof uses the interface lemma for $g$ directly (it is injective, differentiable on $A$, with injective derivative), and obtains Claim #2 from the matrix lemma `jacGE_dgMap_le` of the coarea formula (proved there with a rank-one correction instead of the spectral theorem), applied to the adjoint $Df(x)^*$ with the roles of $n$ and $m$ exchanged: $(Dg)^* $ is the map the lemma treats, and $[\![Df(x)^*]\!] = [\![Df(x)]\!] = 0$. The same claim is proved, with an explicit constant.
- *Positivity of $Jg$.* The book's Claim #2 includes $0 < Jg$ from $Jg \ge \varepsilon^n$ (Binet–Cauchy, the squares of the $n \times n$ minors of $Dg$). The Lean proof needs only that $Dg(x)$ is injective, which is direct: $|Dg(x) v|^2 = \varepsilon^2 |v|^2 + |Df(x) v|^2 \ge \varepsilon^2 |v|^2$.

## Fidelity

This is Evans and Gariepy (2015), Theorem 3.8 (area formula), printed p. 119, with the proof on pp. 119 to 122, checked against the PDF. The standing assumption is $n \le m$ (p. 114) and $f$ Lipschitz. The theorem reads: "Let $f : \mathbb{R}^n \to \mathbb{R}^m$ be Lipschitz continuous, $n \le m$. There for each $\mathcal{L}^n$-measurable subset $A \subset \mathbb{R}^n$, $\int_A Jf\, dx = \int_{\mathbb{R}^m} \mathcal{H}^0(A \cap f^{-1}\{y\})\, d\mathcal{H}^n(y)$." The differences:

- **The Jacobian.** The book's $Jf = [\![Df]\!]$ is Definition 3.6 (p. 114), from Definition 3.4 (p. 111) and Section 3.2.1, defined where $Df$ exists. The formal integrand is Mathlib's `normDet` of $Df(x)$ (the same function of $Df(x)$, the convention of [[Borel-Decomposition-Injective-Derivative]]), with the derivative read as $0$ where $f$ is not differentiable. There it is $0$ for $n \ge 1$, as a map out of a space of positive dimension that is zero is not injective; for $n = 0$ it is $1$ (the zero map out of $\mathbb{R}^0$ is injective, and $\mathbb{R}^0$ is a point). For $n = 0$ every map out of $\mathbb{R}^0$ is differentiable anyway. The book's $Jf$ is only defined $\mathcal{L}^n$-almost everywhere, and Rademacher's theorem gives the non-differentiability set measure $0$, so the integral over $A$ is the same. No differentiability hypothesis is added.
- **Both sides in $[0, \infty]$.** The book does not say that the integrals may be infinite, and does not say what the right-hand integral means for the non-$\sigma$-finite measure $\mathcal{H}^n$; the Lean statement has lower integrals of non-negative functions, and the integrand on the right is $\mathcal{H}^n$-measurable by Lemma 3.2 (ii). The identity includes the case where both sides are $\infty$.
- **$\mathcal{H}^0$ is counting measure** (as in [[Lipschitz-Image-Multiplicity]]); $\mathcal{H}^n$ is the book's normalised measure. In Lean the inner measure is written $\mu\mathrm{HE}[0]$ on $\mathbb{R}^n$ with its type ascribed, and the outer one $\mu\mathrm{HE}[n]$ on $\mathbb{R}^m$.
- **The constant.** The book names no constant in this theorem; $K$ is a hypothesis that $f$ is Lipschitz and does not appear in the conclusion.
- **The measurable sets.** "$\mathcal{L}^n$-measurable" is `NullMeasurableSet` for Lebesgue measure. The proof reduces to a Borel set as above.
- **The proof.** The book's Step 1 says "we may as well assume $Df(x)$ and $Jf(x)$ exist for all $x \in A$" in view of Rademacher's theorem and "we may also suppose $\mathcal{L}^n(A) < \infty$"; the formal statement has neither assumption (see the Proof idea). The departures are listed above: the interface lemma, the absence of cubes in Case 1, and the stacked map with the library's matrix lemma in Case 2. The book's Step 5 factors through $\mathbb{R}^m \times \mathbb{R}^n$ and Step 6 uses "the Binet–Cauchy formula"; neither is used.
- **Printed misprints that do not change the statement** (rows 13 to 15 of `paper_registry/misprints/EvansGariepy2015.md`). The statement is printed "There for each" for "Then for each" (row 13, p. 119). The Remark after the theorem prints $f(A) \subset \mathbb{R}^n$ where $f(A) \subset \mathbb{R}^m$ is meant (row 14, p. 119). In Step 7 (p. 122) the last display integrates $\mathcal{H}^0(A \cap f^{-1}\{y\})$ over $\mathbb{R}^n$, twice, where $\mathbb{R}^m$ is meant (row 15). The formal statement uses the corrected readings.
- **The end of Step 7.** The sentence "since $\mathrm{spt}\, \mathcal{H}^0(A \cap f^{-1}\{y\}) \subseteq f(A)$" is read as: the multiplicity function vanishes off $f(A)$, a null set.
- **Edge cases and non-vacuity.** For $n = 0$, $f$ is a point of $\mathbb{R}^m$, $A$ is $\emptyset$ or the point, $Jf = 1$, and for $A$ the point both sides are $1$. For $A = \emptyset$ both sides are $0$. For $f$ constant and $n \ge 1$, $Df = 0$, $Jf = 0$, the left side is $0$, and the right side is $\mathcal{H}^0(A) \cdot \mathcal{H}^n(\{c\}) = 0$ (Case 2 in its simplest instance). For $f(x) = |x|$ on $\mathbb{R}$ ($n = m = 1$) and $A = [-1, 1]$: $Jf = 1$ almost everywhere, the left side is $2$, and the multiplicity is $2$ on $(0, 1]$ and $1$ at $0$, so the right side is $2$; the multiplicity is larger than $1$. For $f(t) = (\cos t, \sin t)$ into $\mathbb{R}^2$ ($n = 1 < m = 2$) and $A = [0, 4\pi]$: $Jf = |f'| = 1$, the left side is $4\pi$, the multiplicity is $2$ on the unit circle, $\mathcal{H}^1$ of which is $2\pi$, so the right side is $4\pi$; here $\mathcal{H}^1$ on $\mathbb{R}^2$ is not $\sigma$-finite. For the inclusion $x \mapsto (x, 0)$ of $\mathbb{R}^1$ in $\mathbb{R}^2$ and $A = [0, 1]$ both sides are $1$.

## References

- [@evansgariepy2015, Theorem 3.8, p. 119] exact: stated there as here for $f$ Lipschitz, $n \le m$ and $A$ $\mathcal{L}^n$-measurable, with $Jf = [\![Df]\!]$ (Mathlib's `normDet`), $\mathcal{H}^0$ counting measure, $\mathcal{H}^n$ the book's normalised Hausdorff measure, and both sides in $[0, \infty]$. Anchor: "Area formula".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.AreaFormulaMultiplicity`

**Lean:** `AnalysisBase.GeometricMeasure.area_formula_with_multiplicity`, in `AnalysisBase.GeometricMeasure.AreaFormulaMultiplicity`

```lean
AnalysisBase.GeometricMeasure.area_formula_with_multiplicity {n m : ℕ} (hnm : n ≤ m)
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : NNReal} (hf : LipschitzWith K f)
  {A : Set (EuclideanSpace ℝ (Fin n))}
  (hA : MeasureTheory.NullMeasurableSet A MeasureTheory.volume) :
  ∫⁻ (x : EuclideanSpace ℝ (Fin n)) in A, ENNReal.ofReal (↑(fderiv ℝ f x)).normDet =
    ∫⁻ (y : EuclideanSpace ℝ (Fin m)),
      (MeasureTheory.Measure.euclideanHausdorffMeasure 0)
        (A ∩ f ⁻¹' {y}) ∂MeasureTheory.Measure.euclideanHausdorffMeasure n
```

**Proof record:** [[Area-Formula-Multiplicity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
