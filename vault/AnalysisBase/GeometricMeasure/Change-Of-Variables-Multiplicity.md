---
type: "theorem"
title: "Change of variables for Lipschitz maps with multiplicity"
summary: "For a Lipschitz map f from R^n to R^m with n at most m and an integrable function g, the integral of g times the Jacobian over R^n equals the integral over y in R^m of the sum of g over the fibre f^{-1}{y}, against n-dimensional Hausdorff measure."
tags: ["analysis", "geometric-measure", "measure-theory", "area-formula", "lipschitz", "jacobian", "change-of-variables"]
aliases: ["Changing variables", "Area formula, change of variables"]
lean: ["AnalysisBase.GeometricMeasure.lintegral_mul_normDet_eq_lintegral_tsum_preimage_singleton", "AnalysisBase.GeometricMeasure.integrable_and_integral_mul_normDet_eq_integral_tsum_preimage_singleton"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.AreaChangeOfVariables"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $n \le m$ be natural numbers and let $f : \mathbb{R}^n \to \mathbb{R}^m$ be Lipschitz continuous, with a Lipschitz constant $K \ge 0$. Let $Jf(x) = [\![Df(x)]\!]$ be the Jacobian of [[Area-Formula-Multiplicity]] ($|\det S|$ for $Df(x) = O \circ S$ with $S$ symmetric and $O$ orthogonal; Mathlib's norm-determinant; read as $0$, for $n \ge 1$, where $f$ is not differentiable, which is an $\mathcal{L}^n$-null set). Let $\mathcal{H}^n$ be the $n$-dimensional Hausdorff measure on $\mathbb{R}^m$ normalised so that $\mathcal{H}^n = \mathcal{L}^n$ on $\mathbb{R}^n$. For $y \in \mathbb{R}^m$ write $\sum_{x \in f^{-1}\{y\}} g(x)$ for the sum of $g$ over the fibre $f^{-1}\{y\}$ (a sum over a possibly infinite set).

**Nonnegative case.** Let $g : \mathbb{R}^n \to [0, \infty]$ be $\mathcal{L}^n$-measurable. Then $y \mapsto \sum_{x \in f^{-1}\{y\}} g(x)$ is $\mathcal{H}^n$-measurable on $\mathbb{R}^m$ (it agrees $\mathcal{H}^n$-almost everywhere with a Borel function) and
$$
\int_{\mathbb{R}^n} g\, Jf\, dx = \int_{\mathbb{R}^m} \Big[ \sum_{x \in f^{-1}\{y\}} g(x) \Big] d\mathcal{H}^n(y) ,
$$
both sides in $[0, \infty]$; the sum is a sum of non-negative terms in $[0, \infty]$.

**General case.** Let $g : \mathbb{R}^n \to \mathbb{R}$ be $\mathcal{L}^n$-summable (Lebesgue integrable). Then:

1. for $\mathcal{H}^n$-almost every $y$ the family $(g(x))_{x \in f^{-1}\{y\}}$ is summable (absolutely, so only countably many terms are non-zero);
2. $g\, Jf$ is $\mathcal{L}^n$-integrable;
3. $y \mapsto \sum_{x \in f^{-1}\{y\}} g(x)$, defined for almost every $y$, is $\mathcal{H}^n$-integrable;
4. $\displaystyle \int_{\mathbb{R}^n} g(x)\, Jf(x)\, dx = \int_{\mathbb{R}^m} \Big[ \sum_{x \in f^{-1}\{y\}} g(x) \Big] d\mathcal{H}^n(y)$.

## Why it matters

This is the change of variables for a map that need not be injective: each point $y$ carries the sum of the values of $g$ at all its preimages. It is the form in which the area formula [[Area-Formula-Multiplicity]] is used for integration (for $g = \chi_A$ the nonnegative case is that theorem). For $f$ injective on the support of $g$ the sum on the right is $g(f^{-1}(y))$ and one recovers the usual change of variables on the image of $f$. For $n = m$ it is the change of variables for the Lebesgue measure (compare the coarea case [[Coarea-Formula-Lipschitz]], with $n - m = 0$).

## Proof idea

The Lean proof follows the book (printed pp. 122 to 123): Case 1 for $g \ge 0$ through Theorem 1.12 and [[Area-Formula-Multiplicity]], Case 2 by $g = g^+ - g^-$. It uses [[Lipschitz-Image-Multiplicity]] (Lemma 3.2) for measurability and for null sets.

**Nonnegative case for a Borel $g$ (Case 1).** By Theorem 1.12 (Lean: `exists_measurableSet_eq_tsum_indicator`) $g = \sum_{i \ge 1} \tfrac{1}{i}\chi_{A_i}$ with $A_i$ Borel. The sum of $\tfrac1i \chi_{A_i}$ over the fibre $f^{-1}\{y\}$ is $\tfrac1i \mathcal{H}^0(A_i \cap f^{-1}\{y\})$, so the sum of $g$ over the fibre is $\sum_i \tfrac1i\, \mathcal{H}^0(A_i \cap f^{-1}\{y\})$ (an exchange of sums of non-negative terms). Each term is $\mathcal{H}^n$-measurable by Lemma 3.2 (ii), so the sum is, which is the measurability claim. By the monotone convergence theorem for series, and Theorem 3.8 on each $A_i$,
$$
\int g\, Jf = \sum_i \tfrac1i \int_{A_i} Jf = \sum_i \tfrac1i \int \mathcal{H}^0(A_i \cap f^{-1}\{y\})\, d\mathcal{H}^n = \int \sum_i \tfrac1i\, \mathcal{H}^0(A_i \cap f^{-1}\{y\})\, d\mathcal{H}^n = \int \Big[\sum_{x \in f^{-1}\{y\}} g(x)\Big] d\mathcal{H}^n .
$$
No Tonelli theorem is used (it is not available for $\mathcal{H}^n$ on $\mathbb{R}^m$, which is not $\sigma$-finite), only countable sums of integrals of measurable functions.

**Nonnegative case, $g$ measurable.** Choose a Borel $g'$ equal to $g$ outside an $\mathcal{L}^n$-null set $N$. The left side is unchanged. The fibre sums of $g$ and $g'$ agree for every $y$ with $N \cap f^{-1}\{y\} = \emptyset$, which holds for $\mathcal{H}^n$-almost every $y$ by Lemma 3.2 (iii) applied to the null set $N$ (its multiplicity function has integral $0$). So the two right sides and the two measurability statements agree.

**General case (Case 2).** Write $g = g^+ - g^-$ with $g^\pm \ge 0$ summable. At every point $Jf \le K^n$ (a $K$-Lipschitz map has $\|Df(x)\| \le K$ wherever the derivative is read, and $[\![L]\!] \le \|L\|^n$ for a linear map $L$ out of $\mathbb{R}^n$; where $f$ is not differentiable the derivative is read as $0$ and the bound holds too, and for $n = 0$ both sides are $1$). So $\int g^\pm Jf \le K^n \int g^\pm < \infty$, and the nonnegative case gives $\int [\sum_{f^{-1}\{y\}} g^\pm]\, d\mathcal{H}^n < \infty$. Hence the sums $\sum_{f^{-1}\{y\}} g^\pm$ are finite for $\mathcal{H}^n$-almost every $y$, which is the summability of $g$ on the fibre (1), and the real sum of $g$ over the fibre is the difference of the two finite sums. The two functions $y \mapsto \sum g^\pm$ have finite integrals, so their difference is $\mathcal{H}^n$-integrable (3), $g\, Jf = g^+ Jf - g^- Jf$ is integrable (2), and subtracting the two identities of the nonnegative case gives (4).

**Departures from the book.** The book writes $g = \sum_i \tfrac1i\chi_{A_i}$ for $\mathcal{L}^n$-measurable sets $A_i$ directly. The Lean proof does Case 1 first for a Borel $g$, where the $A_i$ are Borel, and then passes to a measurable $g$ through a Borel representative, as above. Lemma 3.2 and Theorem 3.8 would also apply to null measurable $A_i$, so this is a choice of bookkeeping and not a different route.

## Fidelity

This is Evans and Gariepy (2015), Theorem 3.9 (changing variables), printed p. 122, with the proof on pp. 122 to 123, checked against the PDF. The theorem reads: "Let $f : \mathbb{R}^n \to \mathbb{R}^m$ be Lipschitz continuous, $n \le m$. Then for each $\mathcal{L}^n$-summable function $g : \mathbb{R}^n \to \mathbb{R}$, $\int_{\mathbb{R}^n} g\, Jf\, dx = \int_{\mathbb{R}^m} [\sum_{x \in f^{-1}\{y\}} g(x)]\, d\mathcal{H}^n(y)$." The proof has Case 1 ($g \ge 0$) and Case 2 ($g$ any summable function: "Write $g = g^+ - g^-$ and apply Case 1"). The differences:

- **Extra conclusions in the general case.** The book's formula needs the sum over the fibre to make sense, and both sides to be integrals of integrable functions; it states none of this. In Lean a sum over a fibre of a family that is not summable is $0$ (a junk value) and the integral of a non-integrable function is $0$, so a bare equation could hold for the wrong reasons. The statement therefore also asserts (1) summability on the fibre for $\mathcal{H}^n$-a.e. $y$, (2) integrability of $g\, Jf$ and (3) integrability of the fibre sum. Each is given by the book's proof once the bound $Jf \le K^n$ (not stated in this section of the book) and Case 1 for $g^\pm$ are used; (1) is what makes the sum $\sum_{x \in f^{-1}\{y\}} g(x)$ defined for almost every $y$. In $\mathbb{R}$ summability means unconditional (absolute) summability, so a fibre with non-zero values at uncountably many points has no sum; the book's remark after Theorem 3.8 says that the fibre is countable for $\mathcal{H}^n$-a.e. $y$.
- **The nonnegative case as an added target.** The book's Case 1 is a step of its proof of Theorem 3.9; the Lean challenge states it as a separate theorem, for $g : \mathbb{R}^n \to [0, \infty]$ with `AEMeasurable`, together with the $\mathcal{H}^n$-measurability of the fibre sum, which the book uses without saying so (to write the integral). It is slightly more general than the book's Case 1, which takes $g \ge 0$ with finite values: $g$ may take the value $\infty$, and at points where $Jf = 0$ the product $g\, Jf$ is $0$ by the convention $\infty \cdot 0 = 0$; such points do not affect the right side either, since $f(\{Jf = 0\})$ is $\mathcal{H}^n$-null by Case 2 of Theorem 3.8.
- **The sum over the fibre.** The book's $\sum_{x \in f^{-1}\{y\}}$ is a sum over a set that is possibly uncountable; in Lean it is a `tsum` over the subtype $f^{-1}\{y\}$, in $[0, \infty]$ for the nonnegative case (with no junk value) and in $\mathbb{R}$ for the general case (see the first point). It is the integral of $g$ against $\mathcal{H}^0$ on the fibre.
- **The Jacobian, $\mathcal{H}^n$, the constant, the measurable sets.** As in [[Area-Formula-Multiplicity]]: $Jf$ is Mathlib's `normDet` of $Df(x)$ with $Df$ read as $0$ off the differentiability set (for $n = 0$, $Jf = 1$ everywhere); $\mathcal{H}^n$ is the normalised measure on $\mathbb{R}^m$, which is not $\sigma$-finite for $n < m$ (so every step avoids Tonelli); "$\mathcal{L}^n$-summable" is `Integrable` for Lebesgue measure; $K$ is a hypothesis that $f$ is Lipschitz.
- **Independence of the representative.** The result does not depend on the choice of representative of $g$ in its a.e. class, because changing $g$ on a null set changes the fibre sum only on an $\mathcal{H}^n$-null set of $y$ (Lemma 3.2 (iii)); this is used in the proof.
- **Printed misprint** (row 16 of `paper_registry/misprints/EvansGariepy2015.md`): in Case 1 (p. 123) the first sum in the display starts at $i = j$; it should start at $i = 1$ (there is no $j$, and the next lines start at $i = 1$). The formal proof uses $i \ge 1$ (here $i \ge 0$ with weights $1/(i+1)$).
- **Printed imprecision that does not change the statement.** In Case 2 "write $g = g^+ - g^-$ and apply Case 1" leaves unsaid that $\int \sum_{f^{-1}\{y\}} g^\pm\, d\mathcal{H}^n = \int g^\pm Jf$ is finite, which needs $Jf \le (\mathrm{Lip} f)^n$ (a bound the section does not state), and so that the fibre sum of $g$ is defined for $\mathcal{H}^n$-a.e. $y$. This is not an error: the step is true, and the statement above carries what it gives as conclusions.
- **Edge cases and non-vacuity.** For $n = 0$ the statement reads $g(\mathrm{pt}) = g(\mathrm{pt})$, with $Jf = 1$ and the fibre sum over the single point mapped to $f(\mathrm{pt})$. For $g = 0$ everything is $0$. Take $f(x) = |x|$ on $\mathbb{R}$ ($n = m = 1$, $K = 1$, $Jf = 1$ almost everywhere) and $g(x) = (x + 2)\chi_{[-1, 1]}(x)$: the left side is $\int_{-1}^{1} (x + 2)\, dx = 4$. For $y \in (0, 1]$ the fibre $\{y, -y\}$ has $g$-sum $(y + 2) + (-y + 2) = 4$, which is a multiplicity-two fibre, and for $y > 1$ the sum is $0$; so the right side is $\int_0^1 4\, dy = 4$. With $g(x) = x\,\chi_{[-1, 1]}$ both sides are $0$, since the two values on each fibre cancel. For $f(t) = (\cos t, \sin t)$ on $[0, 4\pi]$ and $g = \chi_{[0, 4\pi]}$, both sides are $4\pi$ ($n = 1 < m = 2$).

## References

- [@evansgariepy2015, Theorem 3.9, p. 122] variant: stated there as here for $f$ Lipschitz, $n \le m$ and $g$ $\mathcal{L}^n$-summable, with the sum over the fibre read as a sum of an absolutely summable family for $\mathcal{H}^n$-almost every $y$ (summability and the integrability of both sides are conclusions), plus the nonnegative case (the book's Case 1) as a separate statement for $[0, \infty]$-valued $g$. Anchor: "Changing variables".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.AreaChangeOfVariables`

**Lean:** `AnalysisBase.GeometricMeasure.lintegral_mul_normDet_eq_lintegral_tsum_preimage_singleton`, in `AnalysisBase.GeometricMeasure.AreaChangeOfVariables`

```lean
AnalysisBase.GeometricMeasure.lintegral_mul_normDet_eq_lintegral_tsum_preimage_singleton {n m : ℕ}
  (hnm : n ≤ m) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : NNReal}
  (hf : LipschitzWith K f) {g : EuclideanSpace ℝ (Fin n) → ENNReal}
  (hg : AEMeasurable g MeasureTheory.volume) :
  AEMeasurable (fun y => ∑' (x : ↑(f ⁻¹' {y})), g ↑x)
      (MeasureTheory.Measure.euclideanHausdorffMeasure n) ∧
    ∫⁻ (x : EuclideanSpace ℝ (Fin n)), g x * ENNReal.ofReal (↑(fderiv ℝ f x)).normDet =
      ∫⁻ (y : EuclideanSpace ℝ (Fin m)),
        ∑' (x : ↑(f ⁻¹' {y})), g ↑x ∂MeasureTheory.Measure.euclideanHausdorffMeasure n
```

**Proof record:** [[Change-Of-Variables-Multiplicity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
