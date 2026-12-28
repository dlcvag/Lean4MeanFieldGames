---
type: "theorem"
title: "Integration over level sets of a Lipschitz map"
summary: "For a Lipschitz map f from R^n to R^m with m at most n and an integrable function g, the integral of g times the Jacobian of f equals the integral over y in R^m of the integral of g over the level set f^{-1}{y} with respect to (n-m)-dimensional Hausdorff measure."
tags: ["analysis", "geometric-measure", "measure-theory", "coarea", "lipschitz", "jacobian"]
aliases: ["Change of variables formula for Lipschitz maps", "Theorem 3.11"]
lean: ["AnalysisBase.GeometricMeasure.lintegral_mul_jacobian_eq_lintegral_lintegral_preimage_singleton", "AnalysisBase.GeometricMeasure.integrable_and_integral_mul_jacobian_eq"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.CoareaIntegration"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $m \le n$ be natural numbers and let $f : \mathbb{R}^n \to \mathbb{R}^m$ be Lipschitz continuous. At a point $x$ where $f$ is differentiable put $Jf(x) := \sqrt{\det(Df(x)\,Df(x)^*)}$, the Jacobian of [[Coarea-Formula-Lipschitz]]; where $f$ is not differentiable the derivative is read as $0$, which happens only on a Lebesgue null set (Rademacher). Let $\mathcal{H}^{n-m}$ be the Hausdorff measure on $\mathbb{R}^n$ of dimension $n-m$, normalised so that $\mathcal{H}^d = \mathcal{L}^d$ on $\mathbb{R}^d$. Each level set $f^{-1}\{y\}$ is closed, hence $\mathcal{H}^{n-m}$-measurable.

The statement has two forms, which are two theorems in Lean.

**Non-negative form.** Let $g : \mathbb{R}^n \to [0, \infty]$ be Lebesgue measurable (in Lean: almost everywhere equal to a Borel function). Then $y \mapsto \int_{f^{-1}\{y\}} g\, d\mathcal{H}^{n-m}$ is Lebesgue measurable and
$$
\int_{\mathbb{R}^n} g\, Jf \, dx \;=\; \int_{\mathbb{R}^m}\Big(\int_{f^{-1}\{y\}} g \, d\mathcal{H}^{n-m}\Big)\, dy ,
$$
in $[0, \infty]$.

**Integrable form.** Let $g : \mathbb{R}^n \to \mathbb{R}$ be Lebesgue integrable. Then

1. for $\mathcal{L}^m$-almost every $y$, $g$ is $\mathcal{H}^{n-m}$-integrable on $f^{-1}\{y\}$;
2. $g\,Jf$ is Lebesgue integrable on $\mathbb{R}^n$;
3. $y \mapsto \int_{f^{-1}\{y\}} g\, d\mathcal{H}^{n-m}$ (taken as $0$ where $g$ is not integrable on the level set) is Lebesgue integrable on $\mathbb{R}^m$; and
4. $\displaystyle \int_{\mathbb{R}^n} g\, Jf\, dx = \int_{\mathbb{R}^m}\Big(\int_{f^{-1}\{y\}} g\, d\mathcal{H}^{n-m}\Big) dy$.

## Why it matters

It is the change-of-variables formula for Lipschitz maps ([[Coarea-Formula-Lipschitz]] says it for indicator functions of sets). For $n = m$ it is the change of variables with multiplicity, $\int g\,|\det Df|\,dx = \int \sum_{x \in f^{-1}\{y\}} g(x)\,dy$ (compare [[Change-Of-Variables-Multiplicity]]). It gives polar coordinates (Theorem 3.12, see [[Polar-Coordinates-Hausdorff-Measure]]) and the integration over level sets of a scalar function (Theorem 3.13, see [[Coarea-Scalar-Level-Sets]]).

## Proof idea

The Lean proof follows the book: the formula for indicator functions is [[Coarea-Formula-Lipschitz]], the non-negative case is built from it, and the signed case splits $g = g^+ - g^-$. It departs from the book in the following ways.

**Non-negative form, for a Borel function $g$.** The book writes $g = \sum_i \tfrac{1}{i}\chi_{A_i}$ with measurable sets $A_i$ (its Theorem 1.12) and uses monotone convergence. The Lean proof instead uses the induction principle for measurable functions with values in $[0,\infty]$: indicator functions of measurable sets (the coarea formula), finite sums and monotone suprema (monotone convergence on both sides). The same induction proves that the slice integral is measurable, a conclusion the book uses without comment, and which is not covered by Lemma 3.5 (ii), since that is stated for indicator functions. The formula for a measurable set $A$ that is merely Lebesgue measurable is already in [[Coarea-Formula-Lipschitz]].

**Non-negative form, for a function that is only almost everywhere measurable.** Choose a Borel function $g'$ with $g = g'$ almost everywhere. The set $N = \{g \neq g'\}$ is Lebesgue null, so by Lemma 3.5 (iii) ([[Lipschitz-Coarea-Slices]]) the slice $N \cap f^{-1}\{y\}$ is $\mathcal{H}^{n-m}$-null for almost every $y$. Hence the slice integrals of $g$ and $g'$ agree for almost every $y$, and so do the two sides of the formula. The book does not need this step because it takes the $A_i$ Lebesgue measurable and uses [[Coarea-Formula-Lipschitz]] for them.

**Integrable form.** The book says "write $g = g^+ - g^-$ and use Case 1". The Lean proof also has to prove the four conclusions, because a Bochner integral is $0$ for an integrand that is not integrable, and so the equation alone could hold by junk values (see Fidelity). The Jacobian, with the derivative read as $0$ where $f$ is not differentiable, is at most $K^m$ everywhere, where $K$ is a Lipschitz constant of $f$ (`jacGE_fderiv_le_pow`), so $g^\pm J f$ have finite integral. By the non-negative form $\int_{\mathbb{R}^m}\int_{f^{-1}\{y\}} g^\pm\,d\mathcal{H}^{n-m}\,dy = \int g^\pm Jf < \infty$, which gives: the slice integral of $g^\pm$ is finite for almost every $y$ (this is conclusion 1), it is integrable in $y$ (conclusion 3), and subtracting gives the equation (conclusion 4).

## Fidelity

This is Evans and Gariepy (2015), Theorem 3.11 ("Integration over level sets"), printed p. 139, with the proof on the same page, checked against the PDF. The book assumes $n \ge m$ and $f$ Lipschitz, and $g$ "$\mathcal{L}^n$-summable". The formal statement has these hypotheses. The differences:

- **Extra conclusions.** The book states two conclusions, (i) and (ii). The formal integrable form has two more: that $g\,Jf$ is integrable and that the slice integral is integrable in $y$. They are not hypotheses and the book's proof gives them (see the Proof idea); they are stated because the Lebesgue integral of a function that is not integrable is $0$ in Lean, and a statement of the equation alone would then be satisfied also by two junk values of $0$ and $0$, or by one junk value and one true value. The non-negative form has one extra conclusion, the measurability of $y \mapsto \int_{f^{-1}\{y\}} g\,d\mathcal{H}^{n-m}$, which the book uses to write the integral.
- **"Summable".** It is read as Lebesgue integrable: `Integrable g volume`. For the non-negative form, "measurable" is `AEMeasurable g volume`, the Lebesgue σ-algebra, and $g$ may take the value $\infty$; the book's Case 1 is for real $g \ge 0$, so this is slightly more general.
- **Where the slice integral is junk.** In conclusion 3 the inner integral is the Bochner integral over $f^{-1}\{y\}$ with respect to $\mathcal{H}^{n-m}$, which is $0$ for the $y$ in the null set where $g$ is not integrable on the slice. This does not change the outer integral.
- **The Jacobian and $\mathcal{H}^{n-m}$** are as in [[Coarea-Formula-Lipschitz]]: $Jf = \sqrt{\det(Df\,Df^*)}$, equal to the book's $[\![Df]\!]$ by Theorem 3.6 (ii); `fderiv` is $0$ where $f$ is not differentiable, a null set where the integrand is $0$ if $m \ge 1$; $\mathcal{H}^0$ is counting measure and $\mathcal{H}^n = \mathcal{L}^n$ on $\mathbb{R}^n$ when $m = 0$.
- **Misprints.** In the proof, Case 1, the last two integrals in $dy$ are printed over $\mathbb{R}^n$ and the statement prints "Lipschiz" (row 10 of `paper_registry/misprints/EvansGariepy2015.md`); the formal statement integrates over $\mathbb{R}^m$, the space of $y$.
- **The Lipschitz constant.** $K$ is a hypothesis of Lean (the map is `LipschitzWith K f`) and does not appear in the conclusion.
- **Edge cases.** For $m = 0$, $\mathbb{R}^0$ is a point, $Jf = 1$, $f^{-1}\{y\} = \mathbb{R}^n$ and the formula reads $\int g = \int g\, d\mathcal{H}^n$. For $n = m$ with $f = 2\cdot\mathrm{id}$ on $\mathbb{R}^n$, $Jf = 2^n$, each level set is one point, $\mathcal{H}^0$ is counting measure and the formula is $2^n\int g(x)\,dx = \int g(y/2)\,dy$, the linear change of variables. For the projection of $\mathbb{R}^n$ to its first $m$ coordinates $Jf = 1$ and it is Fubini's theorem. So the statement is not vacuous.

## References

- [@evansgariepy2015, Theorem 3.11, p. 139] generalized: stated there as here for $f$ Lipschitz, $n \ge m$ and $g$ summable, with the integrability of $g\,Jf$ and of the slice integral added as conclusions, and a non-negative form with values in $[0, \infty]$. Anchor: "Integration over level sets".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.CoareaIntegration`

**Lean:** `AnalysisBase.GeometricMeasure.lintegral_mul_jacobian_eq_lintegral_lintegral_preimage_singleton`, in `AnalysisBase.GeometricMeasure.CoareaIntegration`

```lean
AnalysisBase.GeometricMeasure.lintegral_mul_jacobian_eq_lintegral_lintegral_preimage_singleton
  {n m : ℕ} (hmn : m ≤ n) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : NNReal}
  (hf : LipschitzWith K f) {g : EuclideanSpace ℝ (Fin n) → ENNReal}
  (hg : AEMeasurable g MeasureTheory.volume) :
  AEMeasurable
      (fun y =>
        ∫⁻ (x : EuclideanSpace ℝ (Fin n)) in f ⁻¹' {y},
          g x ∂MeasureTheory.Measure.euclideanHausdorffMeasure (n - m))
      MeasureTheory.volume ∧
    ∫⁻ (x : EuclideanSpace ℝ (Fin n)),
        g x *
          ENNReal.ofReal √(LinearMap.det (↑(fderiv ℝ f x) ∘ₗ LinearMap.adjoint ↑(fderiv ℝ f x))) =
      ∫⁻ (y : EuclideanSpace ℝ (Fin m)),
        ∫⁻ (x : EuclideanSpace ℝ (Fin n)) in f ⁻¹' {y},
          g x ∂MeasureTheory.Measure.euclideanHausdorffMeasure (n - m)
```

**Proof record:** [[Coarea-Integration-Over-Level-Sets.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
