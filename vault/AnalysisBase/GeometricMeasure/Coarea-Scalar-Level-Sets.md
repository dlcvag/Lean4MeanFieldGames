---
type: "theorem"
title: "Integration over level sets of a Lipschitz function"
summary: "For a Lipschitz function f from R^n to R, the integral of |Df| equals the integral over t of the (n-1)-dimensional Hausdorff measure of the level set {f = t}; if |Df| is bounded below almost everywhere, the integral of g over {f > t} is the integral over s > t of the integral of g/|Df| over {f = s}, and its derivative in t is minus the level-set integral."
tags: ["analysis", "geometric-measure", "measure-theory", "coarea", "lipschitz", "level-sets"]
aliases: ["Theorem 3.13", "Coarea formula for functions"]
lean: ["AnalysisBase.GeometricMeasure.lintegral_enorm_fderiv_eq_lintegral_euclideanHausdorffMeasure_preimage_singleton", "AnalysisBase.GeometricMeasure.integrable_levelSet_div_and_integral_superlevelSet_eq", "AnalysisBase.GeometricMeasure.ae_hasDerivAt_integral_superlevelSet"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.ScalarCoarea"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $f : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz continuous. By Rademacher's theorem $Df(x)$ exists for $\mathcal{L}^n$-almost every $x$, and $|Df(x)|$ is the operator norm of $Df(x)$, which is the length of the gradient; where $f$ is not differentiable the derivative is read as $0$. Let $\mathcal{H}^{n-1}$ be the $(n-1)$-dimensional Hausdorff measure on $\mathbb{R}^n$, normalised so that $\mathcal{H}^d = \mathcal{L}^d$ on $\mathbb{R}^d$.

**(i)** $$\int_{\mathbb{R}^n} |Df|\, dx \;=\; \int_{-\infty}^{\infty} \mathcal{H}^{n-1}\big(\{f = t\}\big)\, dt ,$$ both sides in $[0, \infty]$.

**(ii)** Assume in addition that $\operatorname{ess\,inf}|Df| > 0$, where the essential infimum is taken in $[0, \infty]$ over $\mathbb{R}^n$ with respect to $\mathcal{L}^n$, and let $g : \mathbb{R}^n \to \mathbb{R}$ be Lebesgue integrable. Write $\Phi(s) := \int_{\{f = s\}} \frac{g}{|Df|}\, d\mathcal{H}^{n-1}$. Then for $\mathcal{L}^1$-almost every $s$, $g/|Df|$ is $\mathcal{H}^{n-1}$-integrable on $\{f = s\}$, the function $\Phi$ is Lebesgue integrable on $\mathbb{R}$, and for **every** $t \in \mathbb{R}$
$$
\int_{\{f > t\}} g\, dx \;=\; \int_t^\infty \Phi(s)\, ds .
$$

**(iii)** Under the hypotheses of (ii), for $\mathcal{L}^1$-almost every $t$ the function $\tau \mapsto \int_{\{f > \tau\}} g\,dx$ is differentiable at $t$ with derivative
$$
\frac{d}{dt}\int_{\{f > t\}} g\, dx \;=\; -\int_{\{f = t\}} \frac{g}{|Df|}\, d\mathcal{H}^{n-1} .
$$

## Why it matters

(i) is the coarea formula for a function (a Lipschitz map to $\mathbb{R}$, $m = 1$), the "curvilinear Fubini" along level sets; (ii) and (iii) give the integral over a superlevel set and its rate of change as integrals over the level sets. The book uses this theorem for Theorem 3.14; the Lean proof of that theorem, [[Distance-Level-Sets-Measure]], uses [[Coarea-Formula-Lipschitz]] directly.

## Proof idea

The Lean proof follows the book, with $m = 1$, through the isometry $\mathbb{R} \cong \mathbb{R}^1$ that preserves volume, which turns a function into a map to $\mathbb{R}^1$ and does not change $\mathcal{H}^{n-1}$ on the domain. For $\iota \circ f$ the Jacobian is $\sqrt{\det(D(\iota f)\, D(\iota f)^*)} = |Df|$, because $Df\,Df^*$ is multiplication by $|Df|^2$ on $\mathbb{R}$ (the book's "observe that $Jf = |Df|$"). The departures:

- **(i)** is the formula of [[Coarea-Formula-Lipschitz]] for $A = \mathbb{R}^n$. The book does not discuss $n = 0$; the Lean proof treats it separately: both sides are $0$, because $\mathbb{R}^0$ is a point, $Df = 0$, and the level sets $\{f = t\}$ are empty except for the single $t = f(0)$.
- **(ii).** The hypothesis $\operatorname{ess\,inf}|Df| > 0$ gives a constant $c > 0$ with $|Df| \ge c$ almost everywhere, and forces $n \ge 1$ (for $n = 0$ the derivative is $0$ and the essential infimum is $0$). The Lean proof then applies the integrable form of [[Coarea-Integration-Over-Level-Sets]] (scalar version) twice: to $h = g/|Df|$, which is integrable since $|h| \le |g|/c$ (the book does not mention this use of the hypothesis), with $h|Df| = g$ almost everywhere; and to $\mathbf{1}_{\{f>t\}}h$. The slice integral of $\mathbf{1}_{\{f > t\}}h$ over $\{f = s\}$ is $\mathbf{1}_{\{s > t\}}\Phi(s)$, since $f = s$ on the slice, and this gives $\int_{\{f>t\}} g = \int_t^\infty \Phi$.
- **(iii)** is the Lebesgue differentiation theorem (`LocallyIntegrable.ae_hasDerivAt_integral`): $\int_{\{f>t\}} g = \big(\int_{\mathbb{R}}\Phi - \int_{(-\infty,0]}\Phi\big) - \int_0^t\Phi$, so the function is $C - \int_0^t \Phi$ for a constant $C$, and since $\Phi$ is integrable it has derivative $-\Phi(t)$ at almost every $t$.
- **The sets $\partial E_s$ and $\{f = s\}$.** The book's proof of (ii) writes the level set as $\partial E_s$ with $E_s = \{f > s\}$, and the Lean statement and proof use $\{f = s\}$, which is what the printed statement says. See Fidelity.

## Fidelity

This is Evans and Gariepy (2015), Theorem 3.13 ("Integration over level sets"), printed p. 140, with the proof on p. 141, checked against the PDF. The formal statements have the book's hypotheses; $f$ is a function on $\mathbb{R}^n$ with values in $\mathbb{R}$ (not in $\mathbb{R}^1$). The differences:

- **$|Df|$ and $g/|Df|$.** $|Df(x)|$ is `‖fderiv ℝ f x‖`, the operator norm of the derivative, which equals the Euclidean norm of the gradient. Where $f$ is not differentiable, `fderiv` is $0$, so $|Df| = 0$ there. In (ii) and (iii) $g/|Df|$ is the real quotient, with $g/0 = 0$ in Lean. The exceptional set where $f$ is not differentiable or $|Df| < c$ is $\mathcal{L}^n$-null (by Rademacher and by the hypothesis). By Lemma 3.5 (iii) ([[Lipschitz-Coarea-Slices]]) such a null set meets $\{f = s\}$ in an $\mathcal{H}^{n-1}$-null set for almost every $s$, so the junk values do not change $\Phi(s)$ for almost every $s$, and the statements are the book's.
- **`essInf` in $[0, \infty]$.** The hypothesis is `0 < essInf (fun x => ‖fderiv ℝ f x‖ₑ) volume`, the essential infimum of $|Df|$ as an extended real in $[0, \infty]$. It is equivalent to the existence of $c > 0$ with $|Df| \ge c$ almost everywhere. Changing $|Df|$ on a null set, such as the non-differentiability set, does not change it.
- **Extra integrability conclusions.** (ii) states, beyond the equation, that $g/|Df|$ is integrable on almost every level set and that $\Phi$ is integrable, as in [[Coarea-Integration-Over-Level-Sets]]: the Bochner integral is $0$ for a function that is not integrable, so without these conclusions the equation could be satisfied by junk values. The book does not state them; its proof gives them, because $|g/|Df|| \le |g|/c$ and the coarea formula applies to $|g|/c$.
- **The integrals.** $\int_{\{f>t\}} g$ is over $f^{-1}(t, \infty)$, which is open, and $\int_t^\infty$ is over $(t, \infty)$. (iii) is stated as `HasDerivAt`, so the function is differentiable at the almost every $t$, as the book says.
- **$n = 0$.** (i) holds, both sides being $0$, as shown above. In (ii) and (iii) the hypothesis $\operatorname{ess\,inf}|Df| > 0$ fails for $n = 0$, so they hold vacuously. The book's setting has $n \ge 1$ implicitly. For $n = 0$ the exponent $n - 1$ is a natural-number subtraction equal to $0$; it plays no role as the statements hold.
- **The book's $\partial E_s$.** In the proof of (ii), printed p. 141, the second and third lines of the chain integrate over $\partial E_s$ with $E_s = \{f > s\}$; the statement of (ii) and (iii) has $\{f = s\}$. These are not the same set. Since $f$ is continuous, $\partial E_s = \{f = s\} \cap \overline{\{f > s\}} \subseteq \{f = s\}$, and the difference $\{f = s\} \setminus \partial E_s$ is the set of $x$ with $f(x) = s$ that have a neighbourhood $U$ on which $f \le s$. At a point of differentiability in such a $U \cap \{f = s\}$, $f$ has a local maximum, so $Df = 0$. Under the hypothesis $\operatorname{ess\,inf}|Df| > 0$ the set $\{|Df| = 0\} \cup \{\text{non-differentiability}\}$ is $\mathcal{L}^n$-null, so the difference $D_s$ is contained in an $\mathcal{L}^n$-null set $N$ which does not depend on $s$ (namely $N = $ the set of points where $f$ is not differentiable or $|Df| < c$). By Lemma 3.5 (iii), $\mathcal{H}^{n-1}(N \cap \{f = s\}) = 0$ for almost every $s$, hence $\mathcal{H}^{n-1}(\{f = s\} \setminus \partial E_s) = 0$ for almost every $s$. So the two sets differ, in general, but only by an $\mathcal{H}^{n-1}$-null set for almost every $s$, which is all the integral over $s$ needs, and the book's formula with $\partial E_s$ is true as printed. For individual $s$ they can differ by a set of positive measure: for $n = 1$ and $f(x) = -|x|$ (so $|Df| = 1$ off $0$), $E_0 = \emptyset$, $\partial E_0 = \emptyset$ and $\{f = 0\} = \{0\}$, of $\mathcal{H}^0$-measure $1$. Since the printed formula is true, this is not in the misprint list.
- **Examples (non-vacuity).** (i): $f(x) = \max(1 - |x|, 0)$ has $|Df| = \mathbf{1}_{B(0,1)}$ almost everywhere, so the left side is $\alpha(n)$; the level sets for $0 < t < 1$ are spheres of radius $1 - t$ with $\mathcal{H}^{n-1}$-measure $n\alpha(n)(1-t)^{n-1}$, whose integral over $(0,1)$ is $\alpha(n)$ (the level set at $t = 0$ is infinite, but it is a single $t$). (ii) and (iii): $f(x) = x_1$ has $|Df| = 1$; for $g = \mathbf{1}_{[0,1]^n}$, $\Phi(s) = \mathbf{1}_{[0,1]}(s)$, $\int_{\{x_1 > t\}} g = 1 - t$ for $t \in [0,1]$, and the derivative is $-1 = -\Phi(t)$ for $t \in (0, 1)$.

## References

- [@evansgariepy2015, Theorem 3.13, p. 140] generalized: stated there as here, with integrability conclusions added in (ii), and (i) also stated for $n = 0$ (where both sides are $0$). Anchor: "Integration over level sets".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.ScalarCoarea`

**Lean:** `AnalysisBase.GeometricMeasure.lintegral_enorm_fderiv_eq_lintegral_euclideanHausdorffMeasure_preimage_singleton`, in `AnalysisBase.GeometricMeasure.ScalarCoarea`

```lean
AnalysisBase.GeometricMeasure.lintegral_enorm_fderiv_eq_lintegral_euclideanHausdorffMeasure_preimage_singleton
  {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} (hf : LipschitzWith K f) :
  ∫⁻ (x : EuclideanSpace ℝ (Fin n)), ‖fderiv ℝ f x‖ₑ =
    ∫⁻ (t : ℝ), (MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1)) (f ⁻¹' {t})
```

**Proof record:** [[Coarea-Scalar-Level-Sets.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
