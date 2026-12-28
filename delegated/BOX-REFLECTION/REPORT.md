# Report: BOX-REFLECTION

## Summary of Work Done

We stated and proved all three target reflection results in `lean/AnalysisBase/Sobolev/BoxReflection.lean` (namespace `AnalysisBase.Sobolev`, 999 lines, zero `sorry`s) and wrote the matching proposal in `docs/proposals/BOX-REFLECTION.md`:

1. **`Box-Even-Reflection` (`box_even_reflection`)** — Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`), Lemma 9.2, printed p. 273 (PDF p. 288):
   - For $u : (\operatorname{Fin} n \to \mathbb{R}) \to \mathbb{R}$ of class $C^1$ on an open neighborhood $U$ of the closed box $Q_+ = \operatorname{Icc} a\, b$ (with $a \le b$), let $a' = \operatorname{Function.update} a\, i\, (2 a_i - b_i)$ be the lower corner of the box $Q = \operatorname{Icc} a'\, b$ doubled across the face $x_i = a_i$, and let $R(x) = \operatorname{Function.update} x\, i\, (2 a_i - x_i)$ be the coordinate reflection across $x_i = a_i$.
   - The even reflection $w(x) = \text{if } x_i < a_i \text{ then } u(R(x)) \text{ else } u(x)$ has candidate weak partial derivatives $g_j(x) = \text{if } x_i < a_i \text{ then } (\text{if } j = i \text{ then } -1 \text{ else } 1)\,\partial_j u(R(x)) \text{ else } \partial_j u(x)$.
   - Proved:
     1. The weak derivative identity $\int_{Q} w(x)\,\partial_j \varphi(x)\,dx = -\int_{Q} g_j(x)\,\varphi(x)\,dx$ for every $j : \operatorname{Fin} n$ and every $C^1$ test function $\varphi$ with `HasCompactSupport φ` and `tsupport φ ⊆ Ioo a' b`.
     2. The $L^p$ identity $\int_{Q} |w(x)|^p\,dx = 2 \int_{Q_+} |u(x)|^p\,dx$ for $1 \le p$.
     3. The componentwise weak-gradient $L^p$ identity $\int_{Q} |g_j(x)|^p\,dx = 2 \int_{Q_+} |\partial_j u(x)|^p\,dx$ for every $j : \operatorname{Fin} n$ and $1 \le p$.

2. **`Box-Odd-Reflection-C1` (`box_odd_reflection_c1`)** — Adapted from Brezis (`brezisFunctionalAnalysisSobolev2010`), Lemma 9.2, printed p. 273:
   - Under the same setup, if $u(x) = 0$ on the face $\{x \in \operatorname{Icc} a\, b \mid x_i = a_i\}$, the odd reflection $w(x) = \text{if } x_i < a_i \text{ then } -u(R(x)) \text{ else } u(x)$ is of class $C^1$ on the open doubled box $\operatorname{Ioo} a'\, b$ (`ContDiffOn ℝ 1 w (Ioo a' b)`), and its partial derivatives on $\operatorname{Ioo} a'\, b$ are explicitly given by
     $$\partial_j w(x) = \begin{cases} -\partial_j u(R(x)) & \text{if } j \ne i, \\ \partial_i u(R(x)) & \text{if } j = i \end{cases}$$
     for $x_i < a_i$ and $\partial_j u(x)$ for $x_i \ge a_i$.

3. **`Box-Higher-Order-Reflection-C1` (`box_higher_order_reflection_c1`)** — Evans, *Partial Differential Equations* (`evansPartialDifferentialEquations2010`), §5.4, Theorem 1, Step 1 of the proof, printed pp. 268–270 (PDF pp. 283–285):
   - Adapted from the half-ball to a box $\operatorname{Icc} a\, b$ reflected into the half-sized slab $\operatorname{Icc} a'\, b$ with $a' = \operatorname{Function.update} a\, i\, (a_i - (b_i - a_i)/2)$, where both reflected points $R_1(x) = \operatorname{Function.update} x\, i\, (2 a_i - x_i)$ and $R_2(x) = \operatorname{Function.update} x\, i\, ((3 a_i - x_i)/2)$ lie in $\operatorname{Icc} a\, b$ whenever $x \in \operatorname{Icc} a'\, b$ has $x_i \le a_i$.
   - The higher-order reflection $w(x) = \text{if } x_i < a_i \text{ then } -3 u(R_1(x)) + 4 u(R_2(x)) \text{ else } u(x)$ satisfies:
     1. `∀ x ∈ Icc a' b, ContDiffAt ℝ 1 w x` (so $w$ is $C^1$ in a neighborhood of every point of the closed extended box $\operatorname{Icc} a'\, b$, including across the reflection face $x_i = a_i$) and `ContDiffOn ℝ 1 w (Ioo a' b)`.
     2. Explicit piecewise formula for $\partial_j w(x)$ on $\operatorname{Icc} a'\, b$, with normal derivative weights $(-3)(-1) = 3$ and $4(-1/2) = -2$ summing to $1$ on $x_i = a_i$, and tangential derivative weights $-3$ and $4$ summing to $1$ on $x_i = a_i$.
     3. Explicit $L^p$ and componentwise $W^{1,p}$ bounds for $1 \le p$:
        $$\int_{\operatorname{Icc} a'\, b} |w(x)|^p\,dx \le 7^p \cdot 18 \int_{\operatorname{Icc} a\, b} |u(x)|^p\,dx,$$
        $$\int_{\operatorname{Icc} a'\, b} |\partial_j w(x)|^p\,dx \le 7^p \cdot 18 \int_{\operatorname{Icc} a\, b} |\partial_j u(x)|^p\,dx.$$

## Points of Potential Uncertainty / Design Notes

- **Coordinate representation (`Fin n → ℝ`):** Per `TASK.md`, we used `Fin n → ℝ` rather than `EuclideanSpace ℝ (Fin n)` because no Euclidean norm enters any of the three statements, and `Fin n → ℝ` matches `Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean` (`integral_divergence_of_hasFDerivWithinAt_off_countable`) directly.
- **Integral form of $L^p$ / $W^{1,p}$ identities and bounds:** Rather than using `MeasureTheory.eLpNorm` in `ℝ≥0∞`, we wrote the $L^p$ identities and bounds directly as real Bochner set integrals $\int_{\operatorname{Icc} a'\, b} |w(x)|^p\,dx = 2 \int_{\operatorname{Icc} a\, b} |u(x)|^p\,dx$ (which raised to the $1/p$ power is the $2^{1/p}$ norm relation of Brezis Lemma 9.2) and $\le 7^p \cdot 18 \int_{\operatorname{Icc} a\, b} |u(x)|^p\,dx$ for $1 \le p$. Since all integrands are continuous on compact boxes, their Bochner integrals are finite and non-vacuous without needing extra integrability hypotheses.
- **Smoothness hypothesis on $u$:** We assumed $u$ is $C^1$ on an open set $U \supseteq \operatorname{Icc} a\, b$ (`IsOpen U`, `Icc a b ⊆ U`, `ContDiffOn ℝ 1 u U`), which is standard in Lean/Mathlib for "class $C^1$ on the closed box $\overline{Q_+}$" so that `fderiv ℝ u x` is unambiguously the classical derivative on $\operatorname{Icc} a\, b$ including on the boundary faces.

## What Surprised Us

- **Folding the test function in `box_even_reflection`:** Instead of needing a separate trace/boundary integral theorem to show that the boundary integrals on the interface $\{x_i = a_i\}$ cancel between the two halves of the doubled box, folding the test function $\varphi$ into $\Phi(y) = (\text{if } j = i \text{ then } -1 \text{ else } 1)\,\varphi(R(y)) + \varphi(y)$ on $\operatorname{Icc} a\, b$ makes $\Phi$ vanish identically on *both* the lower face $y_i = a_i$ (for $j = i$ by cancellation $\varphi(y) - \varphi(y) = 0$; for $j \ne i$ because $y$ lies on the outer boundary of $\operatorname{Icc} a'\, b$ where $\varphi = 0$) and the upper face $y_i = b_i$ (where both $y$ and $R(y)$ lie on the outer boundary of $\operatorname{Icc} a'\, b$). A single application of Mathlib's divergence theorem on $\operatorname{Icc} a\, b$ (`integral_divergence_of_hasFDerivWithinAt_off_countable` with a single-component vector field) then proves the weak derivative identity cleanly.
- **General $C^1$ gluing lemma across a coordinate hyperplane (`contDiffAt_if_lt_coord_of_eq`):** Using `hasFDerivAt_iff_isLittleO` together with `IsLittleO.piecewise`, proving that $w(x) = \text{if } x_i < c \text{ then } f_1(x) \text{ else } f_2(x)$ is `ContDiffAt ℝ 1` across the hyperplane $x_i = c$ required only pointwise agreement of $f_1, f_2$ and their coordinate partial derivatives on $\{x \mid x_i = c\}$ near $x_0$. Both `box_odd_reflection_c1` and `box_higher_order_reflection_c1` followed directly from this single gluing lemma.
