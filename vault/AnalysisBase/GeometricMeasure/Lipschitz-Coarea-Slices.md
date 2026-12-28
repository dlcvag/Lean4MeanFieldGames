---
type: "theorem"
title: "Slices of a measurable set by a Lipschitz map and the coarea inequality"
summary: "For a Lipschitz map f from R^n to R^m with m at most n and a Lebesgue measurable set A, almost every slice A meet f^{-1}{y} is H^{n-m}-measurable, the slice measure is measurable in y, and its integral is at most a constant times Lip(f)^m times the volume of A."
tags: ["analysis", "geometric-measure", "measure-theory", "coarea", "lipschitz"]
aliases: []
lean: ["AnalysisBase.GeometricMeasure.ae_nullMeasurableSet_inter_preimage_singleton_of_lipschitz", "AnalysisBase.GeometricMeasure.ae_isCaratheodory_inter_preimage_singleton_of_lipschitz", "AnalysisBase.GeometricMeasure.aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_of_lipschitz", "AnalysisBase.GeometricMeasure.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_le"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.LipschitzCoareaSlices"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $m \le n$ be natural numbers, let $f : \mathbb{R}^n \to \mathbb{R}^m$ be Lipschitz continuous with a Lipschitz constant $K \ge 0$ (so $|f(x) - f(x')| \le K|x - x'|$), and let $A \subseteq \mathbb{R}^n$ be Lebesgue measurable (null-measurable for $\mathcal{L}^n$). Write $\mathcal{H}^{n-m}$ for the $(n-m)$-dimensional Hausdorff measure on $\mathbb{R}^n$ normalised so that $\mathcal{H}^k = \mathcal{L}^k$ on $\mathbb{R}^k$, which is Mathlib's Euclidean Hausdorff measure of dimension $n-m$ (for $n = m$ it is counting measure), and let $\alpha(k) = \mathcal{L}^k(B(0,1))$ be the volume of the unit ball of $\mathbb{R}^k$. Then:

1. **(i)** For $\mathcal{L}^m$-almost every $y \in \mathbb{R}^m$ the slice $A \cap f^{-1}\{y\}$ is $\mathcal{H}^{n-m}$-measurable. Two forms are proved: it is null-measurable for the measure $\mathcal{H}^{n-m}$, and it is measurable in the sense of Carathéodory for the outer measure $\mathcal{H}^{n-m}$.
2. **(ii)** The function $y \mapsto \mathcal{H}^{n-m}(A \cap f^{-1}\{y\})$, from $\mathbb{R}^m$ to $[0, \infty]$, is $\mathcal{L}^m$-measurable, in the form: it agrees $\mathcal{L}^m$-almost everywhere with a Borel function.
3. **(iii)** The lower integral satisfies
$$
\int_{\mathbb{R}^m} \mathcal{H}^{n-m}(A \cap f^{-1}\{y\})\, dy \;\le\; \frac{\alpha(n-m)\,\alpha(m)}{\alpha(n)}\, K^m\, \mathcal{L}^n(A),
$$
with the integral in $[0, \infty]$, $K^0 = 1$, and the arithmetic of $[0, \infty]$ on the right side (where $0 \cdot \infty = 0$). See [[Linear-Coarea-Slice-Measurable-Euclidean]] and [[Linear-Coarea-Formula-Euclidean]] for the same two statements for a linear map, where (iii) is an equality with the Jacobian in place of $K^m$ times the constant.

## Why it matters

Part (iii) is the Lipschitz coarea inequality, and (i) and (ii) make the integral meaningful. They are the first step towards the coarea formula for Lipschitz maps, where $K^m \alpha(n-m)\alpha(m)/\alpha(n)$ is replaced by the Jacobian of $f$, and then towards the coarea formula for Sobolev and BV functions.

## Proof idea

The proof follows the book's four steps and then departs from it in how the pieces are assembled.

**Step 1, the bound (⋆), for every set $A$** (`exists_measurable_slice_bound`). For each $j$, Mathlib's Besicovitch covering lemma gives closed balls $B^j_i$ of radius at most $1/(j+1)$ covering $A$ with $\sum_i \mathcal{L}^n(B^j_i) \le \mathcal{L}^n(A) + 1/(j+1)$ (the book says "there exist closed balls"). Put $g^j_i = \alpha(n-m)\, r_i^{\,n-m}\, 1_{f(B^j_i)}$, which is Borel because $f(B^j_i)$ is compact. For every $y$, $\mathcal{H}^{n-m}(A \cap f^{-1}\{y\}) \le \liminf_j \sum_i g^j_i(y) =: G(y)$, from the definition of Hausdorff measure with the covers $B^j_i \cap f^{-1}\{y\}$ (only the pieces meeting the slice are used, which also handles $n = m$, where $0^0 = 1$ would otherwise count empty pieces). Fatou's lemma and the isodiametric inequality in $\mathbb{R}^m$, with $\operatorname{diam} f(B) \le K \operatorname{diam} B$, give $\int G \le \frac{\alpha(n-m)\alpha(m)}{\alpha(n)} K^m \mathcal{L}^n(A)$. So there is a Borel $G \ge \mathcal{H}^{n-m}(A \cap f^{-1}\{\cdot\})$ with that integral bound. The proof uses the radius where the book uses half the diameter, which only makes the estimate cruder in a harmless way.

**Case 1, $A$ compact** (`measurable_hausdorffMeasure_inter_preimage_singleton_of_isCompact`). As in the book, the set $U_i$ of those $y$ whose slice is covered by open sets of diameter at most $1/i$ with total cost below $t + 1/i$ is open, because the slice is compact and $f$ is continuous, and $\bigcap_i U_i = \{y : \mathcal{H}^{n-m}(A \cap f^{-1}\{y\}) \le t\}$. The Lean version uses countable open covers (the book uses finitely many) and passes to a finite subcover inside the openness proof, and it enlarges covering sets slightly to open ones using Mathlib's `thickening`, which the book does with "we may assume the $S_j$ are open". So $y \mapsto \mathcal{H}^{n-m}(A \cap f^{-1}\{y\})$ is Borel.

**Case 2, $A$ open.** $A$ is an increasing union of compact sets, and $\mathcal{H}^{n-m}(A \cap f^{-1}\{y\})$ is the supremum of the measures of the compact slices, so it is Borel.

**Case 3, $A$ measurable of finite measure.** Choose open sets $V_1 \supseteq V_2 \supseteq \cdots \supseteq A$ with $\mathcal{L}^n(V_1) < \infty$ and $\mathcal{L}^n(\bigcap V_i \setminus A) = 0$. Here the proof departs from the book. The book shows $\limsup_i \int^* |\mathcal{H}^{n-m}(V_i \cap f^{-1}\{y\}) - \mathcal{H}^{n-m}(A \cap f^{-1}\{y\})|\,dy = 0$ and concludes almost everywhere convergence, but that gives convergence in measure and so a subsequence only. In Lean the slice measures of the decreasing sets $V_i$ are non-increasing in $i$ at every $y$. By (⋆) for $V_1$, they are finite for almost every $y$, and then they converge to the measure of the slice of $\bigcap_i V_i$ (continuity from above), which by (⋆) for the null set $\bigcap V_i \setminus A$ equals that of the slice of $A$ for almost every $y$. So the whole sequence converges almost everywhere, and the limit is a.e. equal to a Borel function by Case 2.

**Case 4, $A$ of infinite measure.** Exhaust by $A \cap \overline{B}(0, k)$, as in the book, with increasing slices.

**Order of the cases and the Borel superset.** The book proves (i) at the end of Case 3 and (iii) from (⋆) after (ii). The Lean proof first takes, for a null-measurable $A$, a Borel set $W \supseteq A$ with $\mathcal{L}^n(W \setminus A) = 0$. By (⋆) applied to the null set $W \setminus A$, for almost every $y$ the set $(W \setminus A) \cap f^{-1}\{y\}$ is $\mathcal{H}^{n-m}$-null, so that $A \cap f^{-1}\{y\}$ differs from the Borel set $W \cap f^{-1}\{y\}$ by a null set. This gives (i) at once (a Borel set is measurable and a null set is null-measurable, and then Carathéodory measurable as well), and it reduces (ii) to Borel $W$, which is Cases 1 to 4 for $W$ (Cases 2 to 4 are stated for open sets, Borel sets of finite measure and Borel sets). Part (iii) is (⋆) applied to $A$ itself.

## Fidelity

This is Evans and Gariepy (2015), Lemma 3.5, printed p. 128, with the proof on pp. 128 to 131. The standing assumption of Section 3.4 (printed p. 126) is $n \ge m$, and the sentence before Lemma 3.5 (p. 127) is "Henceforth we assume $f : \mathbb{R}^n \to \mathbb{R}^m$ is Lipschitz continuous". The lemma itself reads "Let $A \subseteq \mathbb{R}^n$ be $\mathcal{L}^n$-measurable, $n \ge m$." The formal statement has the same hypotheses: $m \le n$, $f$ Lipschitz, $A$ Lebesgue measurable. The differences:

- **(i) in two forms.** The book says $A \cap f^{-1}\{y\}$ is "$\mathcal{H}^{n-m}$-measurable", which is Carathéodory measurability for the outer measure $\mathcal{H}^{n-m}$. The first Lean form, `NullMeasurableSet` for the measure $\mathcal{H}^{n-m}$, is stronger (a null-measurable set is Carathéodory measurable) and is what the proof gives. The second, Mathlib's `MeasurableSet` for the Carathéodory σ-algebra of the outer measure, is the literal one and is derived from the first.
- **(ii) as `AEMeasurable`.** "$\mathcal{L}^m$-measurable" for a $[0,\infty]$-valued function is stated as `AEMeasurable` for Lebesgue measure on $\mathbb{R}^m$, equality almost everywhere with a Borel function. This is the same convention as for the linear coarea formula, and is exactly the book's notion because Lebesgue measurable is Borel up to a null set.
- **The constant $K$.** The book has $\mathrm{Lip}\, f$, the least Lipschitz constant (Definition 3.1(ii), printed p. 102). The formal statement is for every Lipschitz constant $K$ (as an element of $[0,\infty)$). Taking $K = \mathrm{Lip}\, f$ is the book's statement, and the statement for all $K$ follows from it, so they are equivalent.
- **$\mathcal{H}^{n-m}$ is `μHE[n - m]`.** The book's $\mathcal{H}^s$ (Definition 2.1, printed p. 81) is $\lim_\delta \inf \sum \alpha(s)(\operatorname{diam} C_j/2)^s$, with $\alpha(s) = \pi^{s/2}/\Gamma(s/2+1)$, so that $\mathcal{H}^k = \mathcal{L}^k$ on $\mathbb{R}^k$. Mathlib's `μH[d]` has no normalising factor, and `μHE[d]` is the multiple of it that equals Lebesgue measure on $\mathbb{R}^d$. The book's $\mathcal{H}^d$ is $\alpha(d)/2^d$ times `μH[d]`, since $\alpha(d)(\operatorname{diam} C/2)^d = (\alpha(d)/2^d)(\operatorname{diam} C)^d$, and Lean proves that `μHE[d]` is the same multiple of `μH[d]` on every metric space (`euclideanHausdorffMeasure_eq_smul`). So `μHE[d]` is the book's $\mathcal{H}^d$ on every subset of $\mathbb{R}^n$. For $d = 0$ it is counting measure, as the book's $\mathcal{H}^0$.
- **The constant is the book's.** $\alpha(k)$ is the volume of the unit ball of $\mathbb{R}^k$ (`volume (ball 0 1)` in `EuclideanSpace ℝ (Fin k)`). The quotient is taken in $[0,\infty]$ and $0 < \alpha(n) < \infty$, so no junk value occurs. The Lean integral is the lower integral in $[0, \infty]$. The book writes the upper integral $\int^*$ in (⋆), and by (ii) the slice function is a.e. equal to a Borel function, so the two agree.
- **Measurability of $A$ is not used in (iii).** The bound (⋆) holds for every $A \subseteq \mathbb{R}^n$, and the proof of (iii) uses nothing about $A$. The hypothesis is kept because the book assumes it and because (i) and (ii) need it, so that the four statements share one set of hypotheses. This also is a strengthening of (iii) available from the proof.
- **Case 3 uses decreasing slices** instead of the limit printed in the book, as explained in the Proof idea.
- **The case $m = n$.** The statement includes it ($\mathcal{H}^0$ is counting measure, and (iii) reads $\int \#(A \cap f^{-1}\{y\})\,dy \le K^n \mathcal{L}^n(A)$), as does the book. For $n = m$ the only null set of counting measure is the empty set, so (i) says that the slice is a Borel set for almost every $y$. This holds because $(W \setminus A) \cap f^{-1}\{y\}$ is empty for almost every $y$. The proof handles all $m \le n$ uniformly.

Misprints (see `paper_registry/misprints/EvansGariepy2015.md`): row 3. In Case 3 (printed p. 131) the second upper integral is over $\mathbb{R}^n$ and the argument of $\mathcal{H}^{n-m}$ lacks its closing parenthesis, where $\mathbb{R}^m$ is meant. The statement is not affected. Row 4 concerns Lemma 3.6 and does not affect this note. The printed Case 3 argument yields only a subsequence, as explained in the Proof idea, and this note's proof avoids it. That is an imprecision of the printed proof, not of the statement.

Vacuity check: the statement is not vacuous. For $f$ the projection onto the first $m$ coordinates and $A$ a cube, the slices are $(n-m)$-dimensional cubes with the expected Hausdorff measure. Measurability is asserted in each of (i) and (ii) and is not assumed, there is no integrand evaluated outside its domain, and the only division, in the constant, has a positive finite denominator.

## References

- [@evansgariepy2015, Lemma 3.5, p. 128] variant: stated there as here for $f$ Lipschitz, $n \ge m$ and $A$ $\mathcal{L}^n$-measurable, with $\mathcal{H}^{n-m}$ the book's normalised Hausdorff measure (Mathlib's Euclidean one), (i) in a stronger and in the literal form, (ii) as almost-everywhere measurability, and $K$ any Lipschitz constant in place of $\mathrm{Lip}\, f$. Anchor: "isodiametric inequality".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.LipschitzCoareaSlices`

**Lean:** `AnalysisBase.GeometricMeasure.ae_nullMeasurableSet_inter_preimage_singleton_of_lipschitz`, in `AnalysisBase.GeometricMeasure.LipschitzCoareaSlices`

```lean
AnalysisBase.GeometricMeasure.ae_nullMeasurableSet_inter_preimage_singleton_of_lipschitz {n m : ℕ}
  (hmn : m ≤ n) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : NNReal}
  (hf : LipschitzWith K f) {A : Set (EuclideanSpace ℝ (Fin n))}
  (hA : MeasureTheory.NullMeasurableSet A MeasureTheory.volume) :
  ∀ᵐ (y : EuclideanSpace ℝ (Fin m)),
    MeasureTheory.NullMeasurableSet (A ∩ f ⁻¹' {y})
      (MeasureTheory.Measure.euclideanHausdorffMeasure (n - m))
```

**Proof record:** [[Lipschitz-Coarea-Slices.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
