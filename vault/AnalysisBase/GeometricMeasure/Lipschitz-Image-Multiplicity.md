---
type: "theorem"
title: "The image and the multiplicity function of a Lipschitz map"
summary: "For a Lipschitz map f from R^n to R^m and a Lebesgue measurable set A, the image f(A) is H^n-measurable, the multiplicity function y -> H^0(A meet f^{-1}{y}) is H^n-measurable, and its integral is at most Lip(f)^n times the volume of A."
tags: ["analysis", "geometric-measure", "measure-theory", "area-formula", "lipschitz", "multiplicity"]
aliases: ["Multiplicity function"]
lean: ["AnalysisBase.GeometricMeasure.nullMeasurableSet_image_of_lipschitz", "AnalysisBase.GeometricMeasure.isCaratheodory_image_of_lipschitz", "AnalysisBase.GeometricMeasure.aemeasurable_euclideanHausdorffMeasure_zero_inter_preimage_singleton_of_lipschitz", "AnalysisBase.GeometricMeasure.lintegral_euclideanHausdorffMeasure_zero_inter_preimage_singleton_le"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.LipschitzMultiplicity"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $n \le m$ be natural numbers, let $f : \mathbb{R}^n \to \mathbb{R}^m$ be Lipschitz continuous with a Lipschitz constant $K \ge 0$, and let $A \subseteq \mathbb{R}^n$ be $\mathcal{L}^n$-measurable (Lebesgue measurable, of finite or infinite measure). Let $\mathcal{H}^d$ be the $d$-dimensional Hausdorff measure normalised so that $\mathcal{H}^d = \mathcal{L}^d$ on $\mathbb{R}^d$ (Mathlib's Euclidean Hausdorff measure of dimension $d$); $\mathcal{H}^0$ is counting measure. The **multiplicity function** of $f$ on $A$ is
$$
N_A(y) := \mathcal{H}^0\big(A \cap f^{-1}\{y\}\big) \in \{0, 1, 2, \dots\} \cup \{\infty\}, \qquad y \in \mathbb{R}^m ,
$$
the number of points of $A$ that $f$ sends to $y$. Then:

1. **(i)** the image $f(A)$ is $\mathcal{H}^n$-measurable in $\mathbb{R}^m$. Two forms are proved: $f(A)$ is *null measurable* for the measure $\mathcal{H}^n$ on $\mathbb{R}^m$ (it differs from a Borel set by a subset of an $\mathcal{H}^n$-null set), and $f(A)$ is measurable in the sense of Carathéodory for the outer measure $\mathcal{H}^n$ on $\mathbb{R}^m$ (the book's sense);
2. **(ii)** the multiplicity function $y \mapsto N_A(y)$ is $\mathcal{H}^n$-measurable on $\mathbb{R}^m$, in the form that it agrees $\mathcal{H}^n$-almost everywhere with a Borel function;
3. **(iii)** $\displaystyle \int_{\mathbb{R}^m} N_A(y)\, d\mathcal{H}^n(y) \le K^n\, \mathcal{L}^n(A)$, both sides in $[0, \infty]$.

There is no dimensional constant in (iii): $\mathcal{H}^n$ is $\mathcal{L}^n$ on $\mathbb{R}^n$. The measure $\mathcal{H}^n$ on $\mathbb{R}^m$ is not $\sigma$-finite when $n < m$ (every ball has infinite $\mathcal{H}^n$-measure), so the usual Fubini and Tonelli theorems are not available for it.

## Why it matters

These are the three facts that make the integral on the right of the area formula meaningful and bounded: (ii) says that $\int N_A\, d\mathcal{H}^n$ is an integral of a measurable function, and (iii) bounds it, which is used to discard $\mathcal{L}^n$-null sets (a null set has multiplicity function $0$ for $\mathcal{H}^n$-almost every $y$). They are used in [[Area-Formula-Multiplicity]] (Theorem 3.8) and [[Change-Of-Variables-Multiplicity]] (Theorem 3.9). The case of the coarea analogue is [[Lipschitz-Coarea-Slices]].

## Proof idea

The Lean proof follows the book (printed pp. 115 to 117) with one change of cubes.

**(i)** By inner regularity of Lebesgue measure there are countably many compact sets $C_p \subseteq A$ with $\mathcal{L}^n(A \setminus \bigcup_p C_p) = 0$ (the book's Theorem 1.8; the Lean proof does this for the whole of $A$, through a Borel subset of $A$ of full measure, intersected with balls, and so needs no reduction to bounded $A$). Then $f(A) = \bigcup_p f(C_p) \cup f(A \setminus \bigcup_p C_p)$. Each $f(C_p)$ is compact, hence closed and Borel. The last set has $\mathcal{H}^n$-measure at most $K^n \mathcal{L}^n(A \setminus \bigcup_p C_p) = 0$, since a $K$-Lipschitz map multiplies $\mathcal{H}^n$ of any set by at most $K^n$. So $f(A)$ is a Borel set plus an $\mathcal{H}^n$-null set, which is null measurable. A null measurable set is Carathéodory measurable for the outer measure, which gives the second form.

**(ii) and (iii).** For $j \in \mathbb{N}$ let $\mathcal{Q}_j$ be the half-open dyadic cubes of side $2^{-j}$, $\prod_i [c_i 2^{-j}, (c_i + 1) 2^{-j})$ with $c \in \mathbb{Z}^n$ (Lean: the index $c(x) = (\lfloor 2^j x_i \rfloor)_i$). They are Borel, countably many, pairwise disjoint and cover $\mathbb{R}^n$. Put
$$
g_j := \sum_{Q \in \mathcal{Q}_j} \chi_{f(A \cap Q)} .
$$
Each $f(A \cap Q)$ is null measurable by (i), so $g_j$ is $\mathcal{H}^n$-measurable, and $g_j(y)$ is the number of cubes of $\mathcal{Q}_j$ that meet the fibre $A \cap f^{-1}\{y\}$. Because a cube of level $j$ is determined by the cube of level $j+1$ that sits in it (the index at level $j$ is the index at level $j + 1$ with each entry halved, rounding down), $g_j \le g_{j+1}$. Two distinct points of $\mathbb{R}^n$ lie in different cubes of $\mathcal{Q}_j$ once $2^{-j}$ is smaller than the difference of one of their coordinates, so $\sup_j g_j(y) = N_A(y)$: any finite subset of the fibre is separated at some level. This gives (ii), as a supremum of measurable functions. For (iii), the monotone convergence theorem and countable additivity give
$$
\int N_A\, d\mathcal{H}^n = \sup_j \sum_{Q \in \mathcal{Q}_j} \mathcal{H}^n\big(f(A \cap Q)\big) \le \sup_j \sum_{Q} K^n \mathcal{L}^n(A \cap Q) = K^n \mathcal{L}^n(A),
$$
the sets $A \cap Q$ being null measurable and disjoint, with union $A$. Only the monotone convergence theorem and countable sums of integrals are used, never Tonelli.

**Departures from the book.**
- *Cubes.* The book uses the half-open cubes $B_k$ of side $1/k$, $k = 1, 2, \dots$, and applies the monotone convergence theorem to $g_k$ (printed p. 116, step 3). The families $B_k$ are not nested as $k$ runs over the integers, and $g_k$ need not be nondecreasing: for $n = 1$ and a fibre $\{0.3, 0.34\}$, the points are in different cubes of $B_3$ (namely $(0, 1/3]$ and $(1/3, 2/3]$) and in the same cube $(1/4, 1/2]$ of $B_4$, so $g_3 = 2$ and $g_4 = 1$. So the monotone convergence theorem does not apply to that sequence as printed. What is true of the printed sequence, and enough for (ii) and (iii), is $g_k \le N_A$ and $g_k(y) \to N_A(y)$ (step 2), so that Fatou's lemma gives $\int N_A \le \liminf_k \int g_k \le K^n \mathcal{L}^n(A)$. The Lean proof takes the dyadic cubes of side $2^{-j}$, which are nested, so that the monotone convergence theorem applies as the book says; Fatou would also do.
- *Unbounded sets.* The book assumes $A$ bounded in step 1, with no loss of generality; the Lean proof has no such reduction (see (i) and (iii) above).
- The hypothesis $n \le m$ is not used (see Fidelity).

## Fidelity

This is Evans and Gariepy (2015), Lemma 3.2, printed p. 115, with the proof on pp. 115 to 117, and Definition 3.7 (the multiplicity function, p. 115), checked against the PDF. The standing assumption is $n \le m$ (Section 3.3, p. 114), and "Henceforth we assume $f : \mathbb{R}^n \to \mathbb{R}^m$ is Lipschitz continuous" (p. 115). The lemma reads: "Let $A \subseteq \mathbb{R}^n$ be $\mathcal{L}^n$-measurable. Then (i) $f(A)$ is $\mathcal{H}^n$-measurable, (ii) the mapping $y \mapsto \mathcal{H}^0(A \cap f^{-1}\{y\})$ is $\mathcal{H}^n$-measurable on $\mathbb{R}^m$, and (iii) $\int_{\mathbb{R}^m} \mathcal{H}^0(A \cap f^{-1}\{y\})\, d\mathcal{H}^n \le (\mathrm{Lip}(f))^n \mathcal{L}^n(A)$." The differences:

- **Two notions of measurable for $\mathcal{H}^n$.** The book's "$\mathcal{H}^n$-measurable" means measurable in the sense of Carathéodory for the outer measure $\mathcal{H}^n$ (Definition 1.3). The formal statements prove both that and the stronger null measurability (for the measure $\mathcal{H}^n$: equal to a Borel set up to a null set). Null measurable implies Carathéodory measurable (the proof is in `measurableSet_caratheodory_of_nullMeasurableSet`, in [[Lipschitz-Coarea-Slices]]); the converse is not claimed here. For a $\sigma$-finite measure the two notions agree (standard, not proved in Lean), and $\mathcal{H}^n$ on $\mathbb{R}^m$ is not $\sigma$-finite for $n < m$, so the formal statement is the stronger one on the non-$\sigma$-finite side. Part (i) has two theorems for that reason, and the book's proof (a Borel set plus a null set) gives both.
- **(ii) as almost-everywhere measurability.** The book's "$\mathcal{H}^n$-measurable function" means that the sets $\{N_A > a\}$ are Carathéodory measurable. The formal statement is `AEMeasurable` for the measure $\mathcal{H}^n$ (equal almost everywhere to a Borel function), which implies it, since the set where the two functions differ is null and a null set is Carathéodory measurable. The book's literal form (Carathéodory measurability of each superlevel set) is therefore a consequence and is not stated as a separate target. The convention is that of [[Lipschitz-Coarea-Slices]] (ii).
- **$\mathcal{H}^0$ is counting measure.** Mathlib proves $\mathcal{H}^0_{\text{Eucl}} = \mathcal{H}^0$, and the library proves that this is counting measure on every metric space (`hausdorffMeasure_zero_eq_count`). The Lean statement writes $N_A(y)$ as the Euclidean Hausdorff measure of dimension $0$ of $A \cap f^{-1}\{y\}$, with the type ascribed. In the proof it is the number of points (`Set.encard`), in $[0, \infty]$, with no junk value.
- **The constant.** The book has $(\mathrm{Lip}(f))^n$, the least Lipschitz constant. The formal statement has any $K$ with $|f(x) - f(x')| \le K |x - x'|$; taking $K = \mathrm{Lip}(f)$ gives the printed form, and a larger $K$ gives a weaker bound that is also true. Both sides are in $[0, \infty]$: the book does not say so, and $\mathcal{L}^n(A)$ may be infinite.
- **$\mathcal{H}^n$ is the book's.** The book's $\mathcal{H}^d$ (Definition 2.1, p. 81) is normalised so that $\mathcal{H}^d = \mathcal{L}^d$ on $\mathbb{R}^d$; the formal $\mu\mathrm{HE}[d]$ is the multiple of Mathlib's $\mu\mathrm{H}[d]$ with this property, which is the book's on every subset (see [[Lipschitz-Coarea-Slices]]). That is why there is no dimensional constant in (iii), and the proof uses $\mathcal{H}^n = \mathcal{L}^n$ on $\mathbb{R}^n$ (Mathlib's `EuclideanSpace.euclideanHausdorffMeasure_eq_volume`).
- **$n \le m$ is kept but not used.** The proof never uses $n \le m$ (for $n > m$ the measure $\mathcal{H}^n$ on $\mathbb{R}^m$ is $0$ and all three statements are trivial or immediate). It is the book's standing assumption, kept as in the challenges for Lemma 3.3 and Lemma 3.5; in Lean the proof of (i) mentions the hypothesis in one line so that the library's unused-variable check passes, and the signature is unchanged.
- **The proof.** Steps 1 to 3 as above; the departures are the dyadic cubes and the removal of the boundedness assumption. The printed (i) says "$\mathcal{L}^n(K_i) \ge \mathcal{L}^n(A) - 1/i$" and then "$\mathcal{L}^n(A - K_i) < 1/i$", which uses $\mathcal{L}^n(A) < \infty$, and is why the book reduces to bounded $A$; in Lean the compact sets are taken inside balls.
- **Edge cases and non-vacuity.** For $A = \emptyset$ all sides are $0$. For $n = 0$, $\mathbb{R}^0$ is a point, $f$ is constant, $A$ is empty or the point, and (iii) reads $1 \le 1$ for $A$ the point. For $f(x) = |x|$ on $\mathbb{R}$ ($n = m = 1$, $K = 1$) and $A = [-1, 1]$, the multiplicity is $2$ at every $y \in (0, 1]$ and $1$ at $y = 0$, so $\int N_A = 2 = K^1 \mathcal{L}^1(A)$ and (iii) is an equality: this is an example with multiplicity larger than $1$. For $f(t) = (\cos t, \sin t)$ on $\mathbb{R}$ into $\mathbb{R}^2$ ($n = 1 < m = 2$, $K = 1$) and $A = [0, 4\pi]$, the multiplicity is $2$ at every point of the unit circle and $0$ elsewhere, $\mathcal{H}^1$ of the circle is $2\pi$, and $\int N_A = 4\pi = K \mathcal{L}^1(A)$; here $\mathcal{H}^1$ on $\mathbb{R}^2$ is not $\sigma$-finite.

## References

- [@evansgariepy2015, Lemma 3.2, p. 115] variant: stated there as here for $f$ Lipschitz and $A$ $\mathcal{L}^n$-measurable, with $\mathcal{H}^n$ the book's normalised Hausdorff measure and $\mathcal{H}^0$ counting measure, (i) in a stronger and in the literal form, (ii) as almost-everywhere measurability, and $K$ any Lipschitz constant in place of $\mathrm{Lip}\, f$. Anchor: "multiplicity function".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.LipschitzMultiplicity`

**Lean:** `AnalysisBase.GeometricMeasure.nullMeasurableSet_image_of_lipschitz`, in `AnalysisBase.GeometricMeasure.LipschitzMultiplicity`

```lean
AnalysisBase.GeometricMeasure.nullMeasurableSet_image_of_lipschitz {n m : ℕ} (hnm : n ≤ m)
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : NNReal} (hf : LipschitzWith K f)
  {A : Set (EuclideanSpace ℝ (Fin n))}
  (hA : MeasureTheory.NullMeasurableSet A MeasureTheory.volume) :
  MeasureTheory.NullMeasurableSet (f '' A) (MeasureTheory.Measure.euclideanHausdorffMeasure n)
```

**Proof record:** [[Lipschitz-Image-Multiplicity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
