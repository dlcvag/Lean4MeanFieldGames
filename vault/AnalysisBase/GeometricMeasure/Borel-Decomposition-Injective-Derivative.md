---
type: "theorem"
title: "Borel decomposition of the set where the derivative of a Lipschitz map is injective"
summary: "For a Lipschitz map f from R^n to R^m with n at most m and t greater than 1, the set where Df exists with positive Jacobian is a disjoint countable union of Borel pieces on which f is injective, with t-bi-Lipschitz control after a symmetric linear change of variables and Jacobian within a factor t^n of the determinant of that map."
tags: ["analysis", "geometric-measure", "lipschitz", "area-formula", "jacobian"]
aliases: []
lean: ["AnalysisBase.GeometricMeasure.exists_borel_decomposition_injective_deriv"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.InjectiveDerivativeDecomposition"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $n \le m$ be natural numbers, let $f : \mathbb{R}^n \to \mathbb{R}^m$ be Lipschitz continuous (with some constant $K \ge 0$), and let $t > 1$ be a real number. For $x$ where $f$ is Fréchet differentiable write $Df(x)$ for the derivative and $Jf(x) := \mathrm{normDet}(Df(x))$, Mathlib's Jacobian of a linear map $L : \mathbb{R}^n \to \mathbb{R}^m$: if $L = O \circ S$ with $S$ symmetric and $O^*O = I$ then $\mathrm{normDet}(L) = |\det S|$, and $\mathrm{normDet}(L) = 0$ exactly when $L$ is not injective. Put
$$
B := \{x \in \mathbb{R}^n : f \text{ is differentiable at } x,\ Jf(x) > 0\}
$$
(so $B$ is the set of points where $Df(x)$ exists and is injective).

Then there are sets $E_k \subseteq \mathbb{R}^n$ and symmetric automorphisms $T_k : \mathbb{R}^n \to \mathbb{R}^n$ ($k = 0, 1, 2, \dots$; a symmetric automorphism is an invertible linear map $T$ with $\langle Tx, y\rangle = \langle x, Ty\rangle$) such that:

1. every $E_k$ is a Borel set, and the sets are pairwise disjoint;
2. $B = \bigcup_k E_k$ exactly;
3. $f$ is injective on each $E_k$;
4. for each $k$ the map $f \circ T_k^{-1}$ is $t$-Lipschitz on $T_k(E_k)$, and the map $T_k \circ (f|_{E_k})^{-1}$ is $t$-Lipschitz on $f(E_k)$; here $(f|_{E_k})^{-1} : f(E_k) \to E_k$ is the inverse of the bijection $f|_{E_k} : E_k \to f(E_k)$ (its values off the image play no role);
5. for each $k$ and every $x \in E_k$,
$$
t^{-n}\,|\det T_k| \;\le\; Jf(x) \;\le\; t^{n}\,|\det T_k| .
$$

Some pieces may be empty (the family is indexed by all of $\mathbb{N}$): if $B = \emptyset$ then every $E_k = \emptyset$, and $T_k$ is then arbitrary. For $n = 0$, $\mathbb{R}^0$ is a point, $Jf = 1$, and $B$ is that point. The Lipschitz constant $K$ does not enter the conclusion, only the continuity of $f$ and the differentiability at points of $B$ are used.

## Why it matters

This is the decomposition on which the area formula (Theorem 3.8) and, through [[Borel-Decomposition-Lipschitz-Self-Map]], the coarea formula for Lipschitz maps (Theorem 3.10) are proved: on each piece $f$ is a bi-Lipschitz perturbation of the linear map $T_k$ with distortion at most $t$, so measures of images are controlled by $|\det T_k|$.

## Proof idea

The route is the book's. Fix $\varepsilon > 0$ and constants $a, \beta$ with $t^{-1} + \varepsilon \le a < 1 < \beta \le t - \varepsilon$, a countable dense set $C \subseteq \mathbb{R}^n$ of centres, and a countable dense set $\mathcal{S}$ of the symmetric injective operators of $\mathbb{R}^n$ (a subset of a second countable space). For $c \in C$, $T \in \mathcal{S}$ and $i \ge 1$ let $E(c, T, i)$ be the set of $b \in B$ with $|b - c| < 1/i$ such that
$$
a|Tv| \le |Df(b)v| \le \beta\,|Tv| \ (\text{all } v), \qquad |f(y) - f(b) - Df(b)(y - b)| \le \varepsilon |T(y - b)| \ (|y - b| < 2/i),
$$
(the book's $a = t^{-1} + \varepsilon$ and $\beta = t - \varepsilon$). Steps:

- **Borel.** $B$ is Borel (Mathlib's `measurableSet_of_differentiableAt`, `measurable_fderiv`, and continuity of $\mathrm{normDet}$, restated from TauCeti). The first condition is a closed condition on $Df(b)$. The second need only be tested for $y$ in a countable dense set, by continuity of $f$ (the book says only "since $Df$ is Borel measurable").
- **Two-sided estimate.** For $b, y \in E(c,T,i)$ one has $|y - b| < 2/i$, and the triangle inequality gives $t^{-1}|T(y-b)| \le |f(y) - f(b)| \le t|T(y-b)|$. This gives injectivity on the piece and the two Lipschitz statements (the book's $(\star\star\star\star)$).
- **Jacobian bound.** For $b \in E(c,T,i)$, $a^n|\det T| \le Jf(b) \le \beta^n|\det T|$. This is where the Lean proof departs from the book. The book writes $Df(b) = O \circ S$, deduces $(S \circ T^{-1})(B(1)) \subseteq B(t - \varepsilon)$ and compares determinants. Here $M := Df(b) \circ T^{-1}$ satisfies $a|v| \le |Mv| \le \beta|v|$, and $\mathrm{normDet}(M)$ is compared with the Euclidean Hausdorff measure of $M(B(0,1))$: $\mu_{HE}^n(M(B)) = \mathrm{normDet}(M)\,\mathcal{L}^n(B)$ (Mathlib), while Lipschitz maps raise $\mu^n_{HE}$ by at most the $n$-th power of the constant (TauCeti, restated in `Interface/GeometricMeasure/LipschitzHausdorff`), and the same for the inverse on $M(B)$. Then $\mathrm{normDet}(Df(b)) = \mathrm{normDet}(M)\,|\det T|$. Both routes compare the same volumes; the polar decomposition is not needed at this step.
- **Cover.** For $b \in B$ write $Df(b) = O \circ S$ (the polar decomposition of the library, `exists_polar_decomposition_abs_det_sq_of_finrank_le`; see [[Jacobian-Adjoint-Injective-Case]] for $|\det S|^2 = \det(L^*L)$): $S$ is symmetric, $|Sv| = |Df(b)v|$, and $S$ is injective because $Df(b)$ is. Choose $T \in \mathcal{S}$ close to $S$ so that the two inequalities hold with slack, then $i$ and $c \in C$ from the differentiability of $f$ at $b$, using that $T$ is bounded below. Then $b \in E(c, T, i)$. The book takes $C$ dense in $B$; here $C$ is dense in $\mathbb{R}^n$, which does the same job since the sets are still countably many and lie in $B(c, 1/i)$.
- **Assembly.** The countable family of sets $E(c,T,i)$ is padded with an empty set (so that the index set is non-empty), relabelled by $\mathbb{N}$, and then replaced by $E_k \setminus \bigcup_{j<k} E_j$ (`disjointed`). All of 3, 4 and 5 pass to subsets with the same $T_k$ (for 4, $(f|_{E})^{-1}$ and $(f|_{E'})^{-1}$ agree on $f(E')$ because $f$ is injective on $E$). Mathlib's partition theorem for approximately linear maps was not used, since it gives neither the pointwise Jacobian bounds nor symmetric matrices.

## Fidelity

This is Evans and Gariepy (2015), Lemma 3.3, printed p. 117, with its proof on pp. 117 to 119, checked against the PDF.

- **Hypotheses.** The lemma itself says "Let $t > 1$ and $B := \{x \mid Df(x) \text{ exists}, Jf(x) > 0\}$". The map comes from the standing assumptions: Section 3.3 assumes $n \le m$ (printed p. 114), and "henceforth we assume $f : \mathbb{R}^n \to \mathbb{R}^m$ is Lipschitz continuous" (p. 115). The formal statement has exactly these: `n ≤ m`, `LipschitzWith K f`, `1 < t`.
- **Jacobian.** The book defines $[[L]] = |\det S|$ for $L = O \circ S$ (Definition 3.4, p. 111) and $Jf(x) = [[Df(x)]]$ where $Df(x)$ exists (Definition 3.6, p. 114). The formal $Jf$ is Mathlib's $\mathrm{normDet}$ of `fderiv`, equal to $[[Df(x)]]$ (it is $|\det S|$ for any such factorisation, and $0$ when $Df(x)$ is not injective). Because `fderiv` is $0$ where $f$ is not differentiable, $B$ states `DifferentiableAt` explicitly. This is not needed to exclude those points (at such a point $\mathrm{normDet}(0) = 0^n$, which is $0$ for $n \ge 1$ but $1$ for $n = 0$, where every map is differentiable anyway), but it keeps the set as the book's.
- **Disjointness is added.** The printed lemma does not say the $E_k$ are pairwise disjoint. The book says "we may assume the sets $\{E_k\}$ are disjoint" at its first use (Theorem 3.8, p. 120) and again later. The formal statement includes disjointness, which is a strengthening: replacing $E_k$ by $E_k \setminus \bigcup_{j<k}E_j$ keeps every other property.
- **Equality for the cover.** (i) is $B = \bigcup E_k$, as printed; the sets are subsets of $B$ by construction.
- **Lipschitz statements.** "Lip$((f|_{E_k}) \circ T_k^{-1}) \le t$" is read on its natural domain $T_k(E_k)$, and "Lip$(T_k \circ (f|_{E_k})^{-1}) \le t$" on $f(E_k)$. Both are `LipschitzOnWith t`. The book's $\mathrm{Lip}$ of a map on a set is the least constant, so "$\le t$" is `LipschitzOnWith t`.
- **Constants.** The book's proof obtains $(t^{-1} + \varepsilon)^n|\det T| \le Jf \le (t - \varepsilon)^n|\det T|$ and states the weaker $t^{-n}$ and $t^n$ bounds; the formal statement is the stated one.
- **Borel sets.** `MeasurableSet` for the Borel $\sigma$-algebra of `EuclideanSpace`.

No misprint was found in this lemma or its proof. The statement is not vacuous: for $f = \mathrm{id}$ ($n = m$) one has $B = \mathbb{R}^n$, $Jf = 1$, and the pieces cover all of $\mathbb{R}^n$ with $T_k$ near the identity; the conclusion has no integral and no division by zero in a role that could trivialise it.

## References

- [@evansgariepy2015, Lemma 3.3, p. 117] generalized: the same statement with one addition, the disjointness of the sets, which the printed lemma does not assert and the formal statement does. Anchor: "Area formula, preliminaries".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.InjectiveDerivativeDecomposition`

**Lean:** `AnalysisBase.GeometricMeasure.exists_borel_decomposition_injective_deriv`, in `AnalysisBase.GeometricMeasure.InjectiveDerivativeDecomposition`

```lean
AnalysisBase.GeometricMeasure.exists_borel_decomposition_injective_deriv {n m : ℕ} (hnm : n ≤ m)
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : NNReal} (hf : LipschitzWith K f)
  {t : NNReal} (ht : 1 < t) :
  ∃ E T,
    (∀ (k : ℕ), MeasurableSet (E k)) ∧
      (Pairwise fun i j => Disjoint (E i) (E j)) ∧
        {x | DifferentiableAt ℝ f x ∧ 0 < (↑(fderiv ℝ f x)).normDet} = ⋃ k, E k ∧
          (∀ (k : ℕ), Set.InjOn f (E k)) ∧
            (∀ (k : ℕ), (↑↑(T k)).IsSymmetric) ∧
              (∀ (k : ℕ), LipschitzOnWith t (f ∘ ⇑(T k).symm) (⇑(T k) '' E k)) ∧
                (∀ (k : ℕ), LipschitzOnWith t (⇑(T k) ∘ Function.invFunOn f (E k)) (f '' E k)) ∧
                  ∀ (k : ℕ),
                    ∀ x ∈ E k,
                      (↑t ^ n)⁻¹ * |LinearMap.det ↑↑(T k)| ≤ (↑(fderiv ℝ f x)).normDet ∧
                        (↑(fderiv ℝ f x)).normDet ≤ ↑t ^ n * |LinearMap.det ↑↑(T k)|
```

**Proof record:** [[Borel-Decomposition-Injective-Derivative.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
