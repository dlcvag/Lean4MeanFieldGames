---
type: "theorem"
title: "Borel decomposition for a Lipschitz self-map of Euclidean space"
summary: "For a Lipschitz map h from R^n to R^n and t greater than 1, the set where Dh exists with positive Jacobian is, up to a null set, a disjoint countable union of Borel pieces on which h is injective and the symmetric linear change of variables controls both h and its inverse and the Jacobian at every point."
tags: ["analysis", "geometric-measure", "lipschitz", "coarea-formula", "jacobian"]
aliases: []
lean: ["AnalysisBase.GeometricMeasure.exists_borel_decomposition_lipschitz_self"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.SelfMapDecomposition"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$, let $h : \mathbb{R}^n \to \mathbb{R}^n$ be Lipschitz continuous, let $t > 1$, and put $Jh(x) := \mathrm{normDet}(Dh(x))$ where $Dh(x)$ is the Fréchet derivative; for an endomorphism of $\mathbb{R}^n$ this is $|\det Dh(x)|$. Let
$$
B := \{x : h \text{ is differentiable at } x,\ Jh(x) > 0\}.
$$
Then there are sets $D_k \subseteq \mathbb{R}^n$ and symmetric automorphisms $S_k$ of $\mathbb{R}^n$ ($k = 0, 1, \dots$) such that:

1. every $D_k$ is Borel and the sets are pairwise disjoint;
2. $\mathcal{L}^n\big(B \setminus \bigcup_k D_k\big) = 0$ (each $D_k$ lies in $B$, by 6 and $|\det S_k| > 0$);
3. $h$ is injective on each $D_k$;
4. $S_k^{-1} \circ h$ is $t$-Lipschitz on $D_k$, and $(h|_{D_k})^{-1} \circ S_k$ is $t$-Lipschitz on $S_k^{-1}(h(D_k))$, where $(h|_{D_k})^{-1}$ is the inverse of the bijection $D_k \to h(D_k)$ (its values off the image play no role);
5. $S_k$ is symmetric;
6. for every $x \in D_k$, $h$ is differentiable at $x$ and
$$
t^{-n}|\det S_k| \le Jh(x) \le t^n|\det S_k| .
$$

Pieces may be empty. For $n = 0$ the space is a point, $Jh = 1$, and one piece equal to that point works.

## Why it matters

It is the decomposition for the map $h_\lambda = (f, P_\lambda)$ in the proof of the coarea formula for Lipschitz maps (Theorem 3.10, Case 1), where the distortion $S_k$ of each piece is combined with the projection $q$ and the linear coarea formula.

## Proof idea

The route is the book's, with one extra step. By [[Borel-Decomposition-Injective-Derivative]] applied to $h$ there are Borel sets $E_k$ covering $B$ and symmetric automorphisms $T_k$. On $h(E_k)$ the inverse $(h|_{E_k})^{-1}$ is Lipschitz (constant $t\|T_k^{-1}\|$), so by Theorem 3.1 ([[Lipschitz-Extension-Into-Euclidean-Space]], in the form `exists_lipschitzWith_extension_euclideanSpace`) it extends to a Lipschitz $h_k : \mathbb{R}^n \to \mathbb{R}^n$, with $h_k \circ h = \mathrm{id}$ on $E_k$. By [[Lipschitz-Left-Inverse-Derivative]] (Theorem 3.3(ii)) with $f = h$, $g = h_k$, for a.e. $x \in E_k$ both maps are differentiable (at $x$ and $h(x)$) and $Dh_k(h(x))\,Dh(x) = I$, so $|\det Dh_k(h(x))|\,|\det Dh(x)| = 1$ (Claim #1). A locally Lipschitz self-map sends null sets to null sets (the lemma `volume_image_eq_zero_of_locallyLipschitz` proved with that theorem), hence $Jh_k > 0$ at a.e. point of $h(E_k)$. Apply Lemma 3.3 to $h_k$ to get Borel $F^k_j$ and automorphisms $R^k_j$ covering $\{Jh_k > 0\}$, thus covering $h(E_k)$ up to a null set. Put $S^k_j := (R^k_j)^{-1}$.

Departure from the book: the book sets $D^k_j := E_k \cap h^{-1}(F^k_j)$ and obtains the Jacobian bound (Claim #3) only where $Jh_k(h(x))Jh(x) = 1$ holds, that is almost everywhere on $D^k_j$, although the lemma states the bound on $D_k$. To state it at every point, together with differentiability, the Lean proof removes from $E_k$ a Borel null set $Z_k$ containing the exceptional set of Theorem 3.3(ii): $D^k_j := (E_k \cap h^{-1}(F^k_j)) \setminus Z_k$, the same $Z_k$ for every $j$. Claim #2 then reads: $E_k \setminus \bigcup_j D^k_j \subseteq h_k\big(h(E_k) \setminus \bigcup_j F^k_j\big) \cup Z_k$, which is null because $h_k$ is Lipschitz and so maps the null set $h(E_k) \setminus \bigcup_j F^k_j$ to a null set. Claim #3 is as in the book: $R^k_j \circ h$ on $D^k_j$ is $R^k_j \circ (h_k|_{F^k_j})^{-1}$, which is $t$-Lipschitz; $(h|_{D^k_j})^{-1}\circ S^k_j$ agrees with $h_k \circ (R^k_j)^{-1}$ on its domain, $t$-Lipschitz; and $Jh(x) = 1/Jh_k(h(x))$ lies between $t^{-n}|\det R^k_j|^{-1}$ and $t^{n}|\det R^k_j|^{-1}$, with $|\det S^k_j| = |\det R^k_j|^{-1}$. Finally the family $(k, j)$ is indexed by $\mathbb{N}$ (`Nat.unpair`) and made disjoint with `disjointed`; the properties pass to subsets (Lipschitz bounds because $h$ is injective on the larger set, so the inverses agree on the image of the smaller one).

## Fidelity

This is Evans and Gariepy (2015), Lemma 3.6, printed p. 132, with its proof on pp. 132 to 134, checked against the PDF.

- **Hypotheses.** "Let $t > 1$, assume $h : \mathbb{R}^n \to \mathbb{R}^n$ is Lipschitz continuous, and set $B = \{x \mid Dh(x) \text{ exists}, Jh(x) > 0\}$." This is the formal hypothesis. Section 3.4 assumes $n \ge m$ (printed p. 126), which for a self-map is satisfied with $m = n$. $Jh = [[Dh]]$ (Definition 3.6, p. 114); for $m = n$ Mathlib's $\mathrm{normDet}$ is $|\det|$ (`normDet_eq_abs_det`).
- **Disjointness is added.** The printed lemma asserts only the countable family of Borel sets. The book obtains "disjoint Borel sets" from this lemma when it applies it in the proof of Theorem 3.10 (Case 1, step 3, p. 135). The formal statement includes disjointness, a strengthening, since $D_k \setminus \bigcup_{j<k} D_j$ keeps every other property.
- **Pointwise Jacobian bound.** The printed (iii) states $t^{-n}|\det S_k| \le Jh|_{D_k} \le t^n|\det S_k|$, which is read as a pointwise statement on $D_k$, as the formal statement does. The book's proof of it (Claim #3) uses $Jh_k(h(x))Jh(x) = 1$, which Step 2 gives only $\mathcal{L}^n$-almost everywhere on $E_k$. The formal statement requires the bound, and the differentiability of $h$ so that $Jh$ is defined, at every point of $D_k$, and the proof gets it by removing the Borel null set $Z_k$ described above. This does not affect (i) and passes to every other property (misprint-list row 4 on this branch: the proof is imprecise, the statement is true).
- **Conclusion (i).** "$\mathcal{L}^n(B - \bigcup_k D_k) = 0$" is `volume (B \ ⋃ k, D k) = 0`; each $D_k \subseteq B$ because the pointwise lower bound with $|\det S_k| > 0$ gives $Jh > 0$ and differentiability is asserted, though the printed lemma does not say $D_k \subseteq B$.
- **Lipschitz statements.** "$\mathrm{Lip}(S_k^{-1} \circ (h|_{D_k})) \le t$" is `LipschitzOnWith t` of $S_k^{-1} \circ h$ on $D_k$, and "$\mathrm{Lip}((h|_{D_k})^{-1} \circ S_k) \le t$" on the set $S_k^{-1}(h(D_k))$, the set of points where the composition is defined.

Differentiability of $h$ at points of $D_k$ is asserted rather than assumed, so the Jacobian bound cannot hold with a junk derivative: for $n \ge 1$, `fderiv` $= 0$ would make $\mathrm{normDet} = 0$ and contradict $t^{-n}|\det S_k| > 0$, and for $n = 0$ every map is differentiable. No new misprint was found in this lemma beyond the imprecision of the proof recorded above. The statement is not vacuous: for $h = \mathrm{id}$, $B = \mathbb{R}^n$ and the pieces cover it.

## References

- [@evansgariepy2015, Lemma 3.6, p. 132] generalized: the same statement with two additions, the disjointness of the pieces, which the printed lemma does not assert and the formal statement does, and the Jacobian bound read at every point of $D_k$, with differentiability, which the printed proof gives only almost everywhere. Anchor: "Coarea formula, preliminaries".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.SelfMapDecomposition`

**Lean:** `AnalysisBase.GeometricMeasure.exists_borel_decomposition_lipschitz_self`, in `AnalysisBase.GeometricMeasure.SelfMapDecomposition`

```lean
AnalysisBase.GeometricMeasure.exists_borel_decomposition_lipschitz_self {n : ℕ}
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : NNReal} (hh : LipschitzWith K h)
  {t : NNReal} (ht : 1 < t) :
  ∃ D S,
    (∀ (k : ℕ), MeasurableSet (D k)) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧
        MeasureTheory.volume
              ({x | DifferentiableAt ℝ h x ∧ 0 < (↑(fderiv ℝ h x)).normDet} \ ⋃ k, D k) =
            0 ∧
          (∀ (k : ℕ), Set.InjOn h (D k)) ∧
            (∀ (k : ℕ), (↑↑(S k)).IsSymmetric) ∧
              (∀ (k : ℕ), LipschitzOnWith t (⇑(S k).symm ∘ h) (D k)) ∧
                (∀ (k : ℕ),
                    LipschitzOnWith t (Function.invFunOn h (D k) ∘ ⇑(S k)) (⇑(S k) ⁻¹' h '' D k)) ∧
                  ∀ (k : ℕ),
                    ∀ x ∈ D k,
                      DifferentiableAt ℝ h x ∧
                        (↑t ^ n)⁻¹ * |LinearMap.det ↑↑(S k)| ≤ (↑(fderiv ℝ h x)).normDet ∧
                          (↑(fderiv ℝ h x)).normDet ≤ ↑t ^ n * |LinearMap.det ↑↑(S k)|
```

**Proof record:** [[Borel-Decomposition-Lipschitz-Self-Map.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
