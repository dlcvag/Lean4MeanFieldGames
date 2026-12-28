Verdict: PASS

## Source premises and quantifiers

Source: L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), `literature/books/foundations/EvansGariepy2015.pdf`, Section 3.4.1, Lemma 3.6 (printed pp. 132–134), under the standing setting of Section 3.4 ($n \ge m$, here $m = n$):
- **Map and threshold:** Let $t > 1$, assume $h : \mathbb{R}^n \to \mathbb{R}^n$ is Lipschitz continuous, and set $B := \{x \mid Dh(x) \text{ exists},\ Jh(x) > 0\}$.
- **Conclusion:** There exists a countable collection $\{D_k\}_{k=1}^\infty$ of Borel subsets of $\mathbb{R}^n$ and symmetric automorphisms $S_k : \mathbb{R}^n \to \mathbb{R}^n$ such that:
  1. $\mathcal{L}^n(B - \bigcup_{k=1}^\infty D_k) = 0$;
  2. $h|_{D_k}$ is one-to-one for each $k$;
  3. $\mathrm{Lip}(S_k^{-1} \circ (h|_{D_k})) \le t$, $\mathrm{Lip}((h|_{D_k})^{-1} \circ S_k) \le t$, and $t^{-n}\lvert\det S_k\rvert \le Jh|_{D_k} \le t^n\lvert\det S_k\rvert$.

## Statement and note comparison

Checked against `vault/AnalysisBase/GeometricMeasure/Borel-Decomposition-Lipschitz-Self-Map.md` and `Challenges/AnalysisBase/GeometricMeasure/SelfMapDecomposition.lean:26-51`:

- **Disjointness strengthening:** Adds `Pairwise (fun i j => Disjoint (D i) (D j))` (used immediately in Theorem 3.10 Step 3, p. 135: "disjoint Borel sets $\{D_k\}$").
- **Pointwise Jacobian bound and differentiability on `D k`:** The book's printed Claim #3 in the proof (pp. 133–134) derives the bound from $Jh_k(h(x))Jh(x) = 1$, which holds $\mathcal{L}^n$-a.e. on $E_k$, while the lemma states $t^{-n}\lvert\det S_k\rvert \le Jh|_{D_k} \le t^n\lvert\det S_k\rvert$ on $D_k$. The Lean statement requires `DifferentiableAt ℝ h x` and both Jacobian inequalities at every `x ∈ D k` (achieved by removing a Borel null set $Z_k$, keeping $\mathcal{L}^n(B \setminus \bigcup_k D_k) = 0$ and avoiding `fderiv = 0` junk at nondifferentiability points; see `paper_registry/misprints/EvansGariepy2015.md` row 4).
- **Natural domains and Jacobian convention:** `LipschitzOnWith t ((S k).symm ∘ h) (D k)` and `LipschitzOnWith t (Function.invFunOn h (D k) ∘ S k) (S k ⁻¹' (h '' D k))` restrict to the exact domains where each map is defined; `normDet` equals $\lvert\det\rvert$ for self-maps of $\mathbb{R}^n$.
- **Constants and witnesses:** `(D, S)` depend only on `(n, h, t)`, matching the source; `K` only witnesses Lipschitz continuity.
- **Non-vacuity and coherence:** Verified with $h = \mathrm{id}$ ($B = \mathbb{R}^n$). No mechanical coherence warnings.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | standing | Ambient Euclidean dimension $n$ (`EvansGariepy2015`, Section 3.4, p. 126). |
| `{h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}` | source | Self-map $h : \mathbb{R}^n \to \mathbb{R}^n$ in Lemma 3.6 (printed p. 132). |
| `{K : ℝ≥0}` | source | Lipschitz constant witnessing that $h$ is Lipschitz continuous (`K` absent from conclusion). |
| `(hh : LipschitzWith K h)` | source | Explicit hypothesis "$h : \mathbb{R}^n \to \mathbb{R}^n$ is Lipschitz continuous" (Lemma 3.6, p. 132). |
| `{t : ℝ≥0}` | source | Distortion threshold $t$ in Lemma 3.6 (printed p. 132). |
| `(ht : 1 < t)` | source | Explicit hypothesis $t > 1$ in Lemma 3.6 (printed p. 132). |
