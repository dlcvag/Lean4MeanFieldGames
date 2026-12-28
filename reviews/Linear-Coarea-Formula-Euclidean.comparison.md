# Audit comparison: `Linear-Coarea-Formula-Euclidean`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §3.4.2, Lemma 3.4(ii) (printed p. 126).
- **Premises in source:**
  - Dimensions $n, m \in \mathbb{N}$ with $m \le n$.
  - A linear map $L : \mathbb{R}^n \to \mathbb{R}^m$.
  - A Lebesgue-measurable set $A \subseteq \mathbb{R}^n$.
- **Conclusion in source:**
  $$\int_{\mathbb{R}^m} \mathcal{H}^{n-m}(A \cap L^{-1}\{y\})\,d\mathcal{L}^m(y) = [[L]]\,\mathcal{L}^n(A),$$
  where $[[L]] = \sqrt{\det(L \circ L^*)}$ and $\mathcal{H}^{n-m}$ is $(n-m)$-dimensional Euclidean Hausdorff measure.

## Binder table

Target declaration: `AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace` in `Challenges.AnalysisBase.Lp.LinearCoarea`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n m : ℕ}` | source | Dimensions $n$ and $m$ of $\mathbb{R}^n$ and $\mathbb{R}^m$ in Evans–Gariepy Lemma 3.4(ii) (includes $m = 0$ and $m = n$). |
| `(hmn : m ≤ n)` | source | Dimension ordering $m \le n$ in Lemma 3.4(ii) (ensures `n - m` is exact natural subtraction). |
| `(L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))` | source | Linear map $L : \mathbb{R}^n \to \mathbb{R}^m$. |
| `{A : Set (EuclideanSpace ℝ (Fin n))}` | source | Subset $A \subseteq \mathbb{R}^n$. |
| `(hA : NullMeasurableSet A volume)` | source | Lebesgue measurability of $A$ (`NullMeasurableSet` for `volume` is precisely membership in the Lebesgue completion of the Borel $\sigma$-algebra). |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:**
  - `∫⁻` is the `ℝ≥0∞`-valued Lebesgue integral (no junk default `0` for non-integrable functions).
  - `L ∘ₗ LinearMap.adjoint L` is positive semidefinite, so `LinearMap.det (L ∘ₗ LinearMap.adjoint L) ≥ 0` and `Real.sqrt` is never applied to a negative number.
  - When $\operatorname{rank} L < m$, `L(ℝ^n)` has `volume = 0` in `ℝ^m` so the LHS is `0`, matching `0 * volume A = 0` in `ℝ≥0∞` even when `volume A = ⊤`.
- **Note vs. Lean:** The note's Statement and Fidelity section match the Lean declaration faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Linear-Coarea-Formula-Euclidean`.
