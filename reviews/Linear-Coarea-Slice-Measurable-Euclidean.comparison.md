# Audit comparison: `Linear-Coarea-Slice-Measurable-Euclidean`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §3.4.2, Lemma 3.4(i) (printed p. 126).
- **Premises in source:**
  - Dimensions $n, m \in \mathbb{N}$ with $m \le n$.
  - A linear map $L : \mathbb{R}^n \to \mathbb{R}^m$.
  - A Lebesgue-measurable set $A \subseteq \mathbb{R}^n$.
- **Conclusion in source:** The function $y \mapsto \mathcal{H}^{n-m}(A \cap L^{-1}\{y\})$ is $\mathcal{L}^m$-measurable (almost-everywhere Borel measurable with respect to Lebesgue measure on $\mathbb{R}^m$).

## Binder table

Target declaration: `AnalysisBase.Lp.aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace` in `Challenges.AnalysisBase.Lp.LinearCoarea`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n m : ℕ}` | source | Dimensions $n$ and $m$ of $\mathbb{R}^n$ and $\mathbb{R}^m$ in Evans–Gariepy Lemma 3.4(i) (includes $m = 0$ and $m = n$). |
| `(hmn : m ≤ n)` | source | Dimension ordering $m \le n$ in Lemma 3.4(i) (ensures `n - m` is exact natural subtraction). |
| `(L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))` | source | Linear map $L : \mathbb{R}^n \to \mathbb{R}^m$. |
| `{A : Set (EuclideanSpace ℝ (Fin n))}` | source | Subset $A \subseteq \mathbb{R}^n$. |
| `(hA : NullMeasurableSet A volume)` | source | Lebesgue measurability of $A$ (`NullMeasurableSet` for `volume`). |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** `AEMeasurable` with respect to `volume` on `EuclideanSpace ℝ (Fin m)` into `ℝ≥0∞` is precisely $\mathcal{L}^m$-measurability; no integrals or default values appear.
- **Note vs. Lean:** The note's Statement and Fidelity section match the Lean declaration faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Linear-Coarea-Slice-Measurable-Euclidean`.
