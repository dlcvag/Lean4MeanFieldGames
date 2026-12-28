# Fidelity Comparison: `Torus-Sobolev-Translation-Estimate`

Verdict: PASS

Rechecked on 8 December 2026; the statement is unchanged.

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Brezis2011` (Proposition 9.3, p. 267; Remark 6, p. 269; and Theorem 9.16 proof, p. 286) and `@Evans2010` (§5.7, Theorem 1 proof, pp. 286–288), adapted to the periodic torus $\mathbb{T}^d$:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$.
  - Finite integrability exponent $p \in [1, \infty)$ (`p : ℝ≥0∞` with $1 \le p$ and $p \neq \infty$, as in `@Evans2010`, §5.7, Theorem 1 proof via smooth approximation in $W^{1,p}$).
  - Sobolev element $u \in W^{1,p}(\mathbb{T}^d)$ (`u : W1p d p`).
  - Translation vector $h \in \mathbb{R}^d$ (`h : EuclideanSpace ℝ (Fin d)`), descending to the torus shift $q(h) \in \mathbb{T}^d$.
- **Conclusion:**
  The $L^p(\mathbb{T}^d)$ difference between the translated function $u(\cdot + q(h))$ and $u$ is controlled linearly in $|h|_2$ by the coordinate weak partial derivatives:
  $$\|u(\cdot + q(h)) - u\|_{L^p(\mathbb{T}^d)} \le d \|h\|_2 \sum_{i=1}^d \|\partial_i u\|_{L^p(\mathbb{T}^d)}.$$

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p \in [1, \infty)$. |
| `[Fact (1 ≤ p)]` | `source` | Lower bound $1 \le p$ required for $L^p(\mathbb{T}^d)$ and $W^{1,p}(\mathbb{T}^d)$ to be normed spaces. |
| `(hp : p ≠ ⊤)` | `source` | Finiteness condition $p < \infty$ matching the smooth-approximation Rellich–Kondrachov proof in `@Evans2010`, §5.7, Theorem 1 (pp. 286–288). |
| `(u : W1p d p)` | `ruled` | Element of the torus Sobolev space $W^{1,p}(\mathbb{T}^d)$, per owner decision D3 in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`. |
| `(h : EuclideanSpace ℝ (Fin d))` | `source` | Euclidean translation vector $h \in \mathbb{R}^d$. |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states the $L^p(\mathbb{T}^d)$ translation difference estimate $\|u(\cdot + h) - u\|_{L^p} \le d |h|_2 \sum_{i=1}^d \|\partial_i u\|_{L^p}$ for $1 \le p < \infty$, accurately citing `@Brezis2011`, Proposition 9.3, Remark 6, and Theorem 9.16, and `@Evans2010`, §5.7, Theorem 1 proof (pp. 287–288). The note also transparently explains the $p < \infty$ restriction (needed for density of smooth functions in $W^{1,p}$) and the non-optimal factor $d$ from coordinate-sum bounding.
- **Note vs. Lean / Challenge:** The theorem `AnalysisBase.Sobolev.norm_torusTranslate_value_sub_le` in `Challenges/AnalysisBase/Sobolev/TorusRellich.lean` matches the mathematical statement in the note.
- **Constants and Witnesses:** There are no existential witnesses; the explicit constant $(d : \mathbb{R})$ depends only on the dimension $d$, matching the source.
- **Vacuity, Junk Values, and Definitions:**
  - Translation on $L^p(\mathbb{T}^d)$ is defined via `Lp.compMeasurePreserving (fun x => x + torusQuotient d h) (measurePreserving_add_right (torusMeasure d) (torusQuotient d h))`, which is well-defined on $L^p$ equivalence classes and independent of representatives.
  - Because `1 ≤ p` holds (`[Fact (1 ≤ p)]`), the $L^p$ norms on both sides are genuine norms involving no junk values.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `norm_torusTranslate_value_sub_le`.
