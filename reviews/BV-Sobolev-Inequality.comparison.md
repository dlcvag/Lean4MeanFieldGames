# Audit comparison: `BV-Sobolev-Inequality`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.6.1, Theorem 5.10(i) (printed p. 216).
- **Premises in source:**
  - Dimension $d \in \mathbb{N}$ with $d \ge 2$ (standing range inherited from the $W^{1,1}$ Gagliardo–Nirenberg–Sobolev inequality Theorem 4.8 so that $p = d/(d-1)$ is finite).
  - A function $f \in BV(\mathbb{R}^d)$, meaning $f \in L^1(\mathbb{R}^d)$ and $\|Df\|(\mathbb{R}^d) < \infty$.
- **Conclusion in source:** There exists a constant $C_1 > 0$ depending only on the dimension $d$ (independent of $f$) such that
  $$\|f\|_{L^{d/(d-1)}(\mathbb{R}^d)} \le C_1 \|Df\|(\mathbb{R}^d).$$

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.bv_sobolev_inequality` in `Challenges.AnalysisBase.BoundedVariation.SobolevInequalities`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Ambient Euclidean dimension $d$ of $\mathbb{R}^d$. |
| `(hd : 2 ≤ d)` | standing | Dimension range $d \ge 2$ inherited in Evans–Gariepy §5.6.1 Theorem 5.10(i) from Theorem 4.8 so that $d/(d-1)$ is finite. |
| `(f : E d → ℝ)` (inside conclusion) | source | Ambient real-valued function $f$ in Theorem 5.10(i). |
| `MemBV univ f` (inside conclusion) | source | $f \in BV(\mathbb{R}^d)$, i.e. `Integrable f volume` and `variation univ f < ⊤`. |

## Theorem structure, witnesses, and vacuity check

- **Constant dependence:** `∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f, ...` places `C₁` outside `∀ f`, so `C₁` depends only on `d`, matching Evans–Gariepy Theorem 5.10(i).
- **No junk values or vacuity:**
  - Since `2 ≤ d`, `(d : ℝ≥0∞) - 1` is finite and nonzero, so `(d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)` is the exact `ℝ≥0∞` representation of $d/(d-1)$.
  - `eLpNorm` is `ℝ≥0∞`-valued and cannot silently default to `0` on non-integrable functions.
  - `MemBV univ f` guarantees `Integrable f volume`, so every divergence pairing `∫ x in univ, f x * div φ.val x` in `variation univ f` is an honest integral.
- **Note vs. Lean:** The note's Statement and Fidelity section match `bv_sobolev_inequality` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `BV-Sobolev-Inequality`.
