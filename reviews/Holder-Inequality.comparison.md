# Fidelity Audit: Holder-Inequality

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`), Theorem 4.6 and Remark 2 (pp. 92–93):
- Let $\Omega \subseteq \mathbb{R}^d$ be equipped with Lebesgue measure.
- Let $p, q, r \in [1, \infty]$ satisfy $\frac{1}{p} + \frac{1}{q} = \frac{1}{r} \le 1$ (with Theorem 4.6 treating $r = 1$ and Remark 2 treating general $r \in [1, \infty]$).
- For measurable functions $f \in L^p(\Omega)$ and $g \in L^q(\Omega)$, the product $fg$ belongs to $L^r(\Omega)$ and satisfies
  $$
  \|fg\|_{L^r(\Omega)} \le \|f\|_{L^p(\Omega)} \, \|g\|_{L^q(\Omega)}.
  $$

## 2. Comparison of Source, Note, and Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Lp/Holder-Inequality.md`) states Hölder's inequality on an arbitrary subset $\Omega \subseteq \mathbb{R}^d$ with restricted Lebesgue measure `volume.restrict Ω`, for a real normed space $E$, exponents $1 \le r \le \infty$ and $p, q \in [0, \infty]$ satisfying $p^{-1} + q^{-1} = r^{-1}$ (which forces $p, q \ge r \ge 1$), and almost everywhere strongly measurable functions $\varphi : \mathbb{R}^d \to \mathbb{R}$ and $f : \mathbb{R}^d \to E$:
  $$
  \|\varphi f\|_{L^r(\Omega)} \le \|\varphi\|_{L^p(\Omega)} \, \|f\|_{L^q(\Omega)}
  $$
  in `[0, ∞]` (`ENNReal`), with no finite-norm assumption needed. The Fidelity section accurately compares this against Brezis (2011), Theorem 4.6 and Remark 2, and notes that it restates `MeasureTheory.eLpNorm_smul_le_mul_eLpNorm`.
- **Note vs. Lean**: The Lean theorem `AnalysisBase.Lp.eLpNorm_smul_le_mul_eLpNorm_on` in `lean/AnalysisBase/Lp/Holder.lean` and `Challenges/AnalysisBase/Lp/Holder.lean` matches the note word for word.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ of Euclidean space $\mathbb{R}^d$. |
| `{E : Type*}` | `ruled` | Target real normed space $E$, generalized from scalar values under section 14 of `plan.md` (independent proof sketch: since $\operatorname{norm}(\varphi(x) \cdot f(x)) = \operatorname{abs}(\varphi(x)) \operatorname{norm}(f(x))$ in any real normed space $E$, the vector-valued `eLpNorm` inequality reduces pointwise to the nonnegative scalar Hölder inequality applied to $\operatorname{abs}(\varphi)$ and $\operatorname{norm}(f)$). |
| `[NormedAddCommGroup E]` | `typing` | Normed additive group structure on $E$. |
| `[NormedSpace ℝ E]` | `typing` | Real normed space structure on $E$. |
| `{Ω : Set (EuclideanSpace ℝ (Fin d))}` | `source` | Subset $\Omega \subseteq \mathbb{R}^d$. |
| `{p : ℝ≥0∞}` | `source` | First integrability exponent $p \in [0, \infty]$. |
| `{q : ℝ≥0∞}` | `source` | Second integrability exponent $q \in [0, \infty]$. |
| `{r : ℝ≥0∞}` | `source` | Output integrability exponent $r \in [0, \infty]$. |
| `(_hr : 1 ≤ r)` | `source` | Banach-range condition $1 \le r \le \infty$. |
| `(h : p⁻¹ + q⁻¹ = r⁻¹)` | `source` | Hölder exponent relation $\frac{1}{p} + \frac{1}{q} = \frac{1}{r}$. |
| `{φ : EuclideanSpace ℝ (Fin d) → ℝ}` | `source` | Scalar factor $\varphi : \mathbb{R}^d \to \mathbb{R}$. |
| `{f : EuclideanSpace ℝ (Fin d) → E}` | `source` | Vector-valued factor $f : \mathbb{R}^d \to E$. |
| `(hφ : AEStronglyMeasurable φ (volume.restrict Ω))` | `standing` | Almost-everywhere strong measurability of $\varphi$ on $\Omega$. |
| `(hf : AEStronglyMeasurable f (volume.restrict Ω))` | `standing` | Almost-everywhere strong measurability of $f$ on $\Omega$. |

## 4. Theorem Dependency and Closure Checks

- **Constants and witnesses**: The inequality has constant $1$ and introduces no existential witnesses, matching Brezis Theorem 4.6 and Remark 2.
- **No junk-value or vacuity traps**: Because `1 ≤ r` and `p⁻¹ + q⁻¹ = r⁻¹` in `ℝ≥0∞`, we have $p^{-1} \le r^{-1} \le 1$ and $q^{-1} \le r^{-1} \le 1$, so $p, q \ge 1$. Under `hφ` and `hf`, `fun x => φ x • f x` is also `AEStronglyMeasurable` on `volume.restrict Ω`, so `eLpNorm` never hits its non-measurable $\infty$ junk branch, nor its $p = 0$ degenerate branch.

## 5. Mechanical Warnings (`mfg.py coherence`)

No mechanical warnings are reported for `Holder-Inequality` (`coherence: 244 notes, 0 problems`).
