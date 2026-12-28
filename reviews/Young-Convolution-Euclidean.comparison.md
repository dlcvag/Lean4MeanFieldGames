# Fidelity Audit Comparison: `Young-Convolution-Euclidean`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Theorem 4.15 (printed p. 104, $p = 1$) and Theorem 4.33 (printed p. 115, general exponents).

- **Domain and measure:** Let $d \in \mathbb{N}$ and consider $\mathbb{R}^d$ equipped with Lebesgue measure.
- **Exponents:** Let $1 \le p, q, r \le \infty$ satisfy $1 + \frac{1}{r} = \frac{1}{p} + \frac{1}{q}$ (with $1/\infty = 0$).
- **Functions:** Let $f \in L^p(\mathbb{R}^d; \mathbb{R})$ and $g \in L^q(\mathbb{R}^d; F)$ (where $F = \mathbb{R}$ in Brezis, generalized to a real Banach space $F$ per `plan.md` section 14).
- **Conclusion:** For Lebesgue-almost every $x \in \mathbb{R}^d$, the integrand $y \mapsto f(y) g(x - y)$ is Bochner integrable on $\mathbb{R}^d$; the convolution $(f * g)(x) = \int_{\mathbb{R}^d} f(y) g(x - y) \, dy$ belongs to $L^r(\mathbb{R}^d; F)$; and
  $$\lVert f * g \rVert_{L^r(\mathbb{R}^d)} \le \lVert f \rVert_{L^p(\mathbb{R}^d)} \lVert g \rVert_{L^q(\mathbb{R}^d)}.$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Lp.young_convolution_euclidean`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Dimension $d$ of $\mathbb{R}^d$. |
| `{F : Type*}` | `ruled` | General real Banach space carrier for values of $g$, allowed by `plan.md` section 14 where no geometry enters (independent proof sketch below). |
| `[NormedAddCommGroup F]` | `ruled` | Normed group structure on `F`, allowed by `plan.md` section 14. |
| `[NormedSpace ℝ F]` | `ruled` | Real normed space structure on `F`, allowed by `plan.md` section 14. |
| `[CompleteSpace F]` | `ruled` | Completeness of `F` (Banach space) needed for Bochner integration, allowed by `plan.md` section 14. |
| `{p q r : ℝ≥0∞}` | `source` | Extended nonnegative real exponents $p, q, r \in [0, \infty]$. |
| `(hp : 1 ≤ p)` | `source` | Hypothesis $1 \le p \le \infty$. |
| `(hq : 1 ≤ q)` | `source` | Hypothesis $1 \le q \le \infty$. |
| `(hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)` | `source` | Young's exponent relation $1 + 1/r = 1/p + 1/q$ (which together with $1 \le p, q$ entails $1 \le r$). |
| `{f : EuclideanSpace ℝ (Fin d) → ℝ}` | `source` | Scalar function $f : \mathbb{R}^d \to \mathbb{R}$. |
| `{g : EuclideanSpace ℝ (Fin d) → F}` | `source` | Banach-space-valued function $g : \mathbb{R}^d \to F$. |
| `(hf : MemLp f p volume)` | `source` | Hypothesis $f \in L^p(\mathbb{R}^d)$. |
| `(hg : MemLp g q volume)` | `source` | Hypothesis $g \in L^q(\mathbb{R}^d; F)$. |

### Independent Proof Sketch for the `plan.md` Section 14 Generalization

For a real Banach space $F$, let $\varphi(x) = |f(x)|$ and $\psi(x) = \lVert g(x) \rVert_F$. When $r = \infty$, $1/p + 1/q = 1$, so Hölder's inequality for every $x \in \mathbb{R}^d$ gives $\int_{\mathbb{R}^d} |f(y)| \lVert g(x-y) \rVert_F \, dy \le \lVert f \rVert_{L^p} \lVert g \rVert_{L^q} < \infty$ by translation and reflection invariance of Lebesgue measure; hence $y \mapsto f(y) g(x-y)$ is Bochner integrable in the Banach space $F$ for every $x$ and $\lVert (f * g)(x) \rVert_F \le \lVert f \rVert_{L^p} \lVert g \rVert_{L^q}$. When $r < \infty$, $1 \le p, q \le r < \infty$; decomposing $\varphi(y)\psi(x-y) = (\varphi(y)^p \psi(x-y)^q)^{1/r} \varphi(y)^{1 - p/r} \psi(x-y)^{1 - q/r}$ and applying three-factor Hölder with exponents $r$, $p r / (r - p)$, and $q r / (r - q)$ followed by Tonelli's theorem and translation invariance shows that $H(x) := \int_{\mathbb{R}^d} \varphi(y)\psi(x-y) \, dy$ satisfies $\lVert H \rVert_{L^r} \le \lVert f \rVert_{L^p} \lVert g \rVert_{L^q} < \infty$. In particular, $H(x) < \infty$ for a.e. $x \in \mathbb{R}^d$, which together with a.e. strong measurability of $y \mapsto f(y)g(x-y)$ guarantees Bochner integrability (`ConvolutionExistsAt`) at a.e. $x$, and $\lVert (f * g)(x) \rVert_F \le H(x)$ gives $f * g \in L^r(\mathbb{R}^d; F)$ with $\lVert f * g \rVert_{L^r} \le \lVert f \rVert_{L^p} \lVert g \rVert_{L^q}$.

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The inequality has sharp constant $1$ (`eLpNorm (f ⋆ g) r volume ≤ eLpNorm f p volume * eLpNorm g q volume`) and no hidden existential witnesses.
- **Vacuity and junk values:** Because `convolution` uses a Bochner integral (which returns `0` when the integrand is not integrable), the conclusion explicitly includes `∀ᵐ x, ConvolutionExistsAt f g x (ContinuousLinearMap.lsmul ℝ ℝ) volume`, preventing the norm inequality from holding trivially via Bochner-integral junk values (`docs/SPEC_CHANGES.md` ruling of 2026-04-12).
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Lp/Young-Convolution-Euclidean.md` matches `AnalysisBase.Lp.young_convolution_euclidean` and `Challenges.AnalysisBase.Lp.Young` (second theorem) exactly.
- **Definitions in closure:** Uses only standard Mathlib definitions (`EuclideanSpace`, `MeasureTheory.MemLp`, `MeasureTheory.ConvolutionExistsAt`, `MeasureTheory.convolution`, `MeasureTheory.eLpNorm`, `MeasureTheory.volume`).

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Young-Convolution-Euclidean`.
