# Fidelity Audit Comparison: `Young-Convolution-Inequality`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Theorem 4.15 (printed p. 104, $p = 1$) and Theorem 4.33 (printed p. 115, general exponents), generalized to an abelian measurable group $G$ with a $\sigma$-finite translation- and negation-invariant measure $\mu$ and a real Banach space $F$ per `plan.md` section 14 and `docs/SPEC_CHANGES.md` (2026-04-12).

- **Group and measure:** Let $G$ be an additive commutative group with measurable addition and negation, and let $\mu$ be a $\sigma$-finite measure on $G$ invariant under translation ($y \mapsto x + y$) and negation ($y \mapsto -y$).
- **Exponents:** Let $1 \le p, q, r \le \infty$ satisfy $1 + \frac{1}{r} = \frac{1}{p} + \frac{1}{q}$ (with $1/\infty = 0$).
- **Functions:** Let $f \in L^p(G, \mu; \mathbb{R})$ and $g \in L^q(G, \mu; F)$, where $F$ is a real Banach space.
- **Conclusion:** For $\mu$-almost every $x \in G$, the integrand $y \mapsto f(y) g(x - y)$ is Bochner integrable on $(G, \mu)$; the convolution $(f * g)(x) = \int_G f(y) g(x - y) \, d\mu(y)$ belongs to $L^r(G, \mu; F)$; and
  $$\lVert f * g \rVert_{L^r(\mu)} \le \lVert f \rVert_{L^p(\mu)} \lVert g \rVert_{L^q(\mu)}.$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Lp.young_convolution`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{G : Type*}` | `ruled` | General abelian measurable group carrier unifying $\mathbb{R}^d$ and $\mathbb{T}^d$, allowed by `plan.md` section 14 and `docs/SPEC_CHANGES.md` (2026-04-12) (independent proof sketch below). |
| `[AddCommGroup G]` | `ruled` | Abelian group structure on `G`, per `plan.md` section 14 and `docs/SPEC_CHANGES.md`. |
| `[MeasurableSpace G]` | `typing` | Measurable space structure on `G`. |
| `[MeasurableAdd₂ G]` | `ruled` | Joint measurability of addition on `G`, per `plan.md` section 14 and `docs/SPEC_CHANGES.md`. |
| `[MeasurableNeg G]` | `ruled` | Measurability of negation on `G`, per `plan.md` section 14 and `docs/SPEC_CHANGES.md`. |
| `{μ : Measure G}` | `ruled` | General invariant measure on `G`, per `plan.md` section 14 and `docs/SPEC_CHANGES.md`. |
| `[SigmaFinite μ]` | `ruled` | $\sigma$-finiteness of $\mu$ for Tonelli/Minkowski, per `plan.md` section 14 and `docs/SPEC_CHANGES.md`. |
| `[μ.IsAddLeftInvariant]` | `ruled` | Translation invariance of $\mu$, per `plan.md` section 14 and `docs/SPEC_CHANGES.md`. |
| `[μ.IsNegInvariant]` | `ruled` | Reflection invariance of $\mu$, per `plan.md` section 14 and `docs/SPEC_CHANGES.md`. |
| `{F : Type*}` | `ruled` | General real Banach space carrier for values of $g$, per `plan.md` section 14 and `docs/SPEC_CHANGES.md`. |
| `[NormedAddCommGroup F]` | `ruled` | Normed group structure on `F`, per `plan.md` section 14 and `docs/SPEC_CHANGES.md`. |
| `[NormedSpace ℝ F]` | `ruled` | Real normed space structure on `F`, per `plan.md` section 14 and `docs/SPEC_CHANGES.md`. |
| `[CompleteSpace F]` | `ruled` | Completeness of `F` (Banach space), per `plan.md` section 14 and `docs/SPEC_CHANGES.md`. |
| `{p q r : ℝ≥0∞}` | `source` | Extended nonnegative real exponents $p, q, r \in [0, \infty]$. |
| `(hp : 1 ≤ p)` | `source` | Hypothesis $1 \le p \le \infty$. |
| `(hq : 1 ≤ q)` | `source` | Hypothesis $1 \le q \le \infty$. |
| `(hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)` | `source` | Young's exponent relation $1 + 1/r = 1/p + 1/q$ (which together with $1 \le p, q$ entails $1 \le r$). |
| `{f : G → ℝ}` | `source` | Scalar function $f : G \to \mathbb{R}$. |
| `{g : G → F}` | `source` | Banach-space-valued function $g : G \to F$. |
| `(hf : MemLp f p μ)` | `source` | Hypothesis $f \in L^p(G, \mu)$. |
| `(hg : MemLp g q μ)` | `source` | Hypothesis $g \in L^q(G, \mu; F)$. |

### Independent Proof Sketch for the `plan.md` Section 14 Generalization

Let $\varphi(x) = |f(x)|$ and $\psi(x) = \lVert g(x) \rVert_F$. When $r = \infty$, $p$ and $q$ are Hölder conjugates ($1/p + 1/q = 1$). Because $\mu$ is translation- and negation-invariant, $y \mapsto x - y$ preserves $\mu$, so $\lVert y \mapsto g(x - y) \rVert_{L^q(\mu)} = \lVert g \rVert_{L^q(\mu)}$. Hölder's inequality at every $x \in G$ shows that $y \mapsto f(y)g(x-y)$ is Bochner integrable and $\lVert (f * g)(x) \rVert_F \le \lVert f \rVert_{L^p(\mu)} \lVert g \rVert_{L^q(\mu)}$. When $r < \infty$, $1 \le p, q \le r < \infty$. If $p = 1$ (or $q = 1$ by symmetry via $y \mapsto x - y$), Minkowski's integral inequality on $(G, \mu)$ and translation invariance yield $\lVert x \mapsto \int_G \varphi(y)\psi(x-y) \, d\mu(y) \rVert_{L^r(\mu)} \le \lVert \varphi \rVert_{L^1(\mu)} \lVert \psi \rVert_{L^r(\mu)}$. If $1 < p, q \le r < \infty$, decomposing $\varphi(y)\psi(x-y) = (\varphi(y)^p \psi(x-y)^q)^{1/r} \varphi(y)^{1 - p/r} \psi(x-y)^{1 - q/r}$ and applying three-factor Hölder with weights $1/r$, $1/p - 1/r$, and $1/q - 1/r$ followed by Tonelli's theorem (using `[SigmaFinite μ]`) and translation invariance gives $\lVert H \rVert_{L^r(\mu)} \le \lVert f \rVert_{L^p(\mu)} \lVert g \rVert_{L^q(\mu)} < \infty$ where $H(x) = \int_G \varphi(y)\psi(x-y) \, d\mu(y)$. Thus $H(x) < \infty$ $\mu$-a.e., ensuring Bochner integrability (`ConvolutionExistsAt`) $\mu$-a.e., and $\lVert (f * g)(x) \rVert_F \le H(x)$ gives $f * g \in L^r(G, \mu; F)$ with $\lVert f * g \rVert_{L^r(\mu)} \le \lVert f \rVert_{L^p(\mu)} \lVert g \rVert_{L^q(\mu)}$.

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The inequality has sharp constant $1$ (`eLpNorm (f ⋆ g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ`) and no hidden existential witnesses.
- **Vacuity and junk values:** Because `convolution` uses a Bochner integral (which returns `0` when the integrand is not integrable), the conclusion explicitly includes `∀ᵐ x ∂μ, ConvolutionExistsAt f g x (ContinuousLinearMap.lsmul ℝ ℝ) μ`, preventing the norm inequality from holding trivially via Bochner-integral junk values (`docs/SPEC_CHANGES.md` ruling of 2026-04-12).
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Lp/Young-Convolution-Inequality.md` matches `AnalysisBase.Lp.young_convolution` and `Challenges.AnalysisBase.Lp.Young` (first theorem) exactly.
- **Definitions in closure:** Uses only standard Mathlib definitions (`MeasurableAdd₂`, `MeasurableNeg`, `MeasureTheory.SigmaFinite`, `MeasureTheory.Measure.IsAddLeftInvariant`, `MeasureTheory.Measure.IsNegInvariant`, `MeasureTheory.MemLp`, `MeasureTheory.ConvolutionExistsAt`, `MeasureTheory.convolution`, `MeasureTheory.eLpNorm`).

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Young-Convolution-Inequality`.
