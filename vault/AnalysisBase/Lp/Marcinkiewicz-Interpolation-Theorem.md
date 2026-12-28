---
type: "theorem"
title: "Marcinkiewicz Interpolation Theorem"
summary: "A sublinear map of weak types (p₀, q₀) and (p₁, q₁), with pⱼ ≤ qⱼ and q₀ ≠ q₁, between two arbitrary measure spaces is of strong type (p, q) for the interpolated exponents, with a constant depending only on the data, and with Folland's explicit constants when q₀, q₁ < ∞ and when p₁ = q₁ = ∞."
tags: ["lp-spaces", "interpolation", "marcinkiewicz", "weak-lp"]
aliases: ["Folland Theorem 6.28", "Off-Diagonal Marcinkiewicz Interpolation"]
lean: ["AnalysisBase.Lp.marcinkiewicz_interpolation_theorem", "AnalysisBase.Lp.marcinkiewicz_interpolation_bound", "AnalysisBase.Lp.marcinkiewicz_interpolation_bound_top"]
challenge: "Challenges.AnalysisBase.Lp.MarcinkiewiczFull"
task: "MARCINKIEWICZ-FULL"
sources: ["FollandRealAnalysis"]
authored_by: ["claude"]
---

## Statement

Throughout, $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, $(X, \mu)$ and $(Y, \nu)$ are arbitrary measure spaces, and for a measurable $g$ on $Y$ and $0 < q < \infty$ the weak $L^q$ quasi-norm is
$$[g]_q = \sup_{\alpha > 0} \alpha \, \nu\bigl(\{y : |g(y)| > \alpha\}\bigr)^{1/q}.$$
Exponents live in $[1, \infty]$, with $1/\infty = 0$. For $p_0, p_1 \in [1, \infty]$, write $\mathcal D = L^{p_0}(\mu) + L^{p_1}(\mu)$, the functions $f_0 + f_1$ with $f_j \in L^{p_j}(\mu)$. A map $T$ from functions $X \to \mathbb{K}$ to functions $Y \to \mathbb{K}$ is called here *admissible for $(p_0, p_1)$* if, for all $f, g \in \mathcal D$:

1. $T f$ is almost everywhere strongly measurable on $(Y, \nu)$;
2. $|T(f + g)| \le |T f| + |T g|$ $\nu$-almost everywhere;
3. $|T(c f)| = c \, |T f|$ $\nu$-almost everywhere, for every real $c > 0$.

Given also $q_j \in [1, \infty]$ and $C_j > 0$, $T$ is *of weak type $(p_j, q_j)$ with constant $C_j$* if, for every $g \in L^{p_j}(\mu)$, $[T g]_{q_j} \le C_j \|g\|_{L^{p_j}(\mu)}$ when $q_j < \infty$, and $\|T g\|_{L^\infty(\nu)} \le C_j \|g\|_{L^{p_j}(\mu)}$ when $q_j = \infty$.

**Theorem (Folland 6.28).** Let $p_0, p_1, q_0, q_1 \in [1, \infty]$ with $p_0 \le q_0$, $p_1 \le q_1$ and $q_0 \ne q_1$, and let $C_0, C_1 > 0$. For $0 < t < 1$ define $p$ and $q$ by
$$\frac1p = \frac{1-t}{p_0} + \frac{t}{p_1}, \qquad \frac1q = \frac{1-t}{q_0} + \frac{t}{q_1}.$$
There is a function $t \mapsto B_t \in [0, \infty)$ on $(0, 1)$, depending only on $p_0, p_1, q_0, q_1, C_0, C_1$, with the following properties.

- For every $t \in (0, 1)$, every choice of $\mathbb{K}$, $(X, \mu)$ and $(Y, \nu)$, and every $T$ admissible for $(p_0, p_1)$ and of weak types $(p_0, q_0)$ and $(p_1, q_1)$ with constants $C_0$ and $C_1$: for every $f \in L^p(\mu)$, $T f \in L^q(\nu)$ and
$$\|T f\|_{L^q(\nu)} \le B_t \, \|f\|_{L^p(\mu)}.$$
- If $p_0 < \infty$, then $B_t \, |p - p_0|$ stays bounded as $t \to 0^+$; if $p_0 = \infty$, then $B_t$ stays bounded as $t \to 0^+$. Likewise at $p_1$ as $t \to 1^-$.

**The constant when $q_0, q_1 < \infty$.** Under the same hypotheses, with $q_0, q_1 < \infty$, the bound holds with
$$B_t = 2 \left( q \sum_{j=0}^{1} C_j^{q_j} \Bigl(\frac{p_j}{p}\Bigr)^{q_j/p_j} \frac{1}{|q - q_j|} \right)^{1/q}.$$

**The constant when $p_1 = q_1 = \infty$.** Let $1 \le p_0 \le q_0 < \infty$, $C_0, C_1 > 0$, $0 < t < 1$, $1/p = (1-t)/p_0$ and $1/q = (1-t)/q_0$. Let $T$ satisfy conditions 1 and 2 above on $\mathcal D = L^{p_0}(\mu) + L^\infty(\mu)$ (positive homogeneity is not needed), be of weak type $(p_0, q_0)$ with constant $C_0$, and satisfy $\|T g\|_{L^\infty(\nu)} \le C_1 \|g\|_{L^\infty(\mu)}$ for every $g \in L^\infty(\mu)$. Then for every $f \in L^p(\mu)$, $T f \in L^q(\nu)$ and
$$\|T f\|_{L^q(\nu)} \le 2 \left( \frac{q \, C_0^{q_0} \, C_1^{q - q_0}}{q - q_0} \Bigl(\frac{p_0}{p}\Bigr)^{q_0/p_0} \right)^{1/q} \|f\|_{L^p(\mu)}.$$

## Why it matters

It turns endpoint weak-type bounds into strong $L^p \to L^q$ bounds at every intermediate pair of exponents. The off-diagonal form, $p_j \ne q_j$, is the one needed for fractional integration and Hardy–Littlewood–Sobolev type estimates (Folland, Theorem 6.36 and the exercises of §6.5); the diagonal form gives the Hardy–Littlewood maximal theorem on $L^p$ (Folland, Corollary 6.35) and the strong $L^p$ bounds for Calderón–Zygmund operators.

## Proof idea

Folland's proof, pp. 203–205. If $p_0 = p_1$ the theorem is Exercise 42: both weak bounds apply to $f$ itself, and integrating the smaller of the two tail bounds in the layer-cake formula gives the result. Otherwise relabel so that $p_0 < p_1$. For $f \in L^p(\mu)$ and $A > 0$ split $f = g_A + h_A$ with $h_A = f$ where $|f| \le A$ and $h_A = A \,\mathrm{sgn} f$ elsewhere (Proposition 6.25), so that $g_A \in L^{p_0}$, $h_A \in L^{p_1}$ and $\int |g_A|^{p_0} \le p_0 \int_A^\infty \beta^{p_0 - 1} \lambda_f(\beta)\, d\beta$, $\int |h_A|^{p_1} = p_1 \int_0^A \beta^{p_1 - 1} \lambda_f(\beta)\, d\beta$ (6.29). Sublinearity gives $\lambda_{Tf}(2\alpha) \le \lambda_{Tg_A}(\alpha) + \lambda_{Th_A}(\alpha)$ (6.31). When $q_0, q_1 < \infty$, take $A = \alpha^\sigma$ with $\sigma$ from (6.32), insert the weak-type bounds into $\|Tf\|_q^q = 2^q q \int \alpha^{q-1} \lambda_{Tf}(2\alpha)\, d\alpha$ (6.30), apply Minkowski's inequality for integrals, which needs $q_j / p_j \ge 1$ (6.34), and evaluate the inner integrals, treating $q_1 > q_0$ and $q_1 < q_0$ separately. This gives the explicit constant when $\|f\|_p = 1$, and positive homogeneity extends it to all $f$. Case I ($p_1 = q_1 = \infty$): take $A = \alpha / C_1$, so that $\lambda_{T h_A}(\alpha) = 0$; the bound is then already of degree one in $f$. Cases II and III ($q_1 = \infty > p_1$, or $q_0 = \infty > p_0$): choose $A = (\alpha/d)^\sigma$ with $d$ depending on $\|f\|_p$ so that one of the two distribution functions vanishes. The endpoint behaviour of $B_t$ is read off the constants. The library's diagonal proofs (`AnalysisBase.Lp.Marcinkiewicz`, `MarcinkiewiczTop`) and Minkowski's integral inequality (`AnalysisBase.Lp.MinkowskiIntegral`) supply most of the measure theory; no σ-finiteness is needed, because $f \in L^p$ vanishes outside a σ-finite set.

## Fidelity

**Source.** G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed. (Wiley, 1999), §6.5: the definitions of sublinear, strong type and weak type on p. 202, Theorem 6.28 on p. 203, and its proof with the two printed constants on pp. 203–205. The weak quasi-norm $[\,\cdot\,]_q$ is that of p. 198.

**The three targets.** `marcinkiewicz_interpolation_theorem` is Theorem 6.28 as printed, in every case. `marcinkiewicz_interpolation_bound` is the constant printed on p. 205 for $q_0, q_1 < \infty$. `marcinkiewicz_interpolation_bound_top` is the constant printed for Case I, p. 205, but it drops the positive homogeneity that Folland's sublinearity includes (p. 202), so it is stronger than the printed case. Folland prints no explicit constant for Cases II and III or for $p_0 = p_1$; those cases are covered by the first target only.

**Binders, against Folland.**

| Binder or hypothesis | Where it comes from |
|---|---|
| Two measure spaces `X`, `μ` and `Y`, `ν`, arbitrary (no σ-finiteness) | Source: "$(X, \mathcal M, \mu)$ and $(Y, \mathcal N, \nu)$ are measure spaces". |
| Scalars `𝕜` with `[RCLike 𝕜]`, the same for inputs and outputs | Standing: Folland's $L^p$ functions are complex-valued, and his results hold for real-valued ones; `𝕜` is $\mathbb{R}$ or $\mathbb{C}$. |
| `p₀ p₁ q₀ q₁ : ℝ≥0∞` with `1 ≤ pⱼ`, `pⱼ ≤ qⱼ`, `q₀ ≠ q₁` | Source. `pⱼ ≤ qⱼ` and `1 ≤ pⱼ` give `qⱼ ≥ 1`. Allowed: $p_0 = p_1$ (Exercise 42), $p_0 > p_1$, $q_j = \infty$, $p_j = q_j = \infty$. |
| `C₀ C₁ : ℝ≥0` with `0 < Cⱼ` | Source: the definition of weak type on p. 202 asks for $C > 0$. |
| `t ∈ Ioo 0 1`, and `p`, `q` given by `p⁻¹ = ofReal (1 - t) * p₀⁻¹ + ofReal t * p₁⁻¹` and likewise for `q` | Source: Folland's two defining equations, in `ℝ≥0∞` arithmetic where `∞⁻¹ = 0`. Since $q_0 \ne q_1$, $q < \infty$; and $p < \infty$. |
| `T : (X → 𝕜) → (Y → 𝕜)`, defined on all functions | Typing. Folland's $T$ is defined on $\mathcal D$, a space of classes. Every hypothesis here is asked only on $\mathcal D$, and $T$ is not asked to respect almost-everywhere equality, so any Folland $T$, composed with the quotient map, satisfies them. |
| `hT_meas`: `T (f₀ + f₁)` is a.e. strongly measurable for `f₀ ∈ L^{p₀}`, `f₁ ∈ L^{p₁}` | Source: $T$ maps $\mathcal D$ "to the space of measurable functions on $Y$". For scalar values a.e. strong measurability is a.e. equality with a measurable function. |
| `hT_add`: `‖T (f + g)‖ ≤ ‖T f‖ + ‖T g‖` a.e., for `f = f₀ + f₁`, `g = g₀ + g₁` in $\mathcal D$ | Source: sublinearity, first half. Almost everywhere rather than everywhere, which is weaker, and true for Folland's $T$ since his functions are taken up to null sets. |
| `hT_smul`: `‖T (c • f)‖ = c ‖T f‖` a.e., for `f ∈ 𝒟` and real `c > 0` | Source: sublinearity, second half. Not assumed in the third target, whose bound doesn't need it. |
| `hT₀`, `hT₁` for `qⱼ < ∞`: `⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / qⱼ.toReal) ≤ Cⱼ * eLpNorm g pⱼ μ` for every `g ∈ L^{pⱼ}` | Source: weak type $(p_j, q_j)$, $[Tg]_{q_j} \le C_j \|g\|_{p_j}$. The supremum over $s \in [0, \infty]$ equals Folland's over $\alpha > 0$, since $s = 0$ and $s = \infty$ contribute $0$. Folland's "$T$ maps $L^{p_j}$ into weak $L^{q_j}$" follows from the bound and `hT_meas`. |
| `hT₀`, `hT₁` for `qⱼ = ∞`: `eLpNorm (T g) ∞ ν ≤ Cⱼ * eLpNorm g pⱼ μ` | Source: "we shall say that $T$ is weak type $(p, \infty)$ iff $T$ is strong type $(p, \infty)$", p. 202. |
| `f`, `MemLp f p μ` | Source: "for all $f \in L^p(\mu)$"; $L^p(\mu) \subset \mathcal D$. |
| Conclusion `MemLp (T f) q ν ∧ eLpNorm (T f) q ν ≤ B t * eLpNorm f p μ` | Source: strong type $(p, q)$, $\|Tf\|_q \le B_p \|f\|_p$. |
| `∃ B : ℝ → ℝ≥0`, chosen before `𝕜`, the spaces, `T` and `f` | Source: "$B_p$ depends only on $p_j$, $q_j$, $C_j$ in addition to $p$". Indexed by $t$ rather than $p$: when $p_0 \ne p_1$, $t \mapsto p$ is injective, so this is the same; when $p_0 = p_1$, $p$ is constant while the best constant still varies with $q$ (it blows up as $q \to q_j$), so $t$ is the index the statement needs. |
| The four endpoint clauses, with `𝓝[>] 0` and `𝓝[<] 1` | Source: "for $j = 0, 1$, $B_p |p - p_j|$ (resp. $B_p$) remains bounded as $p \to p_j$ if $p_j < \infty$ (resp. $p_j = \infty$)". As $t \to 0^+$, $p \to p_0$, and as $t \to 1^-$, $p \to p_1$. When $p_0 = p_1$, $|p - p_j| = 0$, as in Folland's wording. |
| Second target: `q₀ ≠ ∞`, `q₁ ≠ ∞`, constant `2 (q Σⱼ Cⱼ^{qⱼ} (pⱼ/p)^{qⱼ/pⱼ} / |q - qⱼ|)^{1/q}` | Source: the constant on p. 205, $B_p = 2 q^{1/q} [\sum_j C_j^{q_j} (p_j/p)^{q_j/p_j} |q - q_j|^{-1}]^{1/q}$, rewritten as $2 (q \sum_j \dots)^{1/q}$. Folland derives it for $p_0 < p_1$; it is symmetric in $j$, so it also holds for $p_0 > p_1$, and for $p_0 = p_1$ the Exercise 42 argument (split the layer-cake integral at $\alpha = 1$ when $\|f\|_p = 1$) gives $q \sum_j C_j^{q_j} / |q - q_j|$, which is at most the $q$-th power of this constant because $p_j / p = 1$ and $2^q \ge 1$. |
| Third target: `p₁ = q₁ = ∞` substituted, `q₀ ≠ ∞`, `T` bounded on $L^\infty$ with constant `C₁`, constant `2 (q C₀^{q₀} C₁^{q - q₀} (p₀/p)^{q₀/p₀} / (q - q₀))^{1/q}` | Source: Case I on p. 205, where $|q - q_0| = q - q_0 > 0$. No `hT_smul`: with $A = \alpha / C_1$ the bound is $\|f\|_p^{p q_0 / p_0} = \|f\|_p^q$ times a constant, since $p/p_0 = q/q_0$, so no rescaling is needed. A stronger statement than with the hypothesis. |

**Nothing is restricted.** The statement is Folland's, on arbitrary measure spaces, with all exponents in $[1, \infty]$ that he allows, and with the constant's dependence and endpoint behaviour that he asserts. It supersedes the diagonal theorem of [[Marcinkiewicz-Interpolation]], which states the case $q_j = p_j$ on one measure space; what becomes of that note is the owner's decision under ruling R2 (`pending_decisions.md`).

**Vacuity.** The hypotheses are satisfiable. The identity on $X = Y$, $\mu = \nu$, is of weak types $(p_j, p_j)$ with $C_j = 1$ by Chebyshev's inequality, so it meets the first two targets for any $p_0 \ne p_1$ in $[1, \infty)$, and the third with $p_0 = q_0$. An off-diagonal witness: on $(0, \infty)$ with Lebesgue measure, $T f(x) = (\int_0^1 f) (1 + x)^{-1/2}$ is linear, of weak type $(1, 2)$ and $(2, 4)$ with constants $1$.

**Junk values.** The supremum defining $[\,\cdot\,]_q$ is in $[0, \infty]$, and its terms at $s = 0$ and $s = \infty$ are $0$, so nothing is lost or added. Every `toReal` is of a finite exponent: $q_j$ in the weak bounds only when $q_j \ne \infty$, and $p, q, p_j, q_j$ in the constants of the second and third targets, which are finite there. The denominators $|q - q_j|$ and $q - q_0$ are positive since $q$ lies strictly between $q_0$ and $q_1$. Real powers are of nonnegative bases. `ENNReal.ofReal` is applied to a nonnegative real.

## References

- [@FollandRealAnalysis, Theorem 6.28 with its proof, pp. 203-205] generalized: the main theorem matches Theorem 6.28 on arbitrary measure spaces, including $p_j\le q_j$, $q_0\ne q_1$, uniform dependence of the bound and endpoint behavior; the bound is indexed by t, and inputs/outputs are real or complex representatives with a.e. hypotheses on $L^{p_0}+L^{p_1}$. The note also states the two explicit constants from p. 205. Its separate Case I result, $p_1=q_1=\infty$, drops positive homogeneity and requires only subadditivity and measurability, strengthening the printed result’s sublinear hypothesis. Anchor: "The Marcinkiewicz Interpolation Theorem".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MarcinkiewiczFull`

**Lean:** `AnalysisBase.Lp.marcinkiewicz_interpolation_theorem`, in `AnalysisBase.Lp.MarcinkiewiczFull`

```lean
AnalysisBase.Lp.marcinkiewicz_interpolation_theorem.{u_1, u_2, u_3} {p₀ p₁ q₀ q₁ : ENNReal}
  (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hq₀₁ : q₀ ≠ q₁) {C₀ C₁ : NNReal}
  (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
  ∃ B,
    (∀ t ∈ Set.Ioo 0 1,
        ∀ (p q : ENNReal),
          p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹ →
            q⁻¹ = ENNReal.ofReal (1 - t) * q₀⁻¹ + ENNReal.ofReal t * q₁⁻¹ →
              ∀ {𝕜 : Type u_1} [inst : RCLike 𝕜] {X : Type u_2} {Y : Type u_3}
                [inst_1 : MeasurableSpace X] [inst_2 : MeasurableSpace Y]
                (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure Y) (T : (X → 𝕜) → Y → 𝕜),
                (∀ ⦃f₀ f₁ : X → 𝕜⦄,
                    MeasureTheory.MemLp f₀ p₀ μ →
                      MeasureTheory.MemLp f₁ p₁ μ →
                        MeasureTheory.AEStronglyMeasurable (T (f₀ + f₁)) ν) →
                  (∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄,
                      MeasureTheory.MemLp f₀ p₀ μ →
                        MeasureTheory.MemLp f₁ p₁ μ →
                          MeasureTheory.MemLp g₀ p₀ μ →
                            MeasureTheory.MemLp g₁ p₁ μ →
                              ∀ᵐ (y : Y) ∂ν,
                                ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤ ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖) →
                    (∀ ⦃f₀ f₁ : X → 𝕜⦄,
                        MeasureTheory.MemLp f₀ p₀ μ →
                          MeasureTheory.MemLp f₁ p₁ μ →
                            ∀ (c : ℝ),
                              0 < c → ∀ᵐ (y : Y) ∂ν, ‖T (c • (f₀ + f₁)) y‖ = c * ‖T (f₀ + f₁) y‖) →
                      (∀ ⦃g : X → 𝕜⦄,
                          MeasureTheory.MemLp g p₀ μ →
                            (q₀ ≠ ⊤ →
                                ⨆ s, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₀.toReal) ≤
                                  ↑C₀ * MeasureTheory.eLpNorm g p₀ μ) ∧
                              (q₀ = ⊤ →
                                MeasureTheory.eLpNorm (T g) ⊤ ν ≤
                                  ↑C₀ * MeasureTheory.eLpNorm g p₀ μ)) →
                        (∀ ⦃g : X → 𝕜⦄,
                            MeasureTheory.MemLp g p₁ μ →
                              (q₁ ≠ ⊤ →
                                  ⨆ s, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / q₁.toReal) ≤
                                    ↑C₁ * MeasureTheory.eLpNorm g p₁ μ) ∧
                                (q₁ = ⊤ →
                                  MeasureTheory.eLpNorm (T g) ⊤ ν ≤
                                    ↑C₁ * MeasureTheory.eLpNorm g p₁ μ)) →
                          ∀ ⦃f : X → 𝕜⦄,
                            MeasureTheory.MemLp f p μ →
                              MeasureTheory.MemLp (T f) q ν ∧
                                MeasureTheory.eLpNorm (T f) q ν ≤
                                  ↑(B t) * MeasureTheory.eLpNorm f p μ) ∧
      (p₀ ≠ ⊤ →
          ∃ M,
            ∀ᶠ (t : ℝ) in nhdsWithin 0 (Set.Ioi 0),
              ∀ (p : ENNReal),
                p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹ →
                  ↑(B t) * |p.toReal - p₀.toReal| ≤ M) ∧
        (p₀ = ⊤ → ∃ M, ∀ᶠ (t : ℝ) in nhdsWithin 0 (Set.Ioi 0), ↑(B t) ≤ M) ∧
          (p₁ ≠ ⊤ →
              ∃ M,
                ∀ᶠ (t : ℝ) in nhdsWithin 1 (Set.Iio 1),
                  ∀ (p : ENNReal),
                    p⁻¹ = ENNReal.ofReal (1 - t) * p₀⁻¹ + ENNReal.ofReal t * p₁⁻¹ →
                      ↑(B t) * |p.toReal - p₁.toReal| ≤ M) ∧
            (p₁ = ⊤ → ∃ M, ∀ᶠ (t : ℝ) in nhdsWithin 1 (Set.Iio 1), ↑(B t) ≤ M)
```

**Proof record:** [[Marcinkiewicz-Interpolation-Theorem.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
