Verdict: PASS

# Fidelity Audit: `L2-Law-Wasserstein-Stability`

- **Note:** `vault/AnalysisBase/Transport/L2-Law-Wasserstein-Stability.md`
- **Lean declarations:** `AnalysisBase.Transport.lawOfFun_congr_ae`, `AnalysisBase.Transport.dist_lawOfFun_sq_le`, `AnalysisBase.Transport.dist_lawOfLp_le`, `AnalysisBase.Transport.dist_pairLaw_sq_le`, `AnalysisBase.Transport.dist_safeLaw_sq_le`, `AnalysisBase.Transport.dist_safePairLaw_sq_le`
- **Challenge:** `Challenges/AnalysisBase/Transport/LawOfL2.lean`
- **Spec:** `lean/AnalysisBase/Spec/Transport/Law.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $(\Omega, P)$ be a probability space, and let $E, F$ be complete separable normed spaces with their Borel $\sigma$-algebras (with `E × F` carrying the Euclidean $L^2$ norm `WithLp 2 (E × F)`).
- Let $\mathcal{L}(X) \in \mathcal{P}_2(E)$ be the law of $X \in L^2(P; E)$ (`lawOfFun`), $\mathcal{L}(X, Y) \in \mathcal{P}_2(E \times F)$ the joint law (`pairLaw`), and `safeLaw`, `safePairLaw` their total versions (defaulting to $\delta_0$ off $L^2$).
- **Claims:**
  1. (`lawOfFun_congr_ae`): If $X, Y \in L^2(P; E)$ and $X = Y$ $P$-a.e., then $\mathcal{L}(X) = \mathcal{L}(Y)$.
  2. (`dist_lawOfFun_sq_le`): For $X, Y \in L^2(P; E)$, $W_2(\mathcal{L}(X), \mathcal{L}(Y))^2 \le \int_\Omega \|X - Y\|^2\,dP$.
  3. (`dist_lawOfLp_le`): For $\theta_1, \theta_2 \in L^2(P; E)$, $W_2(\mathcal{L}(\theta_1), \mathcal{L}(\theta_2)) \le \|\theta_1 - \theta_2\|_{L^2(P; E)}$.
  4. (`dist_pairLaw_sq_le`): For $X_1, X_2 \in L^2(P; E)$ and $Y_1, Y_2 \in L^2(P; F)$, $W_2(\mathcal{L}(X_1, Y_1), \mathcal{L}(X_2, Y_2))^2 \le \int_\Omega \|X_1 - X_2\|^2\,dP + \int_\Omega \|Y_1 - Y_2\|^2\,dP$.
  5. (`dist_safeLaw_sq_le`): Same as (2) for `safeLaw P X` and `safeLaw P Y` when $X, Y \in L^2(P; E)$.
  6. (`dist_safePairLaw_sq_le`): Same as (4) for `safePairLaw P X₁ Y₁` and `safePairLaw P X₂ Y₂` when $X_1, X_2 \in L^2(P; E)$ and $Y_1, Y_2 \in L^2(P; F)$.

## Binder and hypothesis table

Covers all six declarations: (1) `lawOfFun_congr_ae`, (2) `dist_lawOfFun_sq_le`, (3) `dist_lawOfLp_le`, (4) `dist_pairLaw_sq_le`, (5) `dist_safeLaw_sq_le`, and (6) `dist_safePairLaw_sq_le`.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω E : Type*}` (and `{F : Type*}` in (4), (6)) | typing | Universe-polymorphic carrier types. |
| `[MeasurableSpace Ω]` | source | Measurable structure on $\Omega$ (all six). |
| `[NormedAddCommGroup E]`, `[MeasurableSpace E]`, `[BorelSpace E]` | source | Normed space $E$ with Borel $\sigma$-algebra (all six). |
| `[SecondCountableTopology E]`, `[CompleteSpace E]` | source | Separability and completeness of $E$, making $\mathcal{P}_2(E)$ a metric space ((2)–(6); unused in (1)). |
| `[NormedAddCommGroup F]`, `[MeasurableSpace F]`, `[BorelSpace F]`, `[SecondCountableTopology F]`, `[CompleteSpace F]` | source | Complete separable normed space $F$ with Borel $\sigma$-algebra ((4), (6)). |
| `(P : Measure Ω)`, `[IsProbabilityMeasure P]` | source | Probability space $(\Omega, P)$ (all six). |
| `{X Y : Ω → E}` | source | Random variables in (1), (2), (5). |
| `(hX : MemLp X 2 P)`, `(hY : MemLp Y 2 P)` | source | $X, Y \in L^2(P; E)$ in (1), (2), (5) (prevents `diracZeroLaw` fallback in (5) and non-integrable Bochner `0` in (2), (5)). |
| `(h : X =ᵐ[P] Y)` | source | Almost-everywhere equality hypothesis in (1). |
| `(θ₁ θ₂ : Lp E 2 P)` | source | Elements of $L^2(P; E)$ in (3). |
| `{X₁ X₂ : Ω → E}`, `{Y₁ Y₂ : Ω → F}` | source | Pairs of random variables in (4), (6). |
| `(hX₁ : MemLp X₁ 2 P)`, `(hY₁ : MemLp Y₁ 2 P)`, `(hX₂ : MemLp X₂ 2 P)`, `(hY₂ : MemLp Y₂ 2 P)` | source | $L^2$ integrability of all four components in (4), (6) (prevents `diracZeroLaw` fallback in (6) and ensures genuine Bochner integrals). |

## Proof sketch (project lemma, `plan.md` §7)

1. `lawOfFun_congr_ae`: `lawOfFun P X hX` is uniquely characterized by its underlying measure `P.map X`; `Measure.map_congr h` gives `P.map X = P.map Y`, hence equality in `WassersteinSpace 2 E`.
2. `dist_lawOfFun_sq_le`: The pushforward coupling `π = P.map (fun ω ↦ (X ω, Y ω))` has marginals `P.map X` and `P.map Y` (the underlying measures of `lawOfFun P X hX` and `lawOfFun P Y hY`). By definition of $W_2^2$ as the infimum of transport costs over couplings,
   $$W_2(\mathcal{L}(X), \mathcal{L}(Y))^2 \le \int_{E \times E} \|x - y\|^2\,d\pi(x, y) = \int_\Omega \|X(\omega) - Y(\omega)\|^2\,dP(\omega).$$
3. `dist_lawOfLp_le`: Apply (2) to representatives of `θ₁` and `θ₂`, note `∫ ω, ‖θ₁ ω - θ₂ ω‖ ^ 2 ∂P = ‖θ₁ - θ₂‖ ^ 2`, and take square roots (both sides are nonnegative).
4. `dist_pairLaw_sq_le`: Apply (2) to the `WithLp 2 (E × F)`-valued variables `ω ↦ WithLp.toLp 2 (Xᵢ ω, Yᵢ ω)` (which belong to `L²(P)` by `memLp_toLp_pair`), and expand the squared Euclidean product norm `‖WithLp.toLp 2 (X₁ ω, Y₁ ω) - WithLp.toLp 2 (X₂ ω, Y₂ ω)‖ ^ 2 = ‖X₁ ω - X₂ ω‖ ^ 2 + ‖Y₁ ω - Y₂ ω‖ ^ 2`; linearity of the integral splits the sum since both terms are integrable.
5. `dist_safeLaw_sq_le` and (6) `dist_safePairLaw_sq_le`: Under the explicit `MemLp · 2 P` hypotheses, `safeLaw` unfolds directly to `lawOfFun` and `safePairLaw` unfolds directly to `pairLaw`, reducing immediately to (2) and (4).

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean for all six declarations. Note (1) properly omits the unused `[SecondCountableTopology E]` and `[CompleteSpace E]`.
2. **Edge cases and junk values:** Under the `MemLp · 2 P` hypotheses, `‖X - Y‖ ^ 2`, `‖X₁ - X₂‖ ^ 2`, and `‖Y₁ - Y₂‖ ^ 2` are all genuinely integrable, so no Bochner integral takes a junk `0`. Similarly, `safeLaw` and `safePairLaw` never hit their `diracZeroLaw` fallback in (5) and (6). Although `lawOfFun` uses `Classical.choose`, its underlying measure is uniquely `P.map X` and `WassersteinSpace` equality reduces to measure equality.
3. **Constants and witnesses:** Implicit constant `1` in all inequalities; no existential witnesses.
4. **Vacuity and fidelity:** Non-vacuous (e.g., `E = F = ℝ`, `P` any probability measure; equality is attained when `Y = X + c`). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
