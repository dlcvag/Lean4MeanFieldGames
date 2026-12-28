Verdict: PASS

# Fidelity Audit: `Law-Realization-On-Rich-Space`

- **Note:** `vault/AnalysisBase/Transport/Law-Realization-On-Rich-Space.md`
- **Lean declarations:** `AnalysisBase.Transport.IsRichSpace.exists_measurable_map_eq`, `AnalysisBase.Transport.exists_memLp_lawOfFun_eq`
- **Challenge:** `Challenges/AnalysisBase/Transport/RichSpace.lean`
- **Specs:** `lean/AnalysisBase/Spec/Transport/Law.lean`, `lean/AnalysisBase/Spec/Transport/RichSpace.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $(\Omega, P)$ be a rich probability space, i.e., there exists a measurable $\Gamma : \Omega \to \mathbb{R}$ with $P \circ \Gamma^{-1} = \lambda\vert_{[0, 1]}$ (Lebesgue measure restricted to $[0, 1]$).
- **Claims:**
  1. (`IsRichSpace.exists_measurable_map_eq`): If $G$ is a standard Borel space and $\mu$ is a Borel probability measure on $G$, then there exists a measurable $X : \Omega \to G$ with $P \circ X^{-1} = \mu$.
  2. (`exists_memLp_lawOfFun_eq`): If $E$ is a complete separable normed space with its Borel $\sigma$-algebra and $\mu \in \mathcal{P}_2(E)$, then there exists $X \in L^2(P; E)$ with $\mathcal{L}(X) = \mu$.

## Binder and hypothesis table

Covers both (1) `IsRichSpace.exists_measurable_map_eq` and (2) `exists_memLp_lawOfFun_eq`.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Measurable sample space $\Omega$ (both theorems). |
| `{P : Measure Ω}` | source | Measure $P$ on $\Omega$ (both). |
| `[IsProbabilityMeasure P]` | source | $P$ is a probability measure in (2) (also implied by `hP` since $P(\Omega) = (P.\mathrm{map}\ \Gamma)(\mathbb{R}) = \lambda([0, 1]) = 1$). |
| `(hP : IsRichSpace P)` | source | Richness of $(\Omega, P)$: `∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Icc (0 : ℝ) 1)` (both). |
| `{G : Type*}`, `[MeasurableSpace G]`, `[StandardBorelSpace G]` | source | Standard Borel target space $G$ in (1). |
| `(μ : Measure G)`, `[IsProbabilityMeasure μ]` | source | Borel probability measure $\mu$ on $G$ in (1). |
| `{E : Type*}`, `[NormedAddCommGroup E]`, `[MeasurableSpace E]`, `[BorelSpace E]`, `[SecondCountableTopology E]`, `[CompleteSpace E]` | source | Complete separable normed space $E$ with Borel $\sigma$-algebra (hence Polish and `StandardBorelSpace E`) in (2). |
| `(μ : WassersteinSpace 2 E)` | source | Probability measure $\mu \in \mathcal{P}_2(E)$ with finite second moment in (2). |

## Proof sketch (project lemma, `plan.md` §7)

1. `IsRichSpace.exists_measurable_map_eq`: By Kuratowski's Borel isomorphism theorem, every standard Borel space $G$ admits a measurable embedding into $\mathbb{R}$ with measurable image, so $\mu$ can be pushed forward to a Borel probability measure $\nu$ on $\mathbb{R}$ and pulled back via a measurable left inverse (with fallback to a point in the nonempty support of $\mu$ — $\mu$ is a probability measure so $G$ is nonempty). For $\nu$ on $\mathbb{R}$, the generalized inverse CDF (quantile function) $Q(u) = \inf \{t \in \mathbb{R} : \nu((-\infty, t]) \ge u\}$ is monotone (hence measurable) on $(0, 1)$ and pushes $\lambda\vert_{[0, 1]}$ forward to $\nu$ (the endpoints $\{0, 1\}$ have Lebesgue measure $0$). Composing $Q$ (and the Borel inverse into $G$) with the measurable uniform variable $\Gamma : \Omega \to \mathbb{R}$ supplied by `hP` yields a measurable $X : \Omega \to G$ with `P.map X = (P.map Γ).map f = (volume.restrict (Icc 0 1)).map f = μ`.
2. `exists_memLp_lawOfFun_eq`: A complete separable normed space $E$ with its Borel $\sigma$-algebra is Polish, hence `StandardBorelSpace E`. Applying (1) to the underlying probability measure `μ.toMeasure` yields a measurable $X : \Omega \to E$ with `P.map X = μ.toMeasure`. Because `μ ∈ WassersteinSpace 2 E` has finite second moment, $\int_\Omega \|X(\omega)\|_e^2\,dP(\omega) = \int_E \|x\|_e^2\,d\mu(x) < \infty$, so `MemLp X 2 P`, and `lawOfFun P X hX = μ` because both have underlying measure `μ.toMeasure`.

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean for both theorems.
2. **Edge cases and junk values:** In (1), `IsProbabilityMeasure μ` guarantees $G$ is nonempty (avoiding empty-type issues when inverting the Borel embedding). In (2), `lawOfFun` selects a `WassersteinSpace 2 E` element with underlying measure `P.map X`, which is unique and equals `μ`. No Bochner integrals, divisions, or derivatives appear.
3. **Constants and witnesses:** Existential random variable `X` depends on `P, hP, μ`.
4. **Vacuity and fidelity:** Non-vacuous (e.g., $\Omega = [0, 1]$ with Lebesgue measure and $\Gamma = \mathrm{id}$, $G = E = \mathbb{R}$, $\mu = \delta_0$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
