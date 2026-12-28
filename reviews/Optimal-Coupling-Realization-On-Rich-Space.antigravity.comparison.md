Verdict: PASS

# Fidelity Audit: `Optimal-Coupling-Realization-On-Rich-Space`

- **Note:** `vault/AnalysisBase/Transport/Optimal-Coupling-Realization-On-Rich-Space.md`
- **Lean declaration:** `AnalysisBase.Transport.exists_memLp_lawOfFun_eq_dist`
- **Challenge:** `Challenges/AnalysisBase/Transport/RichSpace.lean`
- **Specs:** `lean/AnalysisBase/Spec/Transport/Law.lean`, `lean/AnalysisBase/Spec/Transport/RichSpace.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $(\Omega, P)$ be a rich probability space, i.e., there exists a measurable $\Gamma : \Omega \to \mathbb{R}$ with $P \circ \Gamma^{-1} = \lambda\vert_{[0, 1]}$.
- Let $E$ be a complete separable normed space with its Borel $\sigma$-algebra, and let $\mu, \nu \in \mathcal{P}_2(E)$.
- **Claim:** There exist $X, Y \in L^2(P; E)$ such that $\mathcal{L}(X) = \mu$, $\mathcal{L}(Y) = \nu$, and
  $$W_2(\mu, \nu)^2 = \int_\Omega \|X(\omega) - Y(\omega)\|^2\,dP(\omega).$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω E : Type*}` | typing | Universe-polymorphic carrier types. |
| `[MeasurableSpace Ω]` | source | Measurable structure on $\Omega$. |
| `[NormedAddCommGroup E]`, `[MeasurableSpace E]`, `[BorelSpace E]`, `[SecondCountableTopology E]`, `[CompleteSpace E]` | source | Complete separable normed space $E$ with Borel $\sigma$-algebra (hence Polish, so optimal couplings exist and `E × E` is standard Borel). |
| `{P : Measure Ω}`, `[IsProbabilityMeasure P]` | source | Probability space $(\Omega, P)$. |
| `(hP : IsRichSpace P)` | source | Richness of $(\Omega, P)$: `∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Icc (0 : ℝ) 1)`. |
| `(μ ν : WassersteinSpace 2 E)` | source | Two probability measures $\mu, \nu \in \mathcal{P}_2(E)$ with finite second moment. |

## Proof sketch (project lemma, `plan.md` §7)

Since $E$ is a Polish space and $\mu, \nu \in \mathcal{P}_2(E)$, there exists an optimal coupling probability measure $\pi$ on $E \times E$ whose first and second marginals are `μ.toMeasure` and `ν.toMeasure` and whose squared transport cost satisfies
$$\int_{E \times E} \|x - y\|^2\,d\pi(x, y) = W_2(\mu, \nu)^2.$$
Because $E$ is Polish, $E \times E$ is also Polish, hence `StandardBorelSpace (E × E)`. Applying `IsRichSpace.exists_measurable_map_eq` to $\pi$ produces a measurable map $Z : \Omega \to E \times E$ with $P \circ Z^{-1} = \pi$. Setting $X(\omega) = Z(\omega).1$ and $Y(\omega) = Z(\omega).2$, both $X$ and $Y$ are measurable with pushforward laws $P \circ X^{-1} = \mu$ and $P \circ Y^{-1} = \nu$. Since $\mu, \nu \in \mathcal{P}_2(E)$ have finite second moments, `hX : MemLp X 2 P` and `hY : MemLp Y 2 P`, with `lawOfFun P X hX = μ` and `lawOfFun P Y hY = ν`. Finally, by change of variables along $Z$,
$$\int_\Omega \|X(\omega) - Y(\omega)\|^2\,dP(\omega) = \int_{E \times E} \|x - y\|^2\,d\pi(x, y) = W_2(\mu, \nu)^2.$$

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean.
2. **Edge cases and junk values:** Because `hX : MemLp X 2 P` and `hY : MemLp Y 2 P`, `X - Y ∈ L²(P; E)`, so `ω ↦ ‖X ω - Y ω‖ ^ 2` is genuinely integrable and the Bochner integral is never a junk `0`.
3. **Constants and witnesses:** Existential witnesses `X, Y` (with their `MemLp` proofs) depend on `P, hP, μ, ν`.
4. **Vacuity and fidelity:** Non-vacuous (e.g., $\Omega = [0, 1]$ with Lebesgue measure, $E = \mathbb{R}$, $\mu = \delta_0$, $\nu = \delta_1$, giving $W_2^2 = 1$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
