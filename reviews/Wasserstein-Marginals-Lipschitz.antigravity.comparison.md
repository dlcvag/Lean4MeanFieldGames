Verdict: PASS

# Fidelity Audit: `Wasserstein-Marginals-Lipschitz`

- **Note:** `vault/AnalysisBase/Transport/Wasserstein-Marginals-Lipschitz.md`
- **Lean declarations:** `AnalysisBase.Transport.lipschitzWith_marginalFst`, `AnalysisBase.Transport.lipschitzWith_marginalSnd`, `AnalysisBase.Transport.marginalFst_pairLaw`, `AnalysisBase.Transport.marginalSnd_pairLaw`
- **Challenge:** `Challenges/AnalysisBase/Transport/LawOfL2.lean`
- **Spec:** `lean/AnalysisBase/Spec/Transport/Law.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $E, F$ be complete separable normed spaces with their Borel $\sigma$-algebras, and give $E \times F$ the Euclidean $L^2$ norm `WithLp 2 (E × F)`.
- **Claims:**
  1. (`lipschitzWith_marginalFst`, `lipschitzWith_marginalSnd`): The marginal pushforward maps $\mathcal{P}_2(E \times F) \to \mathcal{P}_2(E)$ and $\mathcal{P}_2(E \times F) \to \mathcal{P}_2(F)$ are $1$-Lipschitz for $W_2$.
  2. (`marginalFst_pairLaw`, `marginalSnd_pairLaw`): On any probability space $(\Omega, P)$, for $X \in L^2(P; E)$ and $Y \in L^2(P; F)$, the marginals of the joint law $\mathcal{L}(X, Y)$ are $\mathcal{L}(X)$ and $\mathcal{L}(Y)$.

## Binder and hypothesis table

Covers all four declarations: (1) `lipschitzWith_marginalFst`, (2) `lipschitzWith_marginalSnd`, (3) `marginalFst_pairLaw`, and (4) `marginalSnd_pairLaw`.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{E F : Type*}` | typing | Universe-polymorphic carrier types (all four). |
| `[NormedAddCommGroup E]`, `[MeasurableSpace E]`, `[BorelSpace E]`, `[SecondCountableTopology E]`, `[CompleteSpace E]` | source | Complete separable normed space $E$ with Borel $\sigma$-algebra (all four). |
| `[NormedAddCommGroup F]`, `[MeasurableSpace F]`, `[BorelSpace F]`, `[SecondCountableTopology F]`, `[CompleteSpace F]` | source | Complete separable normed space $F$ with Borel $\sigma$-algebra (all four). |
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Measurable sample space $\Omega$ ((3), (4)). |
| `(P : Measure Ω)`, `[IsProbabilityMeasure P]` | source | Probability measure $P$ on $\Omega$ ((3), (4)). |
| `{X : Ω → E}`, `{Y : Ω → F}` | source | Component random variables ((3), (4)). |
| `(hX : MemLp X 2 P)`, `(hY : MemLp Y 2 P)` | source | $X \in L^2(P; E)$ and $Y \in L^2(P; F)$ ((3), (4)). |

## Proof sketch (project lemma, `plan.md` §7)

1. `lipschitzWith_marginalFst` and `lipschitzWith_marginalSnd`: The coordinate projections $\pi_1(x, y) = x$ and $\pi_2(x, y) = y$ from `WithLp 2 (E × F)` to `E` and `F` are continuous (hence Borel measurable) and $1$-Lipschitz for the Euclidean product norm, since $\|x_1 - x_2\|^2 \le \|x_1 - x_2\|^2 + \|y_1 - y_2\|^2$ and similarly for $y$. For any coupling $\gamma$ of $\mu, \nu \in \mathcal{P}_2(E \times F)$, the pushforward $(\pi_1 \times \pi_1)_* \gamma$ is a coupling of $(\pi_1)_* \mu$ and $(\pi_1)_* \nu$ with transport cost at most that of $\gamma$. Taking the infimum over couplings gives $W_2((\pi_1)_* \mu, (\pi_1)_* \nu) \le W_2(\mu, \nu)$ (and symmetrically for $\pi_2$); this is TauCeti's pushforward Lipschitz estimate for `WassersteinSpace.map`.
2. `marginalFst_pairLaw` and `marginalSnd_pairLaw`: Two elements of `WassersteinSpace 2` are equal iff their underlying measures are equal. Using `Measure.map_map`, the underlying measure of `marginalFst (pairLaw P X Y hX hY)` is `(P.map (fun ω ↦ WithLp.toLp 2 (X ω, Y ω))).map (fun z ↦ (WithLp.ofLp z).1) = P.map X`, which is the underlying measure of `lawOfFun P X hX`. Symmetrically for `marginalSnd_pairLaw`.

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean for all four declarations.
2. **Edge cases and junk values:** No Bochner integrals, divisions, or derivatives appear in any of the four statements; `Classical.choose` inside `lawOfFun` yields the unique `WassersteinSpace` element with underlying measure `P.map X` (or `P.map Y`).
3. **Constants and witnesses:** Explicit Lipschitz constant `1` in (1) and (2).
4. **Vacuity and fidelity:** Non-vacuous (e.g., `E = F = ℝ`, `P` any probability measure). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
