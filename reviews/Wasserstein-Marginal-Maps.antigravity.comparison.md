Verdict: PASS

## Source premises first

This note is tagged `project-lemma` with `sources: []`: no printed source states these definitions verbatim; they are the standard marginal projections on the 2-Wasserstein space of a product. From the note's design statement:

- Given complete separable normed spaces $E, F$ with $E \times F$ carrying the Euclidean $L^2$ norm $\|(x, y)\|^2 = \|x\|^2 + \|y\|^2$, the marginal maps $\mathcal{P}_2(E \times F) \to \mathcal{P}_2(E)$ and $\mathcal{P}_2(E \times F) \to \mathcal{P}_2(F)$ push a probability measure with finite second moment forward along the first and second coordinate projections.

## Comparison of note and Lean against specification

- **Note:** `vault/AnalysisBase/Transport/Wasserstein-Marginal-Maps.md`
- **Declarations:** `marginalFst`, `marginalSnd`, `lipschitzWith_ofLp_fst`, `lipschitzWith_ofLp_snd` in `lean/AnalysisBase/Spec/Transport/Law.lean`
- **Exact match:** `marginalFst` and `marginalSnd` apply `TauCeti.WassersteinSpace.map` to the coordinate projections `(WithLp.ofLp z).1` and `(WithLp.ofLp z).2`, which are measurable and `1`-Lipschitz (`lipschitzWith_ofLp_fst`, `lipschitzWith_ofLp_snd`).
- **Non-blocking note:** Lean automatically omits unused section variables (`[CompleteSpace E]`, `[CompleteSpace F]`, `[SecondCountableTopology E]`, `[SecondCountableTopology F]`) from `marginalFst` and `marginalSnd` (and unused Borel instances from the Lipschitz lemmas), making the Lean declarations slightly more general than the note's prose. The proof uses only measurability and the `1`-Lipschitz bound, so they hold in the stated generality.

### Separate verdicts for a definition

1. **Body:** PASS. `marginalFst` and `marginalSnd` are `TauCeti.WassersteinSpace.map` along the first and second coordinate projections, proved measurable and `1`-Lipschitz by `lipschitzWith_ofLp_fst` and `lipschitzWith_ofLp_snd`.
2. **Carrier or type:** PASS. `WassersteinSpace 2 (WithLp 2 (E × F)) → WassersteinSpace 2 E` (resp. `F`), using the Euclidean `L²` product norm.
3. **Well-definedness independently of representatives:** PASS. Defined directly on elements of `WassersteinSpace 2` (measures, not quotient representatives).
4. **Characterization vs. mere consistency:** PASS. The underlying measure of `marginalFst μ` (resp. `marginalSnd μ`) is literally the pushforward of `μ` along `fst` (resp. `snd`), uniquely determining the marginal.
5. **Dependence on arbitrary choices / junk values:** PASS. Uses `TauCeti.WassersteinSpace.map` directly with no `Classical.choose` and no fallback or junk values.

## Table of binders and hypotheses

Applies per declaration as noted in the Reason column (unused section variables are omitted by Lean):

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E F : Type*}` | typing | Carrier types for the two factor spaces. |
| `[NormedAddCommGroup E]`, `[NormedAddCommGroup F]` | source | Normed space structures (used for the `L²` product norm and `1`-Lipschitz bounds). |
| `[MeasurableSpace E]`, `[BorelSpace E]`, `[MeasurableSpace F]` | source | Measurable/Borel structures needed for `marginalFst` (`[BorelSpace F]` for `marginalSnd`; `measurable_edist_right` uses `BorelSpace` on the codomain). |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
