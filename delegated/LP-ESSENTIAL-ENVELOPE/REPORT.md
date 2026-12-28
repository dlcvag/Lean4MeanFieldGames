# Report for `LP-ESSENTIAL-ENVELOPE`

## Summary of Work Done

1. **Surveyed Mathlib and the Literature:**
   - Read Gomes and Üçer (2026), Lemma `lub-lemma` (`main.tex`, lines 1337–1344) and its application in the proof of the measurable envelope proposition (`main.tex`, lines 3260–3305), as well as `paper_registry/analysis/GomesUcer2026-graph.md` (`lub-lemma`, `gap:envelope-finite`).
   - Searched Mathlib for existing countable-union essential supremum infrastructure on $\sigma$-finite / $s$-finite measure spaces and found `MeasureTheory.Measure.exists_ae_subset_biUnion_countable` (`Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean`, line 353), which already implements the finite-equivalent-measure maximization argument for families of measurable sets on any `[SFinite μ]`.

2. **Formalized and Proved All Results in `lean/AnalysisBase/Lp/EssentialEnvelope.lean`:**
   - `exists_essential_supremum_ereal` (`Essential-Supremum-Family-Exists`): Applies `Measure.exists_ae_subset_biUnion_countable` to the rational superlevel sets $\{x \mid q < f_i(x)\}$ for each $q \in \mathbb{Q}$ and takes the countable union $K = \bigcup_{q \in \mathbb{Q}} J_q$ of the resulting countable index sets. By density of $\mathbb{Q}$ in `EReal` (`exists_rat_btwn_ereal`), the countable pointwise supremum $g(x) = \sup_{j \in K} f_j(x)$ is measurable and is the least upper bound of $(f_i)_{i \in \iota}$ almost everywhere.
   - `exists_countable_subfamily_essential_supremum_ereal` (`Essential-Supremum-Countable-Subfamily`): Enumerates a nonempty countable index set containing $K$ by a sequence $u : \mathbb{N} \to \iota$, showing that $g(x) = \sup_{n \in \mathbb{N}} f_{u(n)}(x)$ is measurable, is the essential supremum of the family, and is the pointwise limit of its finite partial maxima $\sup_{k \le n} f_{u(k)}(x)$ via `tendsto_atTop_iSup`.
   - `exists_monotone_seq_essential_supremum_ereal` (`Essential-Supremum-Directed-Increasing`): For a family directed upward almost everywhere, recursively constructs $v(0) = u(0)$ and $v(n+1)$ dominating both $v(n)$ and $u(n+1)$ almost everywhere. Then $f_{v(n)} \le f_{v(n+1)}$ almost everywhere and $f_{v(n)} \to g$ almost everywhere.
   - `exists_countable_subfamily_essential_supremum_real`: Finite-valued corollary for a nonempty family of measurable functions $f_i : \alpha \to \mathbb{R}$ bounded above almost everywhere by an integrable function $B : \alpha \to \mathbb{R}$, deduced from `exists_countable_subfamily_essential_supremum_ereal` via coercion to `EReal` and `EReal.toReal`.

3. **Wrote `docs/proposals/LP-ESSENTIAL-ENVELOPE.md`:**
   - Recorded the note names, readable statements, citations (`Bog07` and `gomesExistenceStructureFirstOrder2026`), and character-for-character matching Lean signatures.

4. **Verification:**
   - `lake build AnalysisBase.Lp.EssentialEnvelope check_axioms` passed with 0 errors and 0 warnings.
   - `lake exe check_axioms AnalysisBase.Lp.EssentialEnvelope` passed (`check_axioms: OK (7 declarations)`).
   - `python3 tools/mfg.py check` passed all gates.

## Uncertainties and Surprises

- **Mathlib's `Measure.exists_ae_subset_biUnion_countable`:** Rather than having to manually construct a finite equivalent measure and maximize $\int \arctan(\sup_n f_{u(n)}) \, d\tilde{\mu}$, Mathlib already provides `Measure.exists_ae_subset_biUnion_countable` for measurable sets on any `[SFinite μ]` measure space (which includes `[SigmaFinite μ]`). Lifting this from measurable sets to measurable `EReal`-valued functions via rational superlevel sets $\{x \mid q < f_i(x)\}$ made the proof very clean and avoided any trigonometry or integration overhead.
- **No new public definitions needed:** All statements are expressed directly using Mathlib's `Measurable`, `SigmaFinite`, `EReal`, `Integrable`, `EventuallyLE` (`≤ᵐ[μ]`), and `Filter.Tendsto`.
