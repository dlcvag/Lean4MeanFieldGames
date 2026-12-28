# Report: `WEAK-LIMIT-TOOLS-CONTRACT`

## Notes and challenges written

### Challenge modules and configurations
- `Challenges/AnalysisBase/FunctionalAnalysis/WeakProduct.lean`
- `Challenges/AnalysisBase/FunctionalAnalysis/WeakProduct.json`
- `Challenges/AnalysisBase/Lp/NonnegCone.lean`
- `Challenges/AnalysisBase/Lp/NonnegCone.json`

### Vault notes (9)
1. `vault/AnalysisBase/FunctionalAnalysis/Weakly-Tendsto-Prod-Iff.md` (`AnalysisBase.FunctionalAnalysis.weakly_tendsto_prod_iff`)
2. `vault/AnalysisBase/FunctionalAnalysis/Weakly-Tendsto-Pi-Iff.md` (`AnalysisBase.FunctionalAnalysis.weakly_tendsto_pi_iff`)
3. `vault/AnalysisBase/FunctionalAnalysis/Exists-Subseq-Weakly-Tendsto-Prod.md` (`AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_prod`)
4. `vault/AnalysisBase/FunctionalAnalysis/Mem-Of-Weakly-Tendsto.md` (`AnalysisBase.FunctionalAnalysis.mem_of_weakly_tendsto`)
5. `vault/AnalysisBase/Lp/Convex-NonnegCone.md` (`AnalysisBase.Lp.convex_nonnegCone`)
6. `vault/AnalysisBase/Lp/IsClosed-NonnegCone.md` (`AnalysisBase.Lp.isClosed_nonnegCone`)
7. `vault/AnalysisBase/Lp/Ae-Nonneg-Of-Weakly-Tendsto.md` (`AnalysisBase.Lp.ae_nonneg_of_weakly_tendsto`)
8. `vault/AnalysisBase/Lp/Tendsto-Integral-Mul-Of-Weakly-Tendsto.md` (`AnalysisBase.Lp.tendsto_integral_mul_of_weakly_tendsto`)
9. `vault/AnalysisBase/Lp/Tendsto-Integral-Mul-Of-Weakly-Tendsto-Of-Tendsto.md` (`AnalysisBase.Lp.tendsto_integral_mul_of_weakly_tendsto_of_tendsto`)

## Results left out

None. Every result proposed in `docs/proposals/WEAK-LIMIT-TOOLS.md` is proved in `lean/AnalysisBase/FunctionalAnalysis/WeakProduct.lean` or `lean/AnalysisBase/Lp/NonnegCone.lean`, and all 9 theorem signatures depend only on `Mathlib`.

## Sources

`sources` is left empty (`[]`) in all 9 notes because these are standard weak-limit, nonnegative-cone, and Hölder-pairing infrastructure lemmas introduced for the project (`source = "new"` in `WEAK-LIMIT-TOOLS.toml`) with no single source text.

## Challenge builds run

- Waited for concurrent `land-FGU-SP-EXTENSION` verification processes on the machine to finish, then built the two challenge modules sequentially, one at a time:
  1. `lake build Challenges.AnalysisBase.FunctionalAnalysis.WeakProduct`
  2. `lake build Challenges.AnalysisBase.Lp.NonnegCone`
  Both succeeded with only the expected `sorry` warnings.
- Validated note front matter, `Statement` Markdown/LaTeX constraints, `[[...]]` links, line lengths, and challenge JSON targets against `tools/project.py` and `tools/book.py`.

## Points to note

- **Inline measure-space binders in `Challenges/AnalysisBase/Lp/NonnegCone.lean`.** `lean/AnalysisBase/Lp/NonnegCone.lean` declares `variable {α : Type*} [MeasurableSpace α] {μ : Measure α}` at file level, whereas `Challenges/AnalysisBase/Lp/NonnegCone.lean` places `{α : Type*} [MeasurableSpace α] {μ : Measure α}` inline on each theorem per `AGENTS.md`. Because `α` is the sole universe-polymorphic type parameter and every theorem mentions `μ : Measure α`, both elaborate to the identical binder prefix `.{u_1} {α : Type u_1} [MeasurableSpace α] {μ : Measure α]`.
- **Non-vacuous Bochner integrals in `L^p`–`L^q` pairing notes.** Recorded explicitly in `Fidelity` for `Tendsto-Integral-Mul-Of-Weakly-Tendsto` and `Tendsto-Integral-Mul-Of-Weakly-Tendsto-Of-Tendsto` that Hölder's inequality makes every integrand $f_n g$, $f_0 g$, $f_n g_n$, and $f_0 g_0$ genuinely $\mu$-integrable, so Lean's default value of $0$ for non-integrable integrals is never triggered.
- **Note without `task` in `coherence.py`.** As noted in the previous contract packets, `task` was omitted from front matter per `TASK.md`; `tools/coherence.py` lines 251–252 currently checks `if not task:` whenever `challenge` is set.
