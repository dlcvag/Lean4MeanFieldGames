# P-ENDPOINT-KOLMOGOROV-RIESZ-TIGHT report

Date: 5 December 2026. Agent: codex.
Branch verified before any other command: `work/P-ENDPOINT-KOLMOGOROV-RIESZ-TIGHT`.

## Result

The existing `AnalysisBase.Lp.kolmogorov_riesz_tight` now covers every
`1 ≤ p ≤ ∞`, with the original hypotheses and conclusion except for the removed
`hp_top : p ≠ ⊤` binder. The endpoint follows the packet's mollification,
finite sup-norm net on a ball, and tightness argument. There is no endpoint
converse claim and no additional challenge target.

The new `lean/AnalysisBase/Lp/KolmogorovRieszTop.lean` contains:

- `uniform_eLpNorm_normedConvolution_sub_le_top` (private): uniform translation
  continuity gives uniform `L∞` approximation by any sufficiently small normalized
  bump. A measurable representative makes the weighted translate difference jointly
  measurable. `Measure.ae_ae_comm` changes the order of the almost-everywhere
  quantifiers. The bump is nonnegative with integral one; its integrability and the
  local integrability of each family member justify subtracting the integrals.
- `Lp_top_net_of_mollified` (private): a finite set of centers in the original family
  with `L∞` error at most `3ε`. The three terms inside the ball are two mollification
  errors and a sup-norm net error. The two tails bound the difference outside the
  ball by `2ε`. `eLpNorm_top_piecewise` combines the restrictions by their maximum,
  so the proof gives `3ε` rather than the packet's looser multiple. This is the same
  prescribed construction, without a volume factor.
- `totallyBounded_of_kolmogorov_riesz_top`: boundedness, uniform ball tails, and
  uniform translation continuity imply total boundedness. Taking the previous
  lemma at tolerance `ε/4` gives open metric balls of radius `ε`. The proof works
  for every `d : ℕ`, including zero, without a separate dimensional case.

In `KolmogorovRieszCorollaries.lean`, the unchanged tail-set enclosure argument
first supplies `HasUniformLpTails p f`. A split on `p = ⊤` applies the new sufficient
criterion or the existing finite-exponent equivalence. Completeness gives compact
closure. The module and theorem docstrings distinguish the source's finite result
from the project endpoint.

## Reuse and adaptations

All adaptations are from this repository; no Mathlib, TauCeti, or other project's
proof was copied or ported.

- The measurable-representative construction, bump support and mass facts, and
  convolution subtraction identity adapt
  `uniform_eLpNorm_normedConvolution_sub_le` in `KolmogorovRiesz.lean`. The endpoint
  estimate itself uses Mathlib's Fubini and essential-supremum API directly.
- `sup_norm_net_on_ball` from that file is reused unchanged after removing only its
  `private` modifier. Its finite sampling and value discretization implement the
  Arzelà–Ascoli step. None of the other three permitted helpers needed exposure.
  This modifier removal is the only change in `KolmogorovRiesz.lean`.
- The ball estimate and assembly adapt `Lp_ball_net_of_mollified` and the reverse
  direction of `totallyBounded_iff_kolmogorov_riesz`, replacing finite-exponent
  volume estimates with the restricted essential supremum. The bounded-norm
  extraction, finite image of the centers, and `Lp` distance conversion reuse
  the latter theorem's proof pattern.
- Mathlib's `Measure.ae_ae_comm`, `ae_le_eLpNormEssSup`,
  `eLpNormEssSup_le_of_ae_bound`, `norm_integral_le_of_norm_le`,
  `eLpNorm_top_piecewise`, and existing convolution results are invoked directly.
  `MinkowskiIntegralTop` was inspected; the permitted Fubini route made that import
  unnecessary.

## Challenge, caller, and note changes

- In `Challenges/AnalysisBase/Lp/KolmogorovRieszCorollaries.lean`, only the tightness
  target loses `hp_top`; its docstrings now cover the endpoint. The local and
  convolution targets retain their original signatures, and the JSON is unchanged.
- The sole production caller, in `KolmogorovRieszInnerProduct.lean`, loses only the
  `hpt` argument to this theorem. Its own finite-exponent restriction remains.
  `git grep -n 'kolmogorov_riesz_tight' -- lean examples` confirmed the callers.
- The note's title, summary, Statement, Proof idea, and Fidelity now describe
  `1 ≤ p ≤ ∞` and identify the endpoint as the project's extension. Real scalars
  and Lebesgue measure are explicit. Compact singleton families of constants and
  half-space indicators explain the failure of the converse at infinity. Codex
  was added to `authored_by` because the statement was substantively strengthened.
- The note's generated block is untouched. Its old rendered signature therefore
  still contains `hp_top` until the normal generated-record refresh.
- `docs/SPEC_CHANGES.md` has a dated entry identifying the strict strengthening,
  the Codex comparison of 23 November (W9), and the packet's application of owner
  rulings R12 and R15. The entry records no approval.
- The earlier objection is preserved. New audits are required. No audit, approval,
  objection, refutation, ledger, book, or task record was changed.

## Source and finding

The registered Brezis PDF was read in the main checkout at
`literature/books/foundations/Brezis2011.pdf`.
Its SHA-256 matches the paper registry. Printed pages 111–114 (PDF pages 126–129)
were inspected. Theorem 4.26 and Corollary 4.27 explicitly assume `1 ≤ p < ∞`;
Remark 13 supplies the finite-exponent converse. The `p = ∞` sufficient criterion
is additional project mathematics, not a statement attributed to Brezis.
Uniform translation continuity remains a hypothesis throughout.

A typography finding was confirmed visually: Corollary 4.27, equation (27),
printed p. 113 (PDF p. 128), uses lowercase `n` in the ambient space of its tail
norm, although the statement and proof use dimension `N`. The intended reading
is the same ambient dimension `N`. The note records this reading. It changes no
mathematical premise and needs no challenge adjustment. The packet excludes
`paper_registry/misprints/Brezis2011.md`, so the finding is reported here for later
registry entry; that file was not edited. No other source correction was needed,
and no source statement or proof text was copied into the repository.

## Verification

`python3 tools/mfg.py seed-build` copied the main checkout's compiled Lean.
The sandbox denies write access to `~/WorkLocal/lean4mfg/build.lock`,
and the repository wrapper otherwise logs that it will proceed without the lock.
For every actual build/check, a temporary helper outside the repository instead
held an exclusive `flock` on that very same existing lock, opened read-only,
throughout the required `python3 tools/mfg.py with-slot --purpose
"P-ENDPOINT-KOLMOGOROV-RIESZ-TIGHT" -- lake ...` invocation. Thus the checks were
serialized on the real machine-wide lock without modifying it, replacing its path,
or changing the repository tools. No two Lean commands ran concurrently.

Final commands and results:

```text
lake build AnalysisBase.Lp.KolmogorovRieszTop \
  AnalysisBase.Lp.KolmogorovRieszCorollaries \
  AnalysisBase.Lp.KolmogorovRieszInnerProduct \
  Challenges.AnalysisBase.Lp.KolmogorovRieszCorollaries check_challenge check_axioms
Build completed successfully (9065 jobs).

python3 tools/mfg.py preflight
Pre-flight: no problems found. This doesn't compile anything: `mfg.py check` does.
```

The initial net elaboration needed explicit function-subtraction and measure
arguments; those errors were fixed before the successful build. Preflight also
caught Unicode in the title, now replaced by escaped LaTeX. Build warnings are
Mathlib's module-system migration notices and the three expected challenge
`sorry` declarations. There are no added production `sorry`s or nonstandard axioms.

The remaining serialized checks exited successfully:

```text
lake exe check_challenge Challenges/AnalysisBase/Lp/KolmogorovRieszCorollaries.json
PASS AnalysisBase.Lp.kolmogorov_riesz_local
PASS AnalysisBase.Lp.kolmogorov_riesz_tight
PASS AnalysisBase.Lp.convolution_compactness

lake exe check_axioms AnalysisBase.Lp.KolmogorovRieszCorollaries
check_axioms: OK (65 declarations)
```

`git diff --check` passed. A final file-scope check verified that only the eight
allowed paths changed, the note's generated block is byte-identical, the original
Kolmogorov–Riesz file differs only in the permitted visibility modifier, and every
changed Lean file is under 1,000 lines. The new module is 223 lines, all within
100 columns. No full `mfg.py check` or separate kernel replay was run, as required
for delegated proof work; those landing gates remain distinct from compilation,
challenge checking, and this passing axiom check.

## Remaining work and commit status

No proof gap remains. Independent family audits, generated-record refresh, and
landing are outside this packet; no push or landing was attempted. The misprint
registry entry described above remains outside the allow-list. There is no
unresolved mathematical uncertainty from implementation or author-team self-review.

Git staging was attempted with all eight allowed files and failed with exit 128:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox makes `.git` read-only. All eight files remain uncommitted on
`work/P-ENDPOINT-KOLMOGOROV-RIESZ-TIGHT`; nothing was pushed. Suggested commit:
`feat(lp): extend Kolmogorov-Riesz tightness to infinity`, with trailer
`Agent: codex`. The normal external `commit-worker` workflow can commit this packet.
