# TORUS-P-INFINITY-DISCLOSURE report

Date: 2026-11-04. Author: codex. Branch verified before other work:
`work/TORUS-P-INFINITY-DISCLOSURE`.

The proposal in `docs/proposals/TORUS-P-INFINITY-DISCLOSURE.md` contains four complete replacement
Fidelity sections, ready to paste into the named notes. No Statement replacement is proposed: the
existing statements already display their restricted exponent ranges.

- **Torus-Rellich-Compactness:** discloses that Evans's remark and Brezis's compact embedding include
  $p=\infty$, explains the planned translation estimate and smooth graph-norm approximation route,
  and records the valid endpoint argument using uniformly bounded, equi-Lipschitz representatives
  and Arzelà–Ascoli. The endpoint is left to a separate result.
- **Torus-Rellich-Subsequence:** makes the same source restriction explicit, traces it to the
  compactness proof route, and gives the endpoint uniform subsequence argument. It retains the
  explanation of why the limit at $p=1$ is only asserted to be in $L^1$.
- **Torus-Sobolev-Translation-Estimate:** identifies the endpoint in Brezis, Proposition 9.3, and
  the $p=1$ implication in Remark 6. It explains why the planned smooth-density argument is finite
  exponent, states the stronger Lipschitz endpoint estimate, checks the factor $d$ including $d=0$,
  and preserves the existing disclosure of the coarser constant and the translation representation.
- **Torus-Rellich-Strong-Value-Weak-Gradient-Subsequence:** retains the $p=1$ counterexample and
  explains nonreflexivity at $p=\infty$ in positive dimension. A checked dyadic triangular-wave
  example shows actual failure of weak gradient subsequence extraction. A Hahn–Banach functional
  with alternating values on any chosen subsequence proves this without using multiplicative
  functionals or confusing the full weak topology with the weak-* topology. The text explicitly
  treats $d=0$ as the trivial exception and labels the counterexamples as informal mathematics.

## Evidence and validation

Read `AGENTS.md`, the task packet, the relevant rules in `plan.md`, all four original notes and
their comparison files, and `Challenges/AnalysisBase/Sobolev/TorusRellich.lean`. A read-only check
of the proof dependencies confirmed that the four targets are statements rather than production
proofs in this checkout. The proposal therefore describes the proof route in the notes, without
claiming that this route has already been formalized. The approximation and density results in
`lean/AnalysisBase/Sobolev/TorusDensity.lean` require a finite exponent.

The triangular-wave argument was checked independently: the functions are continuous and periodic,
their sup norms tend to zero, their derivative norms equal one, and every finite pattern of dyadic
derivative signs occurs on a positive-measure interval. This gives the exact finite-sum norm
identity needed to define and extend the alternating functional. The same triangular function
also explains failure of smooth density at infinity: a continuous derivative cannot approximate
its jump from $1$ to $-1$ in essential supremum norm with error less than one.

The theorem numbers, page references and source endpoint ranges follow the supplied comparisons.
The registered Evans and Brezis PDFs are absent from this clone, so those pages were not independently
re-read. The [publisher's preview for Brezis Chapter 9](https://link.springer.com/chapter/10.1007/978-0-387-70914-7_9)
confirms its standing exponent range $1\le p\le\infty$, but does not expose the cited theorem pages.
There is no unresolved mathematical issue in the proposed arguments; direct page verification is
the remaining source-check limitation.

The comparisons contain suggestions to remove the finite-exponent Lean hypothesis. That would be
outside this task; those suggestions were treated as review data, and the owner's choice to retain
the statements was followed. No Lean, challenge, note, frontmatter, generated section, bibliography,
or review record was changed. No `lake` command, compilation, audit recording or push was run.

Formatting checks passed: four complete Fidelity blocks, no line beginning with a vertical bar,
no compact less-than-p spelling, no inline math spanning lines, and no trailing whitespace.
`git diff --exit-code` confirmed that existing tracked files were unchanged; `git status --short
--untracked-files=all` listed exactly the two authorized new files. A final read-only mathematical
review found no substantive errors.

## Handoff

Only the two authorized Markdown files were created. They remain uncommitted: this session's sandbox
makes `.git` read-only, and the attempt to stage these two paths with `git add` was aborted before
dispatch. Suggested commit subject:
`docs(sobolev): disclose excluded torus infinity endpoints`, with trailer `Agent: codex`.
