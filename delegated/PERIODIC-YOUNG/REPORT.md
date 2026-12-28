# PERIODIC-YOUNG report

Date: 2026-11-02. Agent: codex. Branch: `work/PERIODIC-YOUNG`.

## Result

Both challenge targets are proved with their exact signatures:
`AnalysisBase.Domains.young_periodic` and `AnalysisBase.Domains.young_periodic_L1`.
There are no additional hypotheses, changed targets, or unfinished proofs.
Only the permitted solution module and this report are changed.

## Proof and Mathlib reuse

The integer translates of `(0, 1]^d` form a disjoint measurable partition, proved
coordinatewise using `Int.ceil_eq_iff`. `Measure.restrict_iUnion` decomposes
Lebesgue measure. Mathlib's `UnitAddTorus.measurableEquivPiIoc`,
`UnitAddTorus.measurePreserving_equivPiIoc`, and `PiLp.volume_preserving_toLp`
provide the torus-to-Euclidean-cell bridge. The earlier `TORUS-MODEL` clone was
consulted read-only for this bridge; it is not imported or needed to build.

The absolute kernel is periodized as a series of functions on the torus.
Mathlib's `Lp.coeFn_tsum`, `summable_norm_of_tsum_eLpNorm_ne_top`, and
`enorm_tsum_le_tsum_enorm` supply convergence and the sharp norm bound, including
infinity. Thus no separate finite-exponent Minkowski proof is needed here.
The existing `AnalysisBase.Lp.young_convolution` bounds convolution with this
nonnegative kernel. Tonelli (`lintegral_sum_measure`, `lintegral_tsum`) identifies
the integral of the original integrand's norm with the torus majorant.
Finiteness proves actual Bochner integrability before the norm estimate is used.
Pointwise periodicity follows directly from equality of integrands.

The L1 target follows because the sum of the kernel's cell L1 norms equals its
global L1 norm. No signed periodization identity or `automorphize` construction
is needed. Auxiliary geometry is under `AnalysisBase.Domains.PeriodicYoung`;
the generic series and convolution-transfer lemmas are private.

## Critical cases and surprises

- `r = ∞`, `p = ∞`, and `q = ∞` are covered without additional assumptions by
  the series estimate and the existing group Young theorem. The exponent relation
  forces `q = 1, r = ∞` when `p = ∞`, and symmetrically for `q = ∞`.
- `d = 0` needs no special branch: the cell, torus, and lattice are singletons.
- The global quotient pulls back null sets to null sets; proving
  this through the translated cells is essential for global a.e. existence.
- The periodization series is used only on its a.e. convergence set. The proof
  does not exploit totalized nonintegrable integrals or divergent series.
- Compilation initially slowed while multiple processes loaded Mathlib. After
  building the Young dependency and reducing concurrency, iterations took seconds.
- No counterexample or instruction directing action outside this task was found.

## Validation

- `python3 tools/mfg.py doctor`: PASS.
- Required build of solution, challenge, `check_challenge`, and `check_axioms`: PASS.
- `lake exe check_challenge Challenges/AnalysisBase/Domains/PeriodicConvolution.json`:
  PASS for both `young_periodic` and `young_periodic_L1`.
- `lake exe check_axioms AnalysisBase.Domains.PeriodicConvolution`: PASS,
  `check_axioms: OK (58 declarations)`, including imported production dependencies.
- `python3 -m unittest discover -s tests`: PASS, 226 tests.
- Read-only source, import, structure, and dependency gates: PASS.
- `git diff --check`: PASS; production source contains none of the forbidden constructs.

The solution emits only the existing `import Mathlib` module-system advisory.
Challenge warnings concern its intentionally admitted targets and existing long
comment line. The challenge was not edited. `mfg.py check` was not invoked because
it calls `refresh`, which rewrites notes, ledger, and book files outside this task;
its source/import/structure/dependency checks were run directly without writes.

## Size and delivery

Solution: 462 lines, below the 1,000-line guideline. Report: 74 lines.
The attempted `git add` failed with `Unable to create .git/index.lock: Operation
not permitted`. Both files are therefore left uncommitted on `work/PERIODIC-YOUNG`.
Suggested commit: `feat(domains): prove periodic Young inequalities`, with trailer
`Agent: codex`. Nothing was pushed or landed on main.
