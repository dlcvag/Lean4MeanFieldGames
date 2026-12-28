# Stationary-paper port pilot

Date: 2 November 2026. Branch: `work/PORT-PILOT`.
Base: `939216d4fdf0d0f065856eabfb395662b90f5124`.
Lean and Mathlib: v4.35.0. This is an experimental comparison, not a fidelity approval
or a claim that either complete paper result has been formalized.

## Scope and method

The two targets are all clauses of `lem:ADFGU` (paper lines 559–615) and
`prop:coercAepsi` (lines 939–993). The former includes the improved Hamiltonian
upper bound, zero-mass flux, and flux membership in the conjugate gradient space.
The latter concerns the actual regularized MFG operator on the density/Sobolev
product, not just a scalar quotient limit.

The sibling was read only. Its clean HEAD for the source files examined was
`9cdc7dad5e84da878959fc382b2a0c852a93b874`; this differs from the older registry pin.
Source SHA-256 values (sibling Lean/Mathlib v4.30.0-rc2):

| Source | Physical lines | SHA-256 |
|---|---:|---|
| `Source/FGU-monotone_revised.tex` | 1998 | `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293` |
| `Hamiltonian/Estimates.lean` | 3409 | `62e94f2eae798f0ee70012eaae7cc50d78be14a364146c2a3b60472d74bb95e6` |
| `Theorems/SimplePower/Coercivity.lean` | 3007 | `d33e52682217da903e89120e2e50fdcff2b6316d3da9077fd22d858cec5157e5` |
| `Theorems/SimplePower/Banach/AbstractLifts.lean` | 2045 | `de7f2bb270d14436a72a80c3737df34259de4620b5d285190643d15dc0f8f6b9` |

The Lean files use the existing Spec without changes. In particular, its momentum
norm is the sup norm on `Fin d → ℝ`, and its measurability convention is Borel.
The direct radial estimate therefore accounts for the dimension in the dot-product
bound. No Euclidean transfer is claimed.

Port and direct-proof workers ran in parallel. Reported times are elapsed wall
time, including investigation and concurrent compilation; they are not CPU time,
serial effort estimates, or a controlled benchmark. Shared setup is listed
separately. Physical file lines include comments; route block counts exclude
shared headers/imports. Source closure counts must not be confused with file lines.

## Why the named sibling endpoints do not settle the comparison

`upper_bound_powergrowth` takes a radial estimate `h_slice` as an extra input.
`mDpH_mem_Lp_gammaBar'` takes measurability and membership of a dominating function.
These are useful decomposition lemmas, but copying their proofs does not discharge
all hypotheses of `lem:ADFGU` from the current Spec. A whole-sibling search did find
`paperSection8_hSlice_of_powerGrowth` in `Banach/AssemblyContext.lean:7710`, but
it assumes the old growth bundle's `H_upper_pointwise` field. Another path,
`PowerGrowthCore.exists_upper_constant`, uses monotonicity/convexity, an additional
hypothesis not present in `lem:ADFGU`. Neither is an unconditional discharge from
the current `HypothesisPowerGrowth` alone.

`isCoerciveAt_Aepsi_CLM` takes both an eventual lower bound `hbound` and divergence
of `g(v)/‖v‖` as hypotheses. It also needs the operator's auxiliary integrability
bundle and its Banach representatives. Its proof assembles an abstract coercivity
statement; the hard analytic estimates lie elsewhere in the chain.

The current Spec defines weak derivatives and solution predicates, but not a
Sobolev Banach graph, the regularized operator `Aε`, or its continuous-dual-valued
realization. Existing abstract variational inequalities do not fill those gaps.
The project task permits only two experimental Lean files, so rebuilding the entire
operator infrastructure here would conflate this pilot with a much larger task.

An elaborated dependency walk was also run against the sibling's existing v4.30.0-rc2
objects. It follows constants in both types and proof/definition bodies, expands
project structure constructors/fields, and stops at external modules. Declaration
ranges were deduplicated by **union of source lines**, avoiding overlapping ranges.

| Named endpoint | Project declarations | Source lines in range union | Scope |
|---|---:|---:|---|
| `Hamiltonian.upper_bound_powergrowth` | 27 | 499 | Still assumes `h_slice` |
| `Hamiltonian.mDpH_mem_Lp_gammaBar'` | 4 | 85 | Still assumes a measurable flux and an `Lp` dominator |
| `Theorems.SimplePower.Banach.isCoerciveAt_Aepsi_CLM` | 79 | 2073 | Still assumes operator auxiliary hypotheses, lower bound and quotient divergence |

For coercivity, 1302 of those lines are in `Banach/Operator`, 405 in
`Banach/AbstractLifts`, and 118 in `SimplePower/Coercivity`. Seven generated proof
constants had no source ranges. Summing unique ranges without merging overlaps
would give 585, 85 and 2082 respectively. These are **conditional endpoint closures**,
not complete closures of the paper propositions. Already the unrefactored conditional
CLM closure exceeds a pilot file's limit. This supports stopping that transplantation;
it does not prove that every redesigned complete proof must exceed 1000 lines.

The dependency probe initially failed because runtime `findSysroot` found v4.35
while the script was running v4.30.0-rc2 (`Init.olean: incompatible header`). Pinning
both `PATH` and `LEAN_SYSROOT` to the old installation fixed the probe. It did not
build or modify the sibling or either Mathlib store.

## Growth hierarchy

The task's phrase “simple power growth follows from congestion growth at τ=0”
reverses the paper's Remark `rem:hierarchy` (line 518). The paper asserts
simple power growth ⇒ congestion growth at τ=0. The reverse fails, even allowing
a new growth constant.

For a concrete analytic counterexample take dimension one, α=2, β=1, τ=0 and,
for m>0,

- H(p,m) = (1+1/m)p² − m;
- DpH(p,m) = 2(1+1/m)p;
- J(p,m) = 2(m+1)p for m≥0.

These functions are independent of x, hence periodic. They satisfy the positive-mass
regularity and congestion bounds with C=2: the derivative term is exactly the
first congestion bound term, the remaining term is nonnegative, H(0,m)=−m,
and H(p,m) ≥ p²/4−2(m+1). The flux extends continuously to J(p,0)=2p.
At p=1 the simple derivative bound would require
2(1+1/m) ≤ C′(2+√m), impossible as m→0⁺ for any fixed C′.
This is an analytic counterexample, not a Lean refutation record.

Even the separate monotonicity condition holds: for positive m₁,m₂ its
Lasry–Lions expression equals

(m₁−m₂)² + (m₁+m₂+1)(p₁−p₂)²
+ (m₂p₁−m₁p₂)²/(m₁m₂),

which is nonnegative. This identity is an algebraic explanation, not a claim of
a compiled full counterexample.

The current T1 and T2 challenge signatures have the same β̄ and γ̄, the same
solution predicate when J is `simpleFlux`, and both require `hVPer`.
The older analysis's periodicity mismatch is historical in this checkout.
The compiled full forward bridge gives
`HypothesisPowerGrowth H DpH C α β →
 HypothesisCongestionGrowth H DpH (simpleFlux DpH) (2*C) α β 0`,
including the full `LimitingFlux` requirement. Thus the current T1 statement is a
direct corollary of T2. This implication does not itself prove either existence theorem.

## Measurements and validation

The retained files are 446 lines (`PilotPort.lean`) and 552 lines
(`PilotReprove.lean`), both below 1000. All counts include comments and blank lines.

| Piece and route | Retained lines | Elapsed trial time | Compiled outcome | Errors encountered | Main Mathlib results | Readability |
|---|---:|---|---|---|---|---|
| ADFGU, port | 399, lines 29–427 | Approximately 8 min | Conditional upper bound; complete dominator algebra and flux membership conditional on measurability | `HolderTriple` inference through `betaBar`; norm/absolute-value rewriting; over-simplified zero branch | `Real.young_inequality_of_nonneg`, `MemLp.norm_rpow_div`, `fun_mul`, `mono_exponent`, `mono`, `HolderTriple.ennrealOfReal` | Explicit but long constant bookkeeping; missing inputs visible in names/signatures |
| ADFGU, reprove | 433: lines 26–387 plus shared zero-limit support 422–492 | Approximately 12 min, overlapping helper work | Complete upper bound, native flux membership and actual zero-mass limiting flux; coordinate corollary matches Spec inputs | Derivative instance inference; broad `rpow` rewrites; ENNReal rewrite direction; multiplication exponent inference; elementary simplification | Radial mean-value bound, scaled Young, `aemeasurable_of_tendsto_metrizable_ae`, `HasLineDerivAt.tendsto_slope_zero_right`, native Hölder/power/inclusion APIs, `memLp_pi_iff` | Follows the paper's analytic stages; measurability is a separate explicit lemma |
| Coercivity, port | 16, lines 429–444 | Approximately 2 min, overlapping ADFGU work | Conditional quotient transfer only | None in retained limit proof | `Tendsto.div_atTop`, `atTop_add`, `Filter.tendsto_atTop_mono'` | Short once the real lower bound and growth are supplied |
| Coercivity, reprove | 34, lines 388–421 | Approximately 2 min, overlapping ADFGU work | Superlinear norm bound implies the existing `IsCoerciveOperator` | Repeated-power rewrite required targeting one occurrence | `tendsto_norm_cobounded_atTop`, `tendsto_rpow_atTop`, `eventually_inf_principal` | Explicit threshold proof; no representative or integral scaffolding |

The growth-specific bridge is another 59 lines (493–551) in the direct file;
it reuses the 71 lines of exponent/zero-limit support already counted for ADFGU.
Its separate worker spent approximately 11 minutes including shared setup and the
flux-measurability helper; these times overlap and must not be added as wall time.
The port worker's first completed trial was 18:43:53–18:53:40 UTC (9m47s), followed
by source inspection and read-only review. The direct route began around 18:44 and
its first complete 533-line version passed around 18:56. The final coordinate
corollary and formatting bring it to 552 lines.

The initial Spec builds took roughly 40 s for `Periodic` and 183 s for
`Hamiltonian` under concurrent load. These are shared setup costs, not intrinsic
proof complexity. The resulting files compile without new diagnostics. Existing
repository/module-style warnings and intentional challenge admissions are separate.

The port/direct ADFGU counts are **not a shrinkage ratio**: the direct result
proves more. Likewise 2073 source lines versus a 16-line limit fragment does not
measure a complete coercivity port. The substantive comparison is that a complete
direct ADFGU proof fits comfortably within the cap, while the old named endpoints
still leave inputs to discharge after transplantation.

Final repository gate results are listed in the delegated report. The mutating
`mfg.py check` is run in a disposable checkout: its `refresh` step rewrites the
ledger, notes and book, which the task's allowlist forbids changing here.

## Whole-paper extrapolation

The earlier inventory reports 90,962 declaration lines for the union of T2 and T3,
versus another 46,802 for the separate T1 chain. Those are inherited inventory
measurements, not remeasured whole-paper closures in this pilot. The full forward
growth bridge now supports omitting a separate T1 proof against the current Spec.

A single estimate and two incomplete coercivity trials cannot supply a credible
whole-paper completion time. For planning only, applying illustrative retention
fractions to the inventory's 90,962 lines gives:

| Assumption about how much of the existing T2/T3 closure survives | Lines before new infrastructure/bridges | Minimum 1000-line files |
|---|---:|---:|
| 25% retained through Mathlib replacement and restructuring | 22,741 | 23 |
| 50% retained | 45,481 | 46 |
| No reduction | 90,962 | 91 |

These are arithmetic scenarios, not forecasts; 25% is **not** a measured pilot
reduction. They exclude new native Sobolev/operator interfaces, Euclidean transfer,
Lebesgue coverage, statement review and independent replay, and include some
foundations now already available. Typical files need room for imports and prose,
so the last column is a lower bound. The harder congestion strong-solution argument
and infimal-convolution measurability were not sampled. Their cost could dominate.

The pilot supports restructuring routine analytic estimates and representative
bookkeeping; it provides no basis for extrapolating a minutes-per-line rate or
assuming the entire paper shrinks like this lemma. Measure the next milestone on
the actual `Aε` construction and integrated coercivity estimate before budgeting
the remaining existence proofs.

## Recommendation to the author

**Mix.** Keep the direct ADFGU proof and the full growth bridge. Port reusable
mathematics selectively after inspecting its actual declaration closure, and use
Mathlib's native `Lp`/`MemLp` APIs. Build the Sobolev graph and `Aε` directly on
those spaces; transplant useful pointwise/integral arguments from the sibling,
while avoiding its wholesale representative/CLM assembly chain. This architecture
recommendation for coercivity remains provisional because neither complete route
was measured.

Finish the concrete coercivity proposition as the next proof milestone once the
Sobolev/operator interfaces exist. Of the paper's main existence theorems, prove
**T2 (congestion) first**, obtain **T1 as a corollary** using the compiled τ=0 bridge,
and then tackle **T3**. The pilot settles the hypothesis implication that this order
needed; it does not settle the cost of the remaining congestion proof.
