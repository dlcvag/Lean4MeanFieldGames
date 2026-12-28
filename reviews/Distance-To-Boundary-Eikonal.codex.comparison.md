# Codex fidelity comparison — Distance-To-Boundary-Eikonal

## Source premises recorded before opening Lean or challenges

Source read directly: `literature/books/Tran2021/chapter1-HJ.tex`. The worktree has no `literature/` directory. Bibliographic identity: Tran, Hamilton–Jacobi Equations: Theory and Applications (2021). Source convention: finite-dimensional real Euclidean space, real-valued functions; BUC means bounded and uniformly continuous. Definition 1.9 (lines 469–486) uses continuous F on Ω × ℝ × ℝⁿ, open Ω, continuous u, and all x ∈ Ω and all p ∈ D⁺u(x) (respectively D⁻u(x)); solution means both inequalities. Jets use the punctured first-order remainder at the point. The citation-only note search preceded this source reading; the note bodies and all Lean/challenges have not yet been opened.

Exercise “Exercise Eikonal”, lines 601–611: for every bounded domain U with smooth boundary, the distance to ∂U on its closure is Lipschitz, solves |Du| = 1 in U, and is zero on ∂U. There is no convexity assumption and no assumed differentiability of the distance. The natural Lipschitz constant is 1. The later exercise at 1024 asks uniqueness separately; that is not this existence target.

## Declarations and binder audit

Read `lean/PDEBase/HamiltonJacobi/EikonalDistance.lean` and `Challenges/PDEBase/HamiltonJacobi/EikonalDistance.lean`. Each requested theorem signature agrees with its challenge after whitespace normalization. Read the note in full and unfolded `PDEBase.Spec.HamiltonJacobi.StaticViscosity`; no other auditor’s comparison was read.

### `infDist_frontier_isStaticViscositySolution_eikonal`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `U`: `Set (EuclideanSpace ℝ (Fin n))` | ruled (plan.md section 14, setting; proof sketch below) |
| `hU_open`: `IsOpen U` | source |
| `hfr_ne`: `(frontier U).Nonempty` | ruled (plan.md section 14, setting; proof sketch below) |

### `infDist_frontier_isStaticViscositySolution_eikonal_of_isBounded`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `hn`: `0 < n` | standing |
| `U`: `Set (EuclideanSpace ℝ (Fin n))` | ruled (plan.md section 14, setting; proof sketch below) |
| `hU_open`: `IsOpen U` | source |
| `hU_bdd`: `Bornology.IsBounded U` | source |
| `hU_ne`: `U.Nonempty` | source |

### Unfolded predicates and internal quantifiers

The following rows expand project-defined predicates; a predicate is not being treated as an opaque bundle. They apply wherever that predicate occurs above, including conclusions and the Perron family. `IsStaticViscositySolution` has exactly the two conjuncts below and no regularity field. The typeclass instances of finite-dimensional real Euclidean space are fixed by the type, not further mathematical assumptions.

| Binder or hypothesis | Classification |
|---|---|
| Euclidean carrier `EuclideanSpace ℝ (Fin n)` and its norm/inner product/topology instances | standing |
| Generic carrier/typeclass parameters of the jet definitions, instantiated with that Euclidean space | typing |
| Subsolution predicate / solution first conjunct: the universal upper-jet inequality | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| Subsolution test binder x: every spatial point | source |
| Subsolution test hypothesis x ∈ Ω | source |
| Subsolution test binder p: every momentum | source |
| Subsolution test hypothesis p ∈ frechetSuperdiffWithin Ω u x | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| Supersolution predicate / solution second conjunct, when used: the universal lower-jet inequality | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| Supersolution test binder x, when used: every spatial point | source |
| Supersolution test hypothesis x ∈ Ω, when used | source |
| Supersolution test binder p, when used: every momentum | source |
| Supersolution test hypothesis p ∈ frechetSubdiffWithin Ω u x, when used | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| Relative jet: real `ε`, universally quantified | source |
| Relative jet: hypothesis `0 < ε` | source |
| Relative jet: `y` eventually in `𝓝[Ω] x`, with first-order upper or lower remainder bounded by `ε * ‖y-x‖` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| Continuity kept outside the sub/super/solution predicates | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13, part 2) |

The rows for universal properties retain their inner quantifiers as printed: a spatial or momentum bound is uniform over every listed x,y,p,q; a pointwise bound on a family is at every x in Ω, with its bound allowed to depend on x. No such quantified property is replaced by a single selected point or member.

### Nested binders in hypotheses and conclusions

Repeated rows below apply to each named occurrence across this note’s declarations. The project-predicate quantifiers were expanded separately above.

| Binder or hypothesis | Classification |
|---|---|
| Boundary conclusion x: every Euclidean point | source |
| Boundary conclusion membership x ∈ frontier U | source |
| Lipschitz conclusion x: every Euclidean point | source |
| Lipschitz conclusion y: every Euclidean point | source |

## Source → note → Lean

The exercise includes Lipschitz continuity, the interior equation, and the boundary value; all three are actual conclusions in both targets. The note discloses the stronger arbitrary-open-set version, removes connectedness and smoothness, and does not claim the later uniqueness exercise. The bounded corollary's Lean result does not separately conjoin frontier nonemptiness; its proof establishes it from the assumptions, so the note's preliminary assertion is justified. `hn : 0 < n` restores the source's usual positive dimension convention for that corollary. No positive dimension is silently required in the first target: in dimension zero its frontier-nonempty hypothesis is impossible, appropriately excluding that degenerate case.

Independent proof sketch for the generalization (plan.md section 14, concrete Euclidean geometry): distance to a nonempty set is 1-Lipschitz. At an interior point x a closed nonempty frontier has a nearest point y, and d(x)>0. For a lower jet p use z=x+t(y−x): d(z)≤(1−t)d(x). The lower-jet inequality gives ⟨p,y−x⟩≤−d(x) after division by positive t and passage to the limit. Cauchy–Schwarz yields ‖p‖≥1. Upper jets of a 1-Lipschitz function have norm ≤1 (use displacement −tp and the lower Lipschitz estimate). Openness permits these displacements and identifies relative and ambient jets. Smoothness, boundedness, and connectedness play no role here. In positive dimension boundedness makes U proper; connectedness of the ambient space and nonemptiness then ensure nonempty frontier. This proves the broader setting, rather than merely assuming it is harmless.

## Constants, nonvacuity and junk values

The conclusion's Lipschitz constant is exactly 1, independent of n and U. The distance is canonical, not a chosen nearest-point function; the nearest point is only a proof witness. Take U=(−1,1) in dimension one: d(x)=1−|x| inside, the boundary values are zero, the upper jets at 0 are [−1,1] and the lower jets there are empty. All hypotheses hold. `infDist` would be zero for an empty frontier, but the first target excludes that and the second proves it cannot occur. In dimension zero with U the whole singleton, the distance fallback 0 would violate the supersolution inequality −1≥0; `hn` prevents that counterexample. The divisions in the inspected proof use t>0 and ‖y−x‖>0. No derivative of d is used in the statement, so no nondifferentiability fallback is exploited.

## Mechanical checks, readability and audit scope

`python3 tools/mfg.py coherence` was run read-only, without `--write`. It returned 35 pre-existing coherence problems (book/note mismatches outside this requested set and a stale ledger) and five unrelated open-task warnings. It printed no no-argument-Prop/disguised-theorem warning for these targets. This is a report of the command's available export-based check, not a claim of a fresh build or kernel replay. Direct inspection of the statement dependencies also found no fixed proposition assumed as a substitute for a theorem: the viscosity predicates have actual domain/operator/function parameters, and the coercivity bundle, where used, has the three explicit analytic fields listed above.

Readability: the public setting is real finite-dimensional Euclidean space, the hypotheses have standard mathematical meanings, and the results serve the registered Tran chapter and its Perron/comparison arguments. No irrelevant algebraic carrier or typeclass assumption has been added. The known scalar-duality, vector-valued-target and L¹ weak-compactness traps are absent: these targets involve neither a dual-space identification nor a weakly convergent L¹ subsequence, and their output is real-valued. Support/density issues are absent except for the explicitly checked smooth-test cutoff argument in the test-equivalence item. Empty local jet sets are the standard viscosity convention and do not license replacing a derivative by zero. No claim of successful compilation, recorded audit, or approval is made by this textual fidelity review.

The source citations were checked against the author's local TeX, identified by `paper_registry/Tran2021.toml` and its bibliography key `tranHamiltonJacobiEquationsTheory2021`. The misprint list `paper_registry/misprints/Tran2021.md` was read, without opening any other comparison. None of its statement corrections changes this target; the supremum item's separately reported proof typo is explicitly distinguished from the registered corrections. Only the requested comparison files were edited.

Form validation: the required read-only `audit-form` command from `tools/mfg.py` accepted this comparison's verdict line and binder tables.

Verdict: PASS — the source exercise is covered, and the stated Euclidean generalization has the geometric proof above; the note matches both targets.
