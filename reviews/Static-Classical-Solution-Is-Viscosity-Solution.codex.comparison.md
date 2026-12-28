# Codex fidelity comparison — Static-Classical-Solution-Is-Viscosity-Solution

## Source premises recorded before opening Lean or challenges

Source read directly: `literature/books/Tran2021/chapter1-HJ.tex`. The worktree has no `literature/` directory. Bibliographic identity: Tran, Hamilton–Jacobi Equations: Theory and Applications (2021). Source convention: finite-dimensional real Euclidean space, real-valued functions; BUC means bounded and uniformly continuous. Definition 1.9 (lines 469–486) uses continuous F on Ω × ℝ × ℝⁿ, open Ω, continuous u, and all x ∈ Ω and all p ∈ D⁺u(x) (respectively D⁻u(x)); solution means both inequalities. Jets use the punctured first-order remainder at the point. The citation-only note search preceded this source reading; the note bodies and all Lean/challenges have not yet been opened.

Definition 1.9 and Proposition 1.10(c), lines 469–498, imply: every C¹ function u on open Ω satisfying F(x,u(x),Du(x)) ≤ 0, ≥ 0, or = 0 for all x ∈ Ω is respectively a viscosity subsolution, supersolution, or solution. This direction is an immediate consequence, not the printed Exercise 1.4(b), which states the converse. At each differentiability point the two jets are the singleton {Du(x)}.

## Declarations and binder audit

Read `lean/PDEBase/HamiltonJacobi/StaticViscosity.lean` and `Challenges/PDEBase/HamiltonJacobi/StaticViscosity.lean`. Each requested theorem signature agrees with its challenge after whitespace normalization. Read the note in full and unfolded `PDEBase.Spec.HamiltonJacobi.StaticViscosity`; no other auditor’s comparison was read.

### `isStaticViscositySubsolution_of_contDiffOn`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `Ω`: `Set (EuclideanSpace ℝ (Fin n))` | source |
| `hΩ`: `IsOpen Ω` | source |
| `F`: `EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `u`: `EuclideanSpace ℝ (Fin n) → ℝ` | source |
| `hu`: `ContDiffOn ℝ 1 u Ω` | source |
| `hpde`: `∀ x ∈ Ω, F x (u x) (gradient u x) ≤ 0` | source |

### `isStaticViscositySupersolution_of_contDiffOn`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `Ω`: `Set (EuclideanSpace ℝ (Fin n))` | source |
| `hΩ`: `IsOpen Ω` | source |
| `F`: `EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `u`: `EuclideanSpace ℝ (Fin n) → ℝ` | source |
| `hu`: `ContDiffOn ℝ 1 u Ω` | source |
| `hpde`: `∀ x ∈ Ω, 0 ≤ F x (u x) (gradient u x)` | source |

### `isStaticViscositySolution_of_contDiffOn`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `Ω`: `Set (EuclideanSpace ℝ (Fin n))` | source |
| `hΩ`: `IsOpen Ω` | source |
| `F`: `EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `u`: `EuclideanSpace ℝ (Fin n) → ℝ` | source |
| `hu`: `ContDiffOn ℝ 1 u Ω` | source |
| `hpde`: `∀ x ∈ Ω, F x (u x) (gradient u x) = 0` | source |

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
| hpde.x: every Euclidean point (each of the three targets) | source |
| hpde: membership x ∈ Ω (each target) | source |

## Source → note → Lean

The note correctly identifies this as the classical-to-viscosity consequence of Definition 1.9 and Proposition 1.10(c), not as the direction printed in Exercise 1.4(b). Each of the three Lean targets has exactly the open-domain C¹ assumption and the matching pointwise inequality/equality. The signs are correct; the solution target combines both one-sided conclusions. Ambient gradients are legitimate at every tested point because Ω is open and `ContDiffOn ℝ 1 u Ω` gives `DifferentiableAt ℝ u x` there. The spec tests relative jets; on this open Ω these equal ambient jets, as the proofs explicitly establish through the R13 bridge.

Independent justification of the relaxed F hypothesis (R13 part 2): differentiability makes both ambient jets the singleton {∇u(x)}. Thus any tested p equals ∇u(x), and the assumed inequality applies directly. No limiting evaluation of F occurs, so its continuity is unnecessary. This also explains why the theorem requires C¹ only on Ω and permits arbitrary values outside Ω. The source's continuous u requirement is automatic here. The Euclidean carrier is the source's; there is no Banach-space generalization hidden in the target.

## Constants, nonvacuity and junk values

There are no existential constants or witnesses. For a nontrivial example take Ω=ℝⁿ, u(x)=‖x‖²/2 and F(x,r,p)=‖p‖²−‖x‖²: the equality holds, hence both inequalities do. Also F=0,u=0 works in dimension zero. An empty Ω gives a correctly empty local obligation. No derivative is evaluated at a point without differentiability. The conclusion concerns all jets and all points, not a selected smooth test or a presupposed solution. No integrals, real suprema or division enter the statement.

## Mechanical checks, readability and audit scope

`python3 tools/mfg.py coherence` was run read-only, without `--write`. It returned 35 pre-existing coherence problems (book/note mismatches outside this requested set and a stale ledger) and five unrelated open-task warnings. It printed no no-argument-Prop/disguised-theorem warning for these targets. This is a report of the command's available export-based check, not a claim of a fresh build or kernel replay. Direct inspection of the statement dependencies also found no fixed proposition assumed as a substitute for a theorem: the viscosity predicates have actual domain/operator/function parameters, and the coercivity bundle, where used, has the three explicit analytic fields listed above.

Readability: the public setting is real finite-dimensional Euclidean space, the hypotheses have standard mathematical meanings, and the results serve the registered Tran chapter and its Perron/comparison arguments. No irrelevant algebraic carrier or typeclass assumption has been added. The known scalar-duality, vector-valued-target and L¹ weak-compactness traps are absent: these targets involve neither a dual-space identification nor a weakly convergent L¹ subsequence, and their output is real-valued. Support/density issues are absent except for the explicitly checked smooth-test cutoff argument in the test-equivalence item. Empty local jet sets are the standard viscosity convention and do not license replacing a derivative by zero. No claim of successful compilation, recorded audit, or approval is made by this textual fidelity review.

The source citations were checked against the author's local TeX, identified by `paper_registry/Tran2021.toml` and its bibliography key `tranHamiltonJacobiEquationsTheory2021`. The misprint list `paper_registry/misprints/Tran2021.md` was read, without opening any other comparison. None of its statement corrections changes this target; the supremum item's separately reported proof typo is explicitly distinguished from the registered corrections. Only the requested comparison files were edited.

Form validation: the required read-only `audit-form` command from `tools/mfg.py` accepted this comparison's verdict line and binder tables.

Verdict: PASS — all three implications faithfully express the cited elementary consequence, with the unnecessary continuity of F omitted as permitted by R13.
