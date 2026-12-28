# Codex fidelity comparison — Perron-Static-Subsolutions

## Source premises recorded before opening Lean or challenges

Source read directly: `literature/books/Tran2021/chapter1-HJ.tex`. The worktree has no `literature/` directory. Bibliographic identity: Tran, Hamilton–Jacobi Equations: Theory and Applications (2021). Source convention: finite-dimensional real Euclidean space, real-valued functions; BUC means bounded and uniformly continuous. Definition 1.9 (lines 469–486) uses continuous F on Ω × ℝ × ℝⁿ, open Ω, continuous u, and all x ∈ Ω and all p ∈ D⁺u(x) (respectively D⁻u(x)); solution means both inequalities. Jets use the punctured first-order remainder at the point. The citation-only note search preceded this source reading; the note bodies and all Lean/challenges have not yet been opened.

Theorem 1.30, lines 1506–1527: under strip BUC and uniform coercivity of H, define C₀ = sup_x |H(x,0)| and select C₁ > 0 bounding |p| whenever H(x,p) ≤ C₀+1. The admissible family consists of all real functions v on ℝⁿ with −C₀ ≤ v ≤ C₀, Lipschitz constant ≤ C₁, and the viscosity subsolution property for v+H(x,Dv)=0. It is a set of actual continuous functions, not equivalence classes or a chosen subfamily. The constant −C₀ belongs to it.

## Declarations and binder audit

Read `lean/PDEBase/Spec/HamiltonJacobi/PerronStatic.lean` and the two definition bodies in the specification module. There is no challenge for this definition. Read the note in full and unfolded `PDEBase.Spec.HamiltonJacobi.StaticViscosity`; no other auditor’s comparison was read.

### `perronStaticSubsolutions`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `H`: `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | ruled (plan.md section 14, setting; proof sketch below) |
| `C₀`: `ℝ` | ruled (plan.md section 14, setting; proof sketch below) |
| `C₁`: `ℝ≥0` | ruled (plan.md section 14, setting; proof sketch below) |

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

| Binder or hypothesis | Classification |
|---|---|
| Perron-family candidate `v : ℝⁿ → ℝ`, all actual functions | source |
| Perron-family bound: every x, `−C₀ ≤ v x` | source |
| Perron-family bound: every x, `v x ≤ C₀` | source |
| Perron-family Lipschitz condition: every x,y, `dist (v x) (v y) ≤ C₁ * dist x y` | source |
| Perron-family subsolution condition for `r + H x p`, expanded above | source |
| Supremum evaluation point x, when used | source |
| Image/supremum binder v with membership in the full Perron family, when used | source |

The rows for universal properties retain their inner quantifiers as printed: a spatial or momentum bound is uniform over every listed x,y,p,q; a pointwise bound on a family is at every x in Ω, with its bound allowed to depend on x. No such quantified property is replaced by a single selected point or member.

### Nested binders in hypotheses and conclusions

Repeated rows below apply to each named occurrence across this note’s declarations. The project-predicate quantifiers were expanded separately above.

| Binder or hypothesis | Classification |
|---|---|
| Family bound x: every spatial point | source |
| Family Lipschitz x: every spatial point | source |
| Family Lipschitz y: every spatial point | source |
| Evaluation-image membership v ∈ perronStaticSubsolutions (when supremum is used) | source |

## Source → note → Lean

Unfolding the body gives exactly the set of v with the pointwise two-sided bound, `LipschitzWith C₁ v`, and the subsolution condition for r+H(x,p) on univ. It contains all such v; there is no extra differentiability, chosen index set, proof of solvability, or hidden fixed proposition. The note explains that H,C₀,C₁ are unrestricted parameters here, whereas the theorem imposes the source's coercivity and barrier conditions. This parameterization remains in the source's concrete Euclidean setting and is the reusable definition used by Perron's theorem (plan.md section 14). For every parameter choice the body is a well-defined predicate; it is not required to be inhabited at the definition stage.

The source's gradient-norm constraint is read in its standard W¹,∞/Lipschitz sense. The canonical continuous representative of a W¹,∞ function on ℝⁿ with weak gradient norm ≤C₁ is C₁-Lipschitz, and a C₁-Lipschitz function has that weak/a.e. gradient bound. One can justify the converse by mollifying, integrating the bounded smooth gradients on line segments, and taking the locally uniform limit. A mere a.e. classical derivative bound on an arbitrary continuous function would not imply Lipschitz regularity (singular continuous functions warn against that reading), but that is not the Sobolev constraint used in this Perron construction. No equivalence-class representative is selected in Lean: its carrier is actual functions. `LipschitzWith` supplies continuity as the note says. Relative jets on univ are ambient jets.

## Separate definition verdicts

- Body: PASS. Exactly the conjunction of the source family's three restrictions, without an omitted or extra field.
- Carrier/type: PASS. A set of real-valued functions on finite-dimensional Euclidean space; `NNReal` implements a finite nonnegative Lipschitz bound, and the parameterized extension beyond the source's chosen constants is explicitly disclosed.
- Well-defined independently of representatives: PASS. There is no quotient carrier. Equal functions have equal membership. In the source Sobolev interpretation, continuous representatives are unique, and the continuous/Lipschitz representative is the intended one.
- Characterizes the intended object: PASS. Membership is an iff by unfolding, not merely one implication or a selected subclass. Given source H,C₀,C₁, it is precisely the admissible family.
- Arbitrary-choice/junk dependence: PASS. The body contains no `Classical.choose`, sSup, infimum, gradient fallback, or integral. An empty family for bad parameters is an ordinary empty set, not a substitute function.

## Nonvacuity and parameter dependence

For |H(x,0)|≤C₀, evaluation at x=0 gives C₀≥0, and v=−C₀ satisfies all three conditions for every C₁≥0. With H=‖p‖²,C₀=0 the family is {0}; with C₀=1 it contains every constant in [−1,0] and excludes the constant 1 because 1+H(x,0)>0. Thus it is neither always empty, always singleton, nor the universal set. C₀<0 makes the interval conditions incompatible on nonempty ℝⁿ, including n=0, as the note states. There is no output witness; the set depends only on H,C₀,C₁,n. The Lipschitz constraint is global and uniform over x,y.

## Mechanical checks, readability and audit scope

`python3 tools/mfg.py coherence` was run read-only, without `--write`. It returned 35 pre-existing coherence problems (book/note mismatches outside this requested set and a stale ledger) and five unrelated open-task warnings. It printed no no-argument-Prop/disguised-theorem warning for these targets. This is a report of the command's available export-based check, not a claim of a fresh build or kernel replay. Direct inspection of the statement dependencies also found no fixed proposition assumed as a substitute for a theorem: the viscosity predicates have actual domain/operator/function parameters, and the coercivity bundle, where used, has the three explicit analytic fields listed above.

Readability: the public setting is real finite-dimensional Euclidean space, the hypotheses have standard mathematical meanings, and the results serve the registered Tran chapter and its Perron/comparison arguments. No irrelevant algebraic carrier or typeclass assumption has been added. The known scalar-duality, vector-valued-target and L¹ weak-compactness traps are absent: these targets involve neither a dual-space identification nor a weakly convergent L¹ subsequence, and their output is real-valued. Support/density issues are absent except for the explicitly checked smooth-test cutoff argument in the test-equivalence item. Empty local jet sets are the standard viscosity convention and do not license replacing a derivative by zero. No claim of successful compilation, recorded audit, or approval is made by this textual fidelity review.

The source citations were checked against the author's local TeX, identified by `paper_registry/Tran2021.toml` and its bibliography key `tranHamiltonJacobiEquationsTheory2021`. The misprint list `paper_registry/misprints/Tran2021.md` was read, without opening any other comparison. None of its statement corrections changes this target; the supremum item's separately reported proof typo is explicitly distinguished from the registered corrections. Only the requested comparison files were edited.

Form validation: the required read-only `audit-form` command from `tools/mfg.py` accepted this comparison's verdict line and binder tables.

Verdict: PASS — the definition exactly characterizes the source's admissible family at the source parameters, with its unrestricted parameterization and behavior clearly documented.
