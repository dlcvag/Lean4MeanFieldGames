# Codex fidelity comparison — Static-Viscosity-Solution-Consistency

## Source premises recorded before opening Lean or challenges

Source read directly: `literature/books/Tran2021/chapter1-HJ.tex`. The worktree has no `literature/` directory. Bibliographic identity: Tran, Hamilton–Jacobi Equations: Theory and Applications (2021). Source convention: finite-dimensional real Euclidean space, real-valued functions; BUC means bounded and uniformly continuous. Definition 1.9 (lines 469–486) uses continuous F on Ω × ℝ × ℝⁿ, open Ω, continuous u, and all x ∈ Ω and all p ∈ D⁺u(x) (respectively D⁻u(x)); solution means both inequalities. Jets use the punctured first-order remainder at the point. The citation-only note search preceded this source reading; the note bodies and all Lean/challenges have not yet been opened.

Exercise 1.4(a), lines 570–574: every viscosity solution u of the general continuous-F equation satisfies F(y,u(y),Du(y))=0 at every y ∈ Ω where u is differentiable. Definition 1.9 and Proposition 1.10(c) separately give ≤0 for subsolutions and ≥0 for supersolutions. No global differentiability or Lipschitz assumption is made.

## Declarations and binder audit

Read `lean/PDEBase/HamiltonJacobi/StaticViscosity.lean` and `Challenges/PDEBase/HamiltonJacobi/StaticViscosity.lean`. Each requested theorem signature agrees with its challenge after whitespace normalization. Read the note in full and unfolded `PDEBase.Spec.HamiltonJacobi.StaticViscosity`; no other auditor’s comparison was read.

### `staticViscositySubsolution_le_zero_of_differentiableAt`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `Ω`: `Set (EuclideanSpace ℝ (Fin n))` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `F`: `EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `u`: `EuclideanSpace ℝ (Fin n) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `hsub`: `IsStaticViscositySubsolution Ω F u` | source |
| `x`: `EuclideanSpace ℝ (Fin n)` | source |
| `hx`: `x ∈ Ω` | source |
| `hd`: `DifferentiableAt ℝ u x` | source |

### `staticViscositySupersolution_nonneg_of_differentiableAt`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `Ω`: `Set (EuclideanSpace ℝ (Fin n))` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `F`: `EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `u`: `EuclideanSpace ℝ (Fin n) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `hsup`: `IsStaticViscositySupersolution Ω F u` | source |
| `x`: `EuclideanSpace ℝ (Fin n)` | source |
| `hx`: `x ∈ Ω` | source |
| `hd`: `DifferentiableAt ℝ u x` | source |

### `staticViscositySolution_eq_zero_of_differentiableAt`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `Ω`: `Set (EuclideanSpace ℝ (Fin n))` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `F`: `EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `u`: `EuclideanSpace ℝ (Fin n) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| `hsol`: `IsStaticViscositySolution Ω F u` | source |
| `x`: `EuclideanSpace ℝ (Fin n)` | source |
| `hx`: `x ∈ Ω` | source |
| `hd`: `DifferentiableAt ℝ u x` | source |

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

## Source → note → Lean

Exercise 1.4(a) is exactly the solution conclusion; Definition 1.9 gives the two one-sided refinements. The note explicitly states the generalized arbitrary Ω and ambient differentiability at x. This matches the current Lean hypotheses, including membership `hx` and actual `DifferentiableAt ℝ u x`. It does not replace differentiability by the existence of the totalized gradient. The current relative-jet predicates differ from the pre-R13 ambient predicates on non-open Ω; that does not invalidate this implication.

Independent proof of the R13 generalization: differentiability implies the first-order remainder is o(‖h‖), so the ambient gradient belongs to both ambient jets. Restricting the eventual remainder inequality to y∈Ω places that same gradient in both relative jets, even at a boundary or isolated point. Apply the respective viscosity inequality. Neither continuity of F, global continuity of u, nor openness of Ω is needed. The Lean proof uses `.le_zero` and `.nonneg`, precisely the ambient-to-relative inclusion bridges. At an isolated point all relative momenta may be tested; the proof does not incorrectly claim that the relative jets there are singletons. Thus the note's argument by membership remains sound after R13.

## Constants, nonvacuity and junk values

There are no constants or chosen witnesses in the conclusions. On Ω=ℝ in dimension one, u(x)=−|x| with F(x,r,p)=p²−1 is a viscosity solution and is differentiable at every nonzero x. At 0 its upper jets lie in [−1,1] and its lower jet is empty; the theorem deliberately gives no derivative conclusion there. The simpler example Ω={0}, F=0, u=0 verifies that the generalized assumptions can be satisfied on a non-open set. Differentiability blocks the `fderiv`/gradient zero fallback. No integral, supremum or division is present. The three targets test the actual PDE at the specified point; they do not assume the desired equality in another form.

## Mechanical checks, readability and audit scope

`python3 tools/mfg.py coherence` was run read-only, without `--write`. It returned 35 pre-existing coherence problems (book/note mismatches outside this requested set and a stale ledger) and five unrelated open-task warnings. It printed no no-argument-Prop/disguised-theorem warning for these targets. This is a report of the command's available export-based check, not a claim of a fresh build or kernel replay. Direct inspection of the statement dependencies also found no fixed proposition assumed as a substitute for a theorem: the viscosity predicates have actual domain/operator/function parameters, and the coercivity bundle, where used, has the three explicit analytic fields listed above.

Readability: the public setting is real finite-dimensional Euclidean space, the hypotheses have standard mathematical meanings, and the results serve the registered Tran chapter and its Perron/comparison arguments. No irrelevant algebraic carrier or typeclass assumption has been added. The known scalar-duality, vector-valued-target and L¹ weak-compactness traps are absent: these targets involve neither a dual-space identification nor a weakly convergent L¹ subsequence, and their output is real-valued. Support/density issues are absent except for the explicitly checked smooth-test cutoff argument in the test-equivalence item. Empty local jet sets are the standard viscosity convention and do not license replacing a derivative by zero. No claim of successful compilation, recorded audit, or approval is made by this textual fidelity review.

The source citations were checked against the author's local TeX, identified by `paper_registry/Tran2021.toml` and its bibliography key `tranHamiltonJacobiEquationsTheory2021`. The misprint list `paper_registry/misprints/Tran2021.md` was read, without opening any other comparison. None of its statement corrections changes this target; the supremum item's separately reported proof typo is explicitly distinguished from the registered corrections. Only the requested comparison files were edited.

Form validation: the required read-only `audit-form` command from `tools/mfg.py` accepted this comparison's verdict line and binder tables.

Verdict: PASS — the differentiability consistency claims remain correct and accurately stated with the R13 relative-differential convention.
