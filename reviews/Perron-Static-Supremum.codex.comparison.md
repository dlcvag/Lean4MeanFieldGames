# Codex fidelity comparison — Perron-Static-Supremum

## Source premises recorded before opening Lean or challenges

Source read directly: `literature/books/Tran2021/chapter1-HJ.tex`. The worktree has no `literature/` directory. Bibliographic identity: Tran, Hamilton–Jacobi Equations: Theory and Applications (2021). Source convention: finite-dimensional real Euclidean space, real-valued functions; BUC means bounded and uniformly continuous. Definition 1.9 (lines 469–486) uses continuous F on Ω × ℝ × ℝⁿ, open Ω, continuous u, and all x ∈ Ω and all p ∈ D⁺u(x) (respectively D⁻u(x)); solution means both inequalities. Jets use the punctured first-order remainder at the point. The citation-only note search preceded this source reading; the note bodies and all Lean/challenges have not yet been opened.

Theorem 1.30, lines 1506–1533: under strip BUC and uniform coercivity of H, C₀ = sup_x |H(x,0)| and C₁ > 0 bounds the H≤C₀+1 sublevel. For each x define u(x) as the real supremum of values v(x) over all admissible subsolutions with −C₀≤v≤C₀ and Lipschitz constant ≤C₁. The family contains −C₀ and all its values are ≤C₀, so this is a genuine finite supremum, independent of witnesses/representatives. Its value may depend on H,C₀,C₁ at the level of this definition; the solution/uniqueness theorem later identifies it.

## Declarations and binder audit

Read `lean/PDEBase/Spec/HamiltonJacobi/PerronStatic.lean` and the two definition bodies in the specification module. There is no challenge for this definition. Read the note in full and unfolded `PDEBase.Spec.HamiltonJacobi.StaticViscosity`; no other auditor’s comparison was read.

### `perronStaticSupremum`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `H`: `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | ruled (plan.md section 14, setting; proof sketch below) |
| `C₀`: `ℝ` | ruled (plan.md section 14, setting; proof sketch below) |
| `C₁`: `ℝ≥0` | ruled (plan.md section 14, setting; proof sketch below) |
| `x`: `EuclideanSpace ℝ (Fin n)` | source |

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

The body is `sSup ((fun v => v x) '' perronStaticSubsolutions H C₀ C₁)`. This is the pointwise real supremum of the values of every member of the full family, exactly as the formula in Theorem 1.30. It is not the supremum of functions in an unrelated lattice or the value of a selected subsolution. The note accurately specifies that the definition itself has no coercivity, barrier, or nonemptiness hypothesis, and explicitly discloses the real sSup fallback. The family body was also inspected: bounds, global Lipschitz estimate, and the r+H subsolution condition are the only membership conditions. The source parameters are recovered in the theorem; arbitrary parameterization is useful for its explicit-barrier version within plan.md section 14's concrete setting.

Independent characterization check: if the family is nonempty, its evaluation image at every x is nonempty, and every value lies in [−C₀,C₀]. For real sSup, every member value is below u(x), and any upper bound of all those values is an upper bound of u(x). These two order properties uniquely characterize the supremum. Under the source hypotheses −C₀ is a member, proving nonemptiness. Therefore the construction agrees with the source wherever the source defines it. For arbitrary parameters the image can never be unbounded above: the family's upper-bound condition always supplies C₀. The note's general warning about unbounded real sSup is true but that branch is unreachable for this particular family; only emptiness can trigger a fallback here.

## Separate definition verdicts

- Body: PASS. Evaluation image followed by real sSup is exactly the pointwise construction.
- Carrier/type: PASS. For each actual x in ℝⁿ the result is a real number, giving an actual function. The source's family is nonempty and bounded, so ℝ rather than extended reals suffices on the source domain of use.
- Well-defined independently of representatives: PASS. The family contains actual functions, not a.e. equivalence classes; pointwise evaluation is well defined. No selection of representatives or maximizers occurs.
- Characterizes the intended object: PASS on the source hypotheses; the order characterization above establishes equality with the mathematical supremum. Outside those hypotheses the note correctly describes a totalized definition rather than claiming a PDE solution or a genuine empty real supremum.
- Arbitrary-choice/junk dependence: PASS with the explicit qualification in the note. No `Classical.choose` appears in the body. If the family is empty the value is the conventional real sSup empty value 0; this is documented and excluded by the Perron theorem's assumptions, not used to prove existence.

## Nonvacuity, edge cases and dependence

For H(x,p)=‖p‖²,C₀=0, any C₁≥0 gives family {0} and u=0. With C₀=1 the family contains 0 and negative constants; any positive maximum candidate would be rejected by the discounted equation, while the definition itself makes no theorem claim about that. For C₀=−1 the family is empty and u=0, which is not a member of the empty interval [1,−1]; the note expressly warns of this case. The function is determined by n,H,C₀,C₁, and the evaluation point x; it is independent of arbitrary witnesses used later to prove admissibility or attain local maxima. In dimension zero evaluation and the set supremum remain ordinary real operations. There is no `fderiv`, integral, or division. No unconditional claim of solvability is hidden in the definition.

## Mechanical checks, readability and audit scope

`python3 tools/mfg.py coherence` was run read-only, without `--write`. It returned 35 pre-existing coherence problems (book/note mismatches outside this requested set and a stale ledger) and five unrelated open-task warnings. It printed no no-argument-Prop/disguised-theorem warning for these targets. This is a report of the command's available export-based check, not a claim of a fresh build or kernel replay. Direct inspection of the statement dependencies also found no fixed proposition assumed as a substitute for a theorem: the viscosity predicates have actual domain/operator/function parameters, and the coercivity bundle, where used, has the three explicit analytic fields listed above.

Readability: the public setting is real finite-dimensional Euclidean space, the hypotheses have standard mathematical meanings, and the results serve the registered Tran chapter and its Perron/comparison arguments. No irrelevant algebraic carrier or typeclass assumption has been added. The known scalar-duality, vector-valued-target and L¹ weak-compactness traps are absent: these targets involve neither a dual-space identification nor a weakly convergent L¹ subsequence, and their output is real-valued. Support/density issues are absent except for the explicitly checked smooth-test cutoff argument in the test-equivalence item. Empty local jet sets are the standard viscosity convention and do not license replacing a derivative by zero. No claim of successful compilation, recorded audit, or approval is made by this textual fidelity review.

The source citations were checked against the author's local TeX, identified by `paper_registry/Tran2021.toml` and its bibliography key `tranHamiltonJacobiEquationsTheory2021`. The misprint list `paper_registry/misprints/Tran2021.md` was read, without opening any other comparison. None of its statement corrections changes this target; the supremum item's separately reported proof typo is explicitly distinguished from the registered corrections. Only the requested comparison files were edited.

Form validation: the required read-only `audit-form` command from `tools/mfg.py` accepted this comparison's verdict line and binder tables.

Verdict: PASS — the definition and its disclosed totalization agree with Lean, and the source's nonempty bounded family makes it a genuine supremum in the intended application.
