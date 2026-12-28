# Codex fidelity comparison — Perron-Static-Viscosity-Solution

## Source premises recorded before opening Lean or challenges

Source read directly: `literature/books/Tran2021/chapter1-HJ.tex`. The worktree has no `literature/` directory. Bibliographic identity: Tran, Hamilton–Jacobi Equations: Theory and Applications (2021). Source convention: finite-dimensional real Euclidean space, real-valued functions; BUC means bounded and uniformly continuous. Definition 1.9 (lines 469–486) uses continuous F on Ω × ℝ × ℝⁿ, open Ω, continuous u, and all x ∈ Ω and all p ∈ D⁺u(x) (respectively D⁻u(x)); solution means both inequalities. Jets use the punctured first-order remainder at the point. The citation-only note search preceded this source reading; the note bodies and all Lean/challenges have not yet been opened.

Theorem 1.30, lines 1506–1579: H is BUC on every strip ℝⁿ × B(0,R), R > 0, and uniformly coercive: for every level M there is a radius beyond which H(x,p) > M for every x. C₀ is sup_x |H(x,0)|; choose C₁ > 0 so that H(x,p) ≤ C₀+1 implies |p| ≤ C₁ for every x,p. Take the pointwise supremum over every viscosity subsolution v of v+H(x,Dv)=0 satisfying −C₀ ≤ v ≤ C₀ and Lipschitz constant ≤ C₁. The supremum is a Lipschitz solution. Neither its continuity nor its supersolution property is assumed. The constants depend on H, uniformly in x and over the family.

## Declarations and binder audit

Read `lean/PDEBase/HamiltonJacobi/PerronStatic.lean` and `Challenges/PDEBase/HamiltonJacobi/PerronStatic.lean`. Each requested theorem signature agrees with its challenge after whitespace normalization. Read the note in full and unfolded `PDEBase.Spec.HamiltonJacobi.StaticViscosity`; no other auditor’s comparison was read.

### `perronStaticSupremum_isStaticViscositySolution`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `H`: `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | source |
| `hH`: `IsCoerciveStaticHamiltonian H` | source |
| `C₀`: `ℝ` | ruled (plan.md section 14, setting; proof sketch below) |
| `hC₀`: `∀ x : EuclideanSpace ℝ (Fin n), ∣H x 0∣ ≤ C₀` | ruled (plan.md section 14, setting; proof sketch below) |
| `C₁`: `ℝ≥0` | ruled (plan.md section 14, setting; proof sketch below) |
| `hC₁`: `∀ x p, H x p ≤ C₀ + 1 → ‖p‖ ≤ (C₁ : ℝ)` | ruled (plan.md section 14, setting; proof sketch below) |

### `exists_lipschitz_staticViscositySolution_perron`

| Binder or hypothesis | Classification |
|---|---|
| `n`: `ℕ` | standing |
| `H`: `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | source |
| `hH`: `IsCoerciveStaticHamiltonian H` | source |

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

All three fields of `IsCoerciveStaticHamiltonian H` were inspected, rather than inferred from the structure name:

| Binder or hypothesis | Classification |
|---|---|
| `bdd_ball`: bounded image of H on the entire spatial strip | source |
| `bdd_ball.R`: every real radius | source |
| `bdd_ball`: hypothesis `R > 0` | source |
| `uc_ball`: uniform continuity of H on the entire spatial strip | source |
| `uc_ball.R`: every real radius | source |
| `uc_ball`: hypothesis `R > 0` | source |
| `coercive`: `Tendsto (fun p => ⨅ x, H x p) cobounded atTop` | source |
| `coercive.p`: all momenta outside a sufficiently large bounded set | source |
| `coercive.x`: all spatial points in the infimum | source |
| Coercivity level M: every real level, with a radius allowed to depend on H and M | source |

The infimum is genuine: for fixed p use `bdd_ball (‖p‖+1)` to obtain a lower bound for all H(x,p), and use x=0 for nonemptiness. Cobounded convergence in Euclidean space means precisely uniform escape to +∞ with momentum norm. In dimension zero the cobounded filter is bottom; this causes no false PDE conclusion because momentum space is a singleton, every function on space is constant, and the static equation is algebraic.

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
| Sublevel condition x: every spatial point | source |
| Sublevel condition p: every momentum | source |
| Sublevel premise H(x,p) ≤ threshold C₀+1 (Perron) or C₀ (Lipschitz) | ruled (plan.md section 14, setting; proof sketch below) |
| Existential conclusion C₁: finite nonnegative uniform radius | ruled (plan.md section 14, setting; proof sketch below) |
| Each supremum binder y in C₀: every spatial point | source |
| Lipschitz conclusion x: every spatial point | source |
| Lipschitz conclusion y: every spatial point | source |
| hC₀.x: every spatial point | source |
| Envelope bound conclusion x: every spatial point | source |
| Family bound x: every spatial point | source |
| Family Lipschitz x: every spatial point | source |
| Family Lipschitz y: every spatial point | source |
| Evaluation-image membership v ∈ perronStaticSubsolutions (when supremum is used) | source |

## Source → note → Lean

The source's constructed function, rather than an unspecified solution, is the subject of both targets. The explicit theorem has the source's essential threshold C₀+1, bounds the supremum between −C₀ and C₀, proves its C₁-Lipschitz regularity and both viscosity inequalities. The existence target uses the source's actual C₀=sup_y|H(y,0)| and produces C₁ together with the sublevel condition and all three conclusions. Neither the continuity of the envelope nor its supersolution property is assumed. The note matches these quantifiers and the complete three-field Hamiltonian bundle. The challenge signatures are identical. The whole-space predicates are unaffected by replacing ambient jets with relative jets.

Independent check of the explicit-constant generalization (plan.md section 14): any C₀ bounding |H(x,0)| is nonnegative (evaluate at x=0), and −C₀ is a constant subsolution within the family. The pointwise supremum is consequently a real function in [−C₀,C₀]. Taking suprema in the common Lipschitz estimate gives its C₁-Lipschitz regularity; the subsolution supremum theorem applies. If a strict lower C¹ test φ violates the supersolution inequality at x₀, shift its value to u(x₀). If u(x₀)=C₀, its derivative is zero because it touches the constant upper barrier from below, contradiction with C₀+H(x₀,0)≥0. Otherwise take a sufficiently small ball and ε>0 so that φ+ε<C₀, its PDE inequality stays strictly negative, and it lies below u near the ball's boundary. Since u≥−C₀, shrink the ball to have φ≥−C₀−1; then H(x,Dφ)≤C₀+1, giving ‖Dφ‖≤C₁. Patching max(u,φ+ε) inside this ball preserves the bounds, subsolution property and C₁-Lipschitz constant (segment integration inside and boundary agreement outside), while increasing its value at x₀. This contradicts the definition of supremum. The argument permits C₁=0 whenever the hypotheses can hold. Smoothness of the test is not silently substituted for C¹.

## Constants, witnesses, nonvacuity and junk values

C₀ in the explicit theorem may be any uniform bound determined by the data. C₁ may depend on H,C₀, but is uniform in x,p and every admissible v; it is not allowed to depend on a contact point. In the existence target C₀ is fixed by H and the existential C₁ is bound before all x,p. The constructed solution is a canonical real supremum; arbitrary choices of coercivity radii and proof maximizers do not enter its body. The theorem need not assert independence of the envelope from admissible radii: uniqueness is a separate available result.

Strip boundedness at radius 1 makes C₀ finite, with nonemptiness from spatial x=0. The family contains −C₀, and v(x)≤C₀ gives a uniform upper bound for each evaluation image, so no empty/unbounded sSup fallback is used. The coercivity infimum is also genuine, as checked in the field table. H(x,p)=‖p‖², C₀=0, C₁=1 gives the singleton family {0} and solution 0. To check a nonsingleton admissible family use H=‖p‖², C₀=1, C₁=2: all constants in [−1,0] are members and the same candidate solves the equation. Dimension zero reduces to the scalar value −H(0,0), within the barriers. The conclusion is full existence by the specified construction, not a weak closure lemma.

## Mechanical checks, readability and audit scope

`python3 tools/mfg.py coherence` was run read-only, without `--write`. It returned 35 pre-existing coherence problems (book/note mismatches outside this requested set and a stale ledger) and five unrelated open-task warnings. It printed no no-argument-Prop/disguised-theorem warning for these targets. This is a report of the command's available export-based check, not a claim of a fresh build or kernel replay. Direct inspection of the statement dependencies also found no fixed proposition assumed as a substitute for a theorem: the viscosity predicates have actual domain/operator/function parameters, and the coercivity bundle, where used, has the three explicit analytic fields listed above.

Readability: the public setting is real finite-dimensional Euclidean space, the hypotheses have standard mathematical meanings, and the results serve the registered Tran chapter and its Perron/comparison arguments. No irrelevant algebraic carrier or typeclass assumption has been added. The known scalar-duality, vector-valued-target and L¹ weak-compactness traps are absent: these targets involve neither a dual-space identification nor a weakly convergent L¹ subsequence, and their output is real-valued. Support/density issues are absent except for the explicitly checked smooth-test cutoff argument in the test-equivalence item. Empty local jet sets are the standard viscosity convention and do not license replacing a derivative by zero. No claim of successful compilation, recorded audit, or approval is made by this textual fidelity review.

The source citations were checked against the author's local TeX, identified by `paper_registry/Tran2021.toml` and its bibliography key `tranHamiltonJacobiEquationsTheory2021`. The misprint list `paper_registry/misprints/Tran2021.md` was read, without opening any other comparison. None of its statement corrections changes this target; the supremum item's separately reported proof typo is explicitly distinguished from the registered corrections. Only the requested comparison files were edited.

Form validation: the required read-only `audit-form` command from `tools/mfg.py` accepted this comparison's verdict line and binder tables.

Verdict: PASS — the complete Perron theorem, its barrier and Lipschitz bounds, and the dependence of its constants match the source and the note.
