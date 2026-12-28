# Fidelity comparison: Perron-Cauchy-Viscosity-Solution

Auditor: codex (OpenAI). Date: 2026-12-04.

## Source premises reconstructed before reading the Lean

Source read: the main checkout's `literature/books/Tran2021/chapter1-HJ.tex`
(the worktree has no literature directory), Theorem 1.34, label
`Perron method for Cauchy problem`, lines 1662–1784; viscosity conventions at
lines 307–345 and 470–487. Only citation-search excerpts of the notes were
seen before this reconstruction; neither Lean nor challenge was opened.

Fix a finite spatial dimension n and work over real Euclidean space. The
Hamiltonian H(x,p) is autonomous in time, bounded and uniformly continuous
on R^n times each momentum ball B(0,R), for every R>0, and uniformly coercive:
inf_x H(x,p) tends to positive infinity as |p| tends to infinity. The datum
u0 is C1 with finite C1 norm (both value and gradient bounded). Choose a
single constant C0>0 bounding |H(x,Du0(x))| for every x. Define the lower and
upper barriers phi1(x,t)=u0(x)-C0*t and phi2(x,t)=u0(x)+C0*t; they are classical
sub- and supersolutions respectively.

The family consists of all continuous functions on R^n times (0,infinity)
that are viscosity subsolutions and lie between these two barriers at every
positive-time point. Tests are arbitrary C1 functions touching from above
at an interior point, with phi_t+H(x,Dphi)<=0; supersolutions use touching
from below and the reversed inequality. Normalization at the touching point
is dispensable by addition of a constant; strict extrema can be replaced by
local extrema. The source's general Cauchy definition includes the initial
inequality and bounded uniform continuity on finite time strips; the Perron
display itself explicitly uses continuity on the open cylinder. The barrier
squeeze supplies the continuous initial extension equal to u0.

For every (x,t) in R^n times [0,infinity), Theorem 1.34 defines the pointwise
supremum over that family and asserts a viscosity solution of the Cauchy
problem, including u(x,0)=u0(x). There is a literal endpoint ambiguity in
this display: the competing functions are declared on positive times only.
The natural reading uses their barrier-forced extensions at zero, not
arbitrary independently assigned values there. The proof at line 1727
explicitly assumes continuity of the envelope for simplicity, although the
printed theorem does not. The following remark discusses semicontinuous
envelopes and an additional comparison assumption that gives continuity.
Thus the continuous-envelope proof and the full printed theorem must be
distinguished. No uniqueness is claimed by Theorem 1.34 alone. C0 depends
on H and u0; the envelope is determined by the entire family and these data,
not by a chosen member or a test function.

## Source identity and conventions

The source chapter's SHA-256 is
`f499d1731e07b5688a8122c1a5d06cf943fba5fa8f8e4ca8b122627e828c84fb`, matching
`paper_registry/inventory/Tran2021-sources.sha256`. The bibliography contains
`tranHamiltonJacobiEquationsTheory2021`; the notes cite the correct source
label and lines, although their machine-readable `sources` arrays are empty.
The registry identifies this as the author's LaTeX, not the publisher's
edition. No claim about publisher pagination is needed here.

The misprint list has no row for Theorem 1.34. Its row 1 does correct the
viscosity definition's printed Du to the derivative of the touching test;
the derivation immediately preceding that definition confirms this reading.
The Lean uses the test derivative correctly. Row 26 concerns a different
theorem's proof and does not change the barriers here.

Throughout, E denotes `EuclideanSpace ℝ (Fin d)` and Ω denotes
`Set.Ioi 0 ×ˢ Set.univ`. Covectors are the continuous linear dual of E,
identified isometrically with vectors by the Euclidean inner product. The
change from (x,t) to (t,x) changes no quantifier or differential operator.
There is no project-defined structure or bundle in these statement closures:
the project predicates are unfolded below. Mathlib's continuous linear maps
supply linearity and continuity, not additional assumptions on the data.

## Binder and hypothesis table

The table expands all project definitions in the theorem and includes the
universal binders in its conclusion. Repeated specialized arguments are
listed with their mathematical roles; none is an additional hidden premise.

| Binder or hypothesis | Classification | Mathematical role and justification |
|---|---|---|
| `d : ℕ` | standing | Finite Euclidean dimension, including the harmless zero-dimensional time-only case. |
| `H : E → (E →L[ℝ] ℝ) → ℝ` | source | Autonomous Hamiltonian. |
| `hH_cont : Continuous (Function.uncurry H)` | source | Joint continuity follows from the source's BUC-on-each-momentum-ball assumption. |
| `u₀ : E → ℝ` | source | Given initial profile. |
| `hu₀ : ContDiff ℝ 1 u₀` | source | C1 regularity stated in the source. |
| `C₀ : ℝ` | source | One barrier constant, fixed before any space-time point or test. |
| `hC₀ : 0 ≤ C₀`, including C₀=0 | ruled (plan.md, section 14) | Valid endpoint extension of the source's positive constant; proof below works unchanged. |
| Bound variable `x : E` in `hH_u₀` | source | All spatial points, with one uniform constant. |
| `hH_u₀ : ∀ x, abs (H x (fderiv ℝ u₀ x)) ≤ C₀` | source | The displayed uniform bound used to construct the barriers. |
| `hu_cont : ContinuousOn (perronSupremum H u₀ C₀) Ω` | ruled (plan.md, section 7, Restricted statements and project lemmas, decided 22 November 2026) | Explicit continuous-envelope restriction in both Statement and Fidelity, matching the case proved in the source. |
| Conclusion `IsViscositySolution (Ioi 0) (fun _ x p => H x p) U` | source | Interior equation; U abbreviates the specified supremum, not an arbitrary witness. |
| Conclusion bound point `z : ℝ × E` | source | Every space-time point in the stated domain. |
| Conclusion condition `z ∈ Ω` | source | Positive times only, exactly as disclosed in the Statement. |
| Conclusion lower bound `u₀ z.2 - C₀*z.1 ≤ U z` | source | Supremum dominates the lower member. |
| Conclusion upper bound `U z ≤ u₀ z.2 + C₀*z.1` | source | Every competitor is below this upper barrier. |
| `perronSupremum` arguments `d,H,u₀,C₀,z` | typing | Reuse the fixed data and evaluation point; no new independent choices. |
| Supremum value variable `r : ℝ` | typing | Values of candidates at the evaluation point. |
| Supremum witness `v : ℝ × E → ℝ` | source | An arbitrary competitor in the source supremum. |
| Witness membership `v ∈ perronSubsolutions H u₀ C₀` | source | Restricts the supremum to the admissible family. |
| Witness equality `v z = r` | typing | Encodes the set of values whose supremum is taken. |
| `perronSubsolutions` arguments `d,H,u₀,C₀` | typing | Exactly the same data, with no extra hypotheses. |
| Family candidate binder `v : ℝ × E → ℝ` | typing | Total representative of an open-cylinder function. |
| Family conjunct `ContinuousOn v Ω` | source | Continuous competitors in the Perron display. |
| Family bound point `z : ℝ × E` | source | Every point of the barrier domain. |
| Family bound condition `z ∈ Ω` | source | Exactly positive times and all spatial points. |
| Family lower bound `u₀ z.2 - C₀*z.1 ≤ v z` | source | The lower barrier. |
| Family upper bound `v z ≤ u₀ z.2 + C₀*z.1` | source | The upper barrier. |
| Family subsolution conjunct | source | The interior subsolution test expanded below. |
| `IsViscositySolution` subsolution conjunct for U | source | Upper-touching inequality. |
| `IsViscositySolution` supersolution conjunct for U | source | Lower-touching inequality. |
| Viscosity-predicate dimension `d` | typing | Same finite Euclidean space in each occurrence. |
| Viscosity-predicate time argument `I := Ioi 0` | source | The open half-line of the interior equation. |
| Viscosity-predicate Hamiltonian `(t,x,p) ↦ H x p` | typing | Autonomous lifting; t is ignored and x,p range freely. |
| Viscosity-predicate function argument, v or U | typing | The competitor or constructed envelope, respectively. |
| Every upper-test function `φ : ℝ × E → ℝ` | source | Quantified separately for family subsolutions and U. |
| Upper-test `ContDiff ℝ 1 φ` | source | C1 test, with global presentation equivalent by cutoff. |
| Upper-test time `t₀ : ℝ` | source | Every testing time. |
| Upper-test hypothesis `t₀ ∈ Ioi 0` | source | Positive-time contact. |
| Upper-test spatial point `x₀ : E` | source | Every spatial point. |
| Upper-test `IsLocalMaxOn (u-φ) Ω (t₀,x₀)` | ruled (docs/SPEC_CHANGES.md, 3 December 2026) | Relative maximum; Ω is open, so this is the source's local contact. |
| Upper-test inequality `Dφ(1,0) + H(x₀,Dφ ∘ inr) ≤ 0` | source | Correct subsolution inequality, evaluated at (t₀,x₀). |
| Every lower-test function `φ : ℝ × E → ℝ` | source | Quantified for U's supersolution property. |
| Lower-test `ContDiff ℝ 1 φ` | source | C1 test. |
| Lower-test time `t₀ : ℝ` | source | Every testing time. |
| Lower-test hypothesis `t₀ ∈ Ioi 0` | source | Positive-time contact. |
| Lower-test spatial point `x₀ : E` | source | Every spatial point. |
| Lower-test `IsLocalMinOn (U-φ) Ω (t₀,x₀)` | ruled (docs/SPEC_CHANGES.md, 3 December 2026) | Relative minimum, equivalent to ambient local minimum here. |
| Lower-test inequality `0 ≤ Dφ(1,0) + H(x₀,Dφ ∘ inr)` | source | Correct supersolution sign. |

## Source against note; note against Lean

The Statement accurately states a continuous-envelope, interior version,
not the full printed theorem. Its first paragraph expressly assumes
continuity of U, and its conclusions expressly use t>0. Fidelity explains
both losses and the weakened data assumptions. This satisfies the section 7
ruling for an honestly labeled restricted result: the Statement names the
restriction even though the title remains broad. It must not be counted as
an unconditional construction of the full printed Cauchy solution.

The theorem signature in `lean/PDEBase/HamiltonJacobi/PerronCauchy.lean:56`
agrees with the challenge at
`Challenges/PDEBase/HamiltonJacobi/PerronCauchy.lean:36` and with the note.
The challenge imports Mathlib and the two Spec modules, not the solution.
No regularity, coercivity, comparison theorem, or solution witness is bundled
into an opaque premise. The only output assumption is the explicitly stated
continuity of the actual supremum; it is substantial but is not the desired
PDE assertion in disguise.

The missing boundedness of u₀ and its derivative, uniform continuity of H,
and coercivity are disclosed generalizations. They are legitimate under
plan.md section 14's reusable concrete setting and strongest-readable-result
principle: the independent proof sketch below verifies the generalized
statement and identifies the Perron construction as its use. All derivatives
in the signature are genuine because u₀ and tests are C1. Global C1 tests
are equivalent to domain C1 tests by a cutoff equal to one near a contact
point, extended by zero outside a compact ball in Ω. A constant shift
normalizes contact, and a signed quadratic makes it strict. These arguments
also verify the predicate bodies rather than relying on their names.

## Independent proof sketch for the exact generalized statement

Put a=u₀-C₀t and b=u₀+C₀t. They are C1; their time derivatives are -C₀ and
+C₀, and their spatial derivatives both equal Du₀. The uniform bound gives
classical, hence viscosity, sub- and supersolution inequalities respectively.
Since C₀≥0 and t>0, a≤b, so a belongs to the family. At each point of Ω,
its value set is nonempty and bounded above by b, and the real supremum U
therefore satisfies a≤U≤b. No global boundedness is needed.

U is a viscosity subsolution: at a strict upper contact choose competitors
whose values approach U at the contact point, and maximize their difference
from the test on a small compact ball in Ω. Competitors are at most U; the
strict contact supplies the boundary gap, so maximizing points are interior
and converge to the contact. Their viscosity inequalities pass to the limit
by continuity of H and of the test derivative. Local upper bounds and
continuity of U suffice; no momentum coercivity or global modulus is used.

For the supersolution inequality, normalize and strictify a lower contact
at z₀. If U(z₀)=b(z₀), the same test touches the classical supersolution b
from below. Otherwise, suppose the test violates the supersolution
inequality. By continuity it is a strict classical subsolution on a small
ball around z₀. Choose a sufficiently small positive lift so it stays below
b in that ball and below U in a collar of the boundary. Pasting the maximum
of U and the lifted test inside, and U outside, gives a continuous viscosity
subsolution between a and b. It is in the family but exceeds its supremum
at z₀, a contradiction. This proves the exact conclusion. In d=0 the same
argument works on a time interval; at C₀=0 the bound says H(x,Du₀)=0 and the
barriers coincide, which is consistent and gives a stationary solution.

## Dependencies of constants and witnesses; junk values

There is no existential output constant or chosen solution. U is determined
by d,H,u₀,C₀ and the whole family. C₀ is fixed uniformly in x,t before all
tests, as in the source; the theorem does not claim to construct C₀ from
mere continuity of H. The bound is supplied as an explicit premise instead.
Proof-local radii and lift sizes may depend on the contact, test, and data;
none appears as a supposedly uniform constant in the conclusion.

The only supremum is a genuine finite real supremum at every point used in
the conclusion, because a is a member and b bounds every member. At t≤0
its value set is instead all of ℝ: change any candidate at that point
without changing its restriction to Ω. Thus the real sSup there is the
fallback zero. This is explicitly disclosed in the note and is not used to
prove an initial equality. For the concrete scope test H=0, u₀=1, C₀=0,
the family forces every member to equal 1 on Ω and permits arbitrary values
at t=0. Hence U=1 at positive times but U(0,x)=0. These data satisfy every
hypothesis of the audited theorem; they refute an added initial equality,
not the actual Statement. The source's Cauchy solution is recovered only by
extending the interior U at zero with u₀. The bounds prove the initial trace
estimate abs(U(t,x)-u₀(x))≤C₀t uniformly in x, and continuity of u₀ gives
joint continuity of that corrected extension at each initial point.

The family and all viscosity predicates are invariant under changes of
representatives outside Ω, by their relative tests and ContinuousOn fields.
No quotient representative, arbitrary Classical.choose, integral, or
unguarded division is involved. Continuity and the initial condition are
not included in the bare IsViscositySolution predicate; continuity is a
separate theorem premise, and the initial equality is intentionally absent.

## Vacuity, readability, weak targets, and known traps

H=0, u₀=0, C₀=0 satisfies all hypotheses: the family contains the zero
function and forces U=0 on Ω, so its continuity premise is satisfied. This
is a mathematical witness, not a newly compiled Lean witness. The proof
sketch also gives general family nonemptiness under the stated hypotheses.
The positive-time domain is nonempty even in dimension zero. The output
continuity premise is neither contradictory nor silently derivable from
the weak data assumptions; the result remains conditional.

Every condition is standard PDE language in a concrete Euclidean cylinder.
The target gives both viscosity inequalities for the actual full-family
supremum, not just bounds, an assumed solution, or a selected smaller
family. Nevertheless it is only the disclosed continuous-envelope interior
result and not the source's unconditional closed-time theorem. No uniqueness
is concluded. No compact support on a restricted measure, infinite-dimensional
dual identification, L1 weak subsequence extraction, or missing vector target
hypothesis occurs. The finite-dimensional covector identification is valid.

Verdict: PASS

The note and challenge faithfully state the exact generalized,
continuous-envelope interior theorem, with the restrictions required by
section 7 disclosed. The fallback at nonpositive times does not infect any
stated conclusion, and no excess premise remains hidden in a definition.

## Mechanical warnings and validation scope

`python3 tools/mfg.py coherence` was attempted without `--write`. It stopped
before producing warnings because the sandbox denies opening the shared
`~/WorkLocal/lean4mfg/memory.lock` for writing. No lock was bypassed
and no full export was loaded. Instead, I streamed only these two requested
declarations from the existing production and challenge JSON-line exports,
and ran the actual `coherence.disguised_theorems` function on those records.
Both runs returned an empty warning list. The displayed local closures
contain only the family, supremum, parameterized viscosity predicates, and
an internal theorem as applicable: no argument-free Prop definition or
project-defined hypothesis bundle. Direct source inspection agrees. This
is a targeted statement-warning check, not a claim that full project
coherence passed. No build, audit recording, or Git write was performed;
no other system's comparison was read.

The worktree's CLI predates `audit-form` and rejects that subcommand. The
finished comparison is therefore also checked with the main checkout's
current, read-only `tools/mfg.py audit-form`, using this file's absolute path;
that command reads only the supplied comparison files and writes nothing.
