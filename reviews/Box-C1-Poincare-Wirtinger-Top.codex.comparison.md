# Fidelity comparison: Box C1 Poincare-Wirtinger endpoint

## Source premises reconstructed before reading the note or Lean

Only citation-location metadata was consulted to locate the source. Evans,
Partial Differential Equations, second edition (2010), section 5.8.1,
Theorem 1, printed p. 290 (PDF page 305), was visually inspected in
literature/books/foundations/Evans2010.pdf. The bibliography key agrees.
For every bounded connected open U in R^n with C1 boundary and every
1 <= p <= infinity, there exists C depending only on n,p,U such that,
for every real-valued u in W^{1,p}(U),
||u - (u)_U||_Lp <= C ||Du||_Lp. Here (u)_U is the normalized Lebesgue
integral, Du is the weak gradient, and Lp uses Lebesgue measure and the
usual Euclidean gradient norm. No zero boundary condition is imposed.
The constant is chosen before u. This is a Sobolev-space theorem on smooth
bounded domains, not a printed theorem for closed coordinate boxes (which
have corners in higher dimensions). The infinity endpoint is explicitly
included by Evans.

## Source against note

The title and Statement explicitly restrict to C1 functions on boxes. Fidelity
expressly says this is a project lemma, identifies Evans's actual domain and
Sobolev hypotheses, and explains the corners and nonoptimal constant. The
`project-lemma` tag is present. This satisfies plan.md section 7, “Restricted
statements and project lemmas”; it does not claim Evans's full theorem or its
coverage. The separate endpoint is permitted by section 14 and recorded in
docs/SPEC_CHANGES.md, 29 November 2026. No source misprint was found.

## Binder and hypothesis table

The ruling below is section 7's project-lemma permission, supported by the
independent proof below, rather than an assertion that Evans prints these binders.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| n : natural number, including zero | ruled (plan.md section 7, Restricted statements and project lemmas) | Dimension of the explicit box lemma; zero case stated. |
| a : Fin n -> real | ruled (plan.md section 7, Restricted statements and project lemmas) | Lower box corner. |
| b : Fin n -> real | ruled (plan.md section 7, Restricted statements and project lemmas) | Upper box corner. |
| hle : a <= b | ruled (plan.md section 7, Restricted statements and project lemmas) | Coordinatewise ordering, including null boxes. |
| u : (Fin n -> real) -> real | ruled (plan.md section 7, Restricted statements and project lemmas) | Concrete scalar function representing the local function. |
| hu : for every x in Icc a b, ContDiffAt real 1 u x | ruled (plan.md section 7, Restricted statements and project lemmas) | Explicit local C1 restriction. |
| x in hu | typing | Bound point variable in the regularity predicate. |
| x belongs to Icc a b in hu | ruled (plan.md section 7, Restricted statements and project lemmas) | Regularity required precisely on the box. |

The conclusion's x,y are bound evaluation/integration variables of the same
coordinate type; i,j range over all Fin n in finite sums (typing). No extra
hypotheses or project bundle fields are concealed in them.

## Note against Lean and independent proof

The note's displayed signature matches the challenge at lines 70-79.
Icc uses coordinatewise order; volume on Fin n -> real is product Lebesgue
measure. The ambient Pi sup norm does not change coordinate derivatives or
Lebesgue measure. Pi.single i 1 is exactly the i-th coordinate vector.
ContDiffAt of finite order one at each point supplies a C1 neighbourhood;
union of those neighbourhoods supplies the open neighbourhood in the prose.
The converse follows by locality. Thus there is no extra global C1 requirement.

For a positive-volume box let l_i=b_i-a_i and
M_i=ess sup_Q |partial_i u|. Compactness and C1 regularity make each M_i finite.
Every relative neighbourhood of every point of this nondegenerate box has
positive ambient volume. Continuity therefore implies |partial_i u|<=M_i at
all points, including faces. Join x to y by successive coordinate segments.
The one-dimensional mean value bound gives
|u(x)-u(y)| <= sum_i l_i M_i <= (sum_j l_j)(sum_i M_i).
Integrating in y and dividing by V yields the same bound for |u(x)-average_Q u|.
Taking essential sup and multiplying by 2^n>=1 proves the requested estimate.
This is my independent justification for the project lemma.

For n>0 and a zero side, volume(Q)=0 and all restricted norms vanish, so the
assertion is 0<=0. For n=0 product measure is mass one on the singleton, the
average is the unique value of u, and both sums and the deviation vanish.
The coefficient 2^n sum_j l_j depends only on n and the side lengths, never on
u. The coordinate norms are the intended sum, not a silently substituted
Euclidean gradient norm. No existential constant or hidden witness is present.
All numbers are finite here, and ofReal preserves the nonnegative side lengths.

## Vacuity, definitions, junk values and readability

Nondegenerate examples exist: a=0,b=1 and any affine scalar function satisfy
regularity; constants make the deviation zero. The result does not assume its
own estimate. Degenerate cases are explicit mathematical extensions, not hidden
vacuity. It remains a substantive bound for nonconstant functions on positive
volume boxes.

Mathlib's average (Integral/Average.lean) integrates against normalized restricted
measure. Continuity on compact Q implies integrability, so its nonintegrable
fallback cannot be used. Finite volume precludes the infinite-measure fallback.
At zero volume its value zero is explicitly disclosed by the note. fderiv is
the genuine unique Frechet derivative everywhere on Q by hu, not its zero
fallback. Outside Q all values are irrelevant. Mathlib eLpNorm at top
(LpSeminorm/Defs.lean) checks AE strong measurability before using the essential
supremum; continuity on Q gives that measurability for u and each partial, as
well as boundedness. Thus its nonmeasurable infinity branch is not used.

These are theorem audits, not new definition audits. Nonetheless all definitions
used have the right body and carrier: real functions, real derivatives and
nonnegative extended-real seminorms. Norms and averages depend only on AE values;
the classical derivative uses the specified C1 representative. There is no
quotient representative choice or arbitrary Classical.choose in the statement.
The zero-volume convention is the only relevant totalization and is disclosed.
All hypotheses translate directly to ordinary analysis; the coefficient is loose
but the note makes no optimality claim. The smooth box endpoint is useful and
openly narrower than the full Sobolev theorem, not a disguised replacement.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It produced no
statement-specific warning for this target and no nullary Prop warning in its
closure. It exited 1 because the built book and status editions are out of date.
Its five task/status warnings concern FGU-Theorem-Congestion-Growth,
FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters,
GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; none concerns this audit.
It also reports 422 upstream declarations without notes across the project.
These global reports do not invalidate this statement; no generated file was
updated. The signature imports Mathlib directly and contains no project-defined
structure, bundle, hidden fields, or assumed fixed proposition.

The actual declaration is in Challenges/AnalysisBase/Sobolev/BoxPoincare.lean,
with a `sorry` target proof. Searching lean/ found no implementation of this
name. The note correctly labels it Queued/stated. This is a fidelity verdict,
not evidence of implementation or kernel-checked proof. No build was requested
or performed. No other system's comparison was read.

The compact-support density, L-infinity duality, vector-target completeness,
and L1 weak compactness traps do not occur: there is no density or duality
claim, target values are real, and no subsequence compactness is asserted.

Verdict: PASS

The stated project lemma is true, its differences from the cited source are
explicit, and the Lean target faithfully expresses the mathematical Statement.
