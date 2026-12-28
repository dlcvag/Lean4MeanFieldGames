# Fidelity comparison (codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex`. Chapter standing
assumptions (lines 30–31, 70–78): finite-dimensional Euclidean space R^n,
continuous real Hamiltonian H(y,p), Z^n-periodicity in y, and coercivity as
|p| tends to infinity uniformly in y. Torus functions mean periodic lifts.
Solutions are viscosity solutions, not merely almost-everywhere solutions.

Lines 2742–2863: example 1 fixes periodic C1 phi and H(y,p)=p dot (p-Dphi(y)). Constants, phi plus constants, and their pairwise minima solve the cell problem at p=0,c=0. Printed phi !=0 does not ensure nonuniqueness modulo constants: phi must be nonconstant for that conclusion. Example 2 is one dimensional, V=1-cos(4 pi y), H=|p|-V, with v1 the signed integral on [-1/2,1/2], extended periodically, v2(y)=v1(y+1/2), and minima of arbitrary additive shifts. Example 3 fixes 0<p<1, chooses ybar in (1/2,1) with p=int_0^ybar V-int_ybar^1 V, then uses signed integrals minus p*y on [ybar-1,ybar], their half-shift and minima. ybar is unique since the integral is strictly increasing on (1/2,1). All three families have cell level zero; no exhaustion of solutions is claimed.

## Binder and hypothesis table

Shared binders across the named targets occur once; internal predicate binders
and project bundle fields are included.

| Binder or hypothesis | Classification |
|---|---|
| n : Nat (quadratic example) | standing |
| phi : R^n -> R | source |
| hphi : ContDiff R 1 phi | source |
| hphi_per : IsPeriodic phi | source |
| C1 : R, arbitrary additive constant | source |
| C2 : R, arbitrary additive constant | source |
| Defined H(y,q)=inner(q,q-gradient phi(y)) | source |
| Defined u1=C1 | source |
| Defined u2=phi+C2 | source |
| Every y in each classical equation | source |
| p : R (example 3 and balance existence) | source |
| hp0 / _hp0 : 0<p | source |
| hp1 / _hp1 : p<1 | source |
| ybar : R, existential unique or input witness | source |
| hybar : 1/2<ybar<1 | source |
| hbal : p equals the difference of the two integrals | source |
| Integration variable x over [0,ybar] and [ybar,1] | typing |
| Unique-existence competing ybar with interval and balance conditions | source |
| Nonconstant-difference test: every proposed c, some spatial y violating equality | source |
| Periodic predicate: every k and x (or every real y for period one) | standing |
| Static solution: every spatial x and every supergradient q, F<=0 | source |
| Static solution: every spatial x and every subgradient q, F>=0 | source |
| Differential: every epsilon>0, all sufficiently close spatial z | source |
| Euclidean coordinate index 0 in Fin 1 | typing |
| Unused scalar r in the static operators | typing |
| Potential and primitive: real input y | source |
| Example 3 corrector definitions: inputs p,ybar,y | source |

## Source against note; note against Lean

Compared `lean/PDEBase/HamiltonJacobi/CorrectorExamples/OneDimLift.lean:218` and
`lean/PDEBase/HamiltonJacobi/CorrectorExamples/NonuniquenessExamples.lean:328`,
`:385`, `:761` with all four named targets in
`Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.lean`. Their operators,
regularity conclusions, ranges, balance equation and nonconstant-difference
quantifiers match the note. The two explicit cosine conclusions are genuine
nonuniqueness modulo constants, not merely different additive shifts.

The note expressly omits the minimum-of-two-solutions claims and the numerical
Hbar identities from these targets. Its Statement describes the specific
families it covers, and its Fidelity section lists the omissions. These are
substantive explicit solutions and nonuniqueness results, not an advertised full
classification. The quadratic result deliberately does not assert nonconstant
difference, and drops the unnecessary printed phi!=0 condition. Substituting
phi=1 gives u1-u2=C1-1-C2, a constant, so that condition would not suffice for
nonuniqueness modulo constants anyway. This is a limitation in the source's
informal explanation, not a counterexample to the audited Lean or Statement.
The note's Fidelity section explicitly acknowledges it. The source correction
(nonconstant phi if that stronger interpretation is intended) is not listed
in `paper_registry/misprints/Tran2021.md`; record maintenance is outside this
comparison-only assignment. The actual stated quadratic family result needs
no such correction or hypothesis.

The balance witness is determined uniquely by p: the continuous function
2*cosPrim(ybar)-1 runs from 0 to 1 and has derivative 2V>0 on (1/2,1).
This is a justified strengthening of the book's instruction to pick a point.
Example 3 therefore does not assume an unproved existence statement. For example,
p=1/2 has ybar=3/4. Additive constants in example 1 are arbitrary; all cosine
correctors are fixed formulas and example 3 depends only on p and its unique
ybar. No bound is silently permitted to depend on the evaluation point.

## Definition checks, vacuity and junk values

Read `lean/PDEBase/Spec/HamiltonJacobi/CorrectorExamples.lean` in full.
Body: PASS separately for V=1-cos(4*pi*y), its primitive
P=y-sin(4*pi*y)/(4*pi), example 2's P(abs(fract(y+1/2)-1/2)), its half-shift,
example 3's signed P(r)-p*r with r in [ybar-1,ybar), and its half-shift.
Carrier/type: PASS for real functions and their coordinate lifts to Euclidean R1.
Well-definedness independently of representatives: PASS. Integer translates
have the same fractional representative. Example 2 endpoints both have value
P(1/2)=1/2, with matching zero derivatives; its center has zero one-sided
derivatives. Example 3 endpoint values match precisely because
p=2P(ybar)-1 and P(ybar-1)=P(ybar)-1. Its zero join is also continuous and has
matching derivative -p. Thus no artificial discontinuity is hidden at a cut.
Characterization: PASS. These are exactly the periodic extensions of the
source's signed integral formulas, since P'=V and P(0)=0. Choice: PASS. No
Classical.choose/epsilon or unspecified branch is used in these correctors.
Outside the stated balance hypotheses the example 3 definition need not be
continuous, but no theorem here asserts that it is.

Static solution body: PASS; carrier/type: PASS; representative independence:
PASS; characterization: PASS; choice: PASS. The definitions in
`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean` use Fréchet super- and
subdifferentials with the correct signs, on the open domain univ; they agree
with Tran Definitions 1.7 and 1.9 (`chapter1-HJ.tex:392`, `:475`). Continuity is
proved in each conclusion rather than left implicit. At the example 3 corner,
left slope V(ybar)-p exceeds right slope -V(ybar)-p. Every supergradient q lies
between them, so abs(p+q)<=V; the subdifferential is empty there. This is the
correct concave viscosity corner, not a spurious use of deriv=0.

The classical deriv/gradient conclusions are accompanied by C1 regularity.
The integrands are continuous on compact intervals, hence interval integrable.
The denominator 4*pi is nonzero. Nonvacuity is explicit: phi=0 is allowed in
example 1; example 2 has no assumptions; example 3 has p=1/2,ybar=3/4.
For example 2, v1-v2 takes -1/2 at 0 and +1/2 at 1/2, proving nonconstancy.
At general 0<p<1, choose y in (ybar-1/2,1/2). Then y lies in the
positive branch while y+1/2 reduces to y-1/2 in the negative branch.
Their slopes differ by 2V(y)>0, so the difference cannot be constant.
There is no use of an integral over the whole noncompact line or of a default
order extremum. The known traps do not arise.

Verdict: PASS

All four targets match the explicitly delimited Statement. The printed
nonzero/nonconstant distinction and the omitted source claims are disclosed;
neither is silently built into a false Lean assertion.

## Mechanical checks and limits of this audit

Ran `mfg.py coherence` without write flags. It reported that the generated book
files for all eight requested notes do not match their notes, and that
`docs/ledger.csv` is stale (nine problems total). It also reported 458 upstream
declarations without notes. It printed no fixed, argument-free Prop warning for
these statements. These are generation/coverage findings, not evidence of a false
statement; no generated file was changed. Direct inspection of the relevant
specification bodies found no hidden fixed proposition assumed as a theorem.
This is a statement-fidelity review, not a fresh build or kernel replay.
The listed compact-support/density, L-infinity duality, vector-valued completeness,
and L1 weak compactness traps do not occur in these scalar finite-dimensional
statements. Readability is good: every hypothesis has the standard mathematical
meaning spelled out above. Ran `mfg.py audit-form` on the completed comparison.
