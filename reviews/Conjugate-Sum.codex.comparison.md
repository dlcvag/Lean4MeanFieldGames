# Fidelity comparison: Conjugate-Sum

Auditor: codex (OpenAI). Date: 2026-12-09.

## Source premises and quantifiers

Sources checked in the main checkout's literature/books/foundations/Brezis2011.pdf:
Exercise 1.23(3), printed pp. 26–27, and Theorem 1.12, printed p. 15.
The source works on a real normed vector space E, with continuous linear dual E'.
For every two convex functions phi, psi : E -> (-infinity,+infinity], assume
there exists x0 in both effective domains at which phi is continuous.
For every p in E', the conjugate of phi+psi equals the infimal convolution
of their conjugates, where the infimum runs over all q in E'. Neither
completeness nor lower semicontinuity is assumed. Properness follows from
nonempty common domain and exclusion of -infinity. Theorem 1.12 supplies
attainment after a continuous linear tilt, in particular whenever the conjugate
of the sum at p is finite. The continuity assumption can be put on the other
summand by exchanging phi and psi and changing the dual decomposition variable.
The minimizer may depend on both functions and on p; it need not be unique.

Ordering disclosure: while locating the citations I displayed the note, including
its generated Lean signature, before this source reconstruction. This did not
meet the requested strict premises-first reading order. The source reconstruction
above was written before opening the actual solution, challenge or Spec files;
no other auditor's comparison was read.

## Verdict and source-to-note comparison

Verdict: PASS — the mathematical statement is a faithful, expressly disclosed restricted case of Brezis Exercise 1.23(3) with Theorem 1.12, and agrees with its Lean challenge and solution signature.

This is a mathematical verdict, subject to the ordering limitation disclosed above.
Brezis p. 27 was also visually checked (PDF page 42), avoiding the text extractor's
loss of negation signs. The bibliography key ending in 2010 correctly records the
2011 book. The Ekeland key records the 1999 SIAM edition. Its local PDF has no
usable mathematical text layer; I have not independently located an exact result
in that second book. The verdict relies on the located Brezis passages, not an
unverified attribution to Ekeland. The supplementary lecture source
literature/notes/ConvexDuality/convex_duality_lecture.tex, lines 1695–1720,
prints precisely the finite-attainment exercise and explains the infinite-value
case. Its registry identifies it as an AI-prepared guide, not independent authority.

The Statement says Banach and Gamma_0, explicitly imposing completeness and
lower semicontinuity. Fidelity expressly contrasts this with Brezis's more general
normed-space theorem. These restrictions are permitted by plan.md section 7,
“Restricted statements and project lemmas.” This is not full coverage of Brezis.
The finite-conjugate qualification is explicit; the excluded +infinity case has
no finite optimizer value. In that case every decomposition has value +infinity
by Fenchel's inequalities, so the useful finite-attainment assertion is what is
retained. There are no exponent endpoints or dimensions silently excluded.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| Universe u and E : Type u | typing | Carrier for the source space. |
| NormedAddCommGroup E | standing | Normed additive group underlying the normed vector space. |
| NormedSpace real E | standing | Real scalar structure and compatible norm. |
| CompleteSpace E | ruled (plan.md section 7, Restricted statements and project lemmas) | Explicit Banach restriction in Statement and Fidelity. |
| f : E -> EReal | source | First extended-real convex function. |
| g : E -> EReal | source | Second extended-real convex function. |
| hf : IsProper f | source | Source excludes -infinity and common domain is nonempty. |
| hf.1 : forall x, f x != bottom | source | Source codomain excludes -infinity everywhere. |
| hf.2 : exists x, f x != top | source | Follows from the source common-domain point. |
| hg : IsProper g | source | Same source properness for g. |
| hg.1 : forall x, g x != bottom | source | Source codomain excludes -infinity everywhere. |
| hg.2 : exists x, g x != top | source | Follows from the source common-domain point. |
| hfc : ConvexOn real (dom f) (toReal composed with f) | source | Convex effective domain and convex finite values. |
| hgc : ConvexOn real (dom g) (toReal composed with g) | source | Same convexity for g. |
| hfl : LowerSemicontinuous f | ruled (plan.md section 7, Restricted statements and project lemmas) | Disclosed Gamma_0 restriction. |
| hgl : LowerSemicontinuous g | ruled (plan.md section 7, Restricted statements and project lemmas) | Disclosed Gamma_0 restriction. |
| hCQ : exists x, f x < top and g x < top and ContinuousAt g x | source | Source qualification after exchanging summands. |
| x in hCQ | source | One existential common-domain continuity point. |
| f x < top in hCQ | source | Membership in dom f. |
| g x < top in hCQ | source | Membership in dom g. |
| ContinuousAt g x in hCQ | source | Continuity at that point. |
| p : StrongDual real E | source | Arbitrary continuous real linear functional. |
| hp : conjugate (f+g) p < top | ruled (plan.md section 7, Restricted statements and project lemmas) | Explicit finite-attainment restriction; infinite case discussed above. |
| q : StrongDual real E in conclusion | source | Existential dual decomposition/minimizer. |

IsProper is a conjunction, not a structure with additional hidden fields. Its
universally and existentially bound points range over all E, as listed above.
There are no other project bundles in the statement. StrongDual is the continuous
linear dual, not a claim identifying an L-infinity dual with L1.

## Note-to-Lean and definitions

The solution at lean/AnalysisBase/Convex/Calculus.lean:310–321 and challenge
at Challenges/AnalysisBase/Convex/Calculus.lean:44–55 have the same signature.
The challenge imports only Spec.Convex.Basic. The solution invokes the more
general conjugate_sum_attained_of_continuousAt; the three extra assumptions are
not used by that invocation, exactly as Fidelity says. No rebuild or kernel
verification was performed in this statement audit.

Definition checks for the three project definitions in Spec/Convex/Basic.lean:

- Body: PASS. IsProper excludes bottom everywhere and requires a non-top value;
  conjugate is the supremum of p(x)-f(x); infConvolution is the infimum of
  f(y)+g(x-y), with explicit top-dominant addition.
- Carrier/type: PASS. EReal permits both infinities, while properness supplies
  precisely the source's smaller input codomain. The dual is continuous and real.
- Representative independence: PASS. These are actual functions and functionals,
  with no quotient representative selection.
- Characterization: PASS in this theorem. Substitution y=p-q changes the infimum
  formula into the note's f*(p-q)+g*(q). Both conjugates exclude bottom, so the
  guarded addition equals ordinary extended addition on every decomposition.
- Arbitrary choice: PASS. Complete-lattice infima and suprema have their specified
  order meanings; neither definition chooses an optimizer or a fallback value.
  The infinity guard is documented in docs/SPEC_CHANGES.md, 3 November 2026,
  entry for infConvolution. No ambiguous infinity arithmetic occurs here.

ConvexOn includes convexity of the effective domain, not merely an inequality
on selected finite points. On that domain, properness ensures toReal is the
actual finite value, never the zero fallback at an infinity. Continuity into
EReal at a finite value implies a neighborhood of finite values: pull back a
bounded open interval around that value. On that neighborhood it is ordinary
real continuity. Thus ContinuousAt is not merely continuity within the domain,
which would be too weak. LowerSemicontinuous uses the order topology and has
the usual sublevel-set meaning.

## Independent mathematical check and witness dependence

Set H(x)=f(x)-p(x). The qualification for H and g is unchanged, and H is convex
and proper. Their primal infimum is -(f+g)*(p). The common-domain point bounds
this conjugate below by a finite number, and hp bounds it above, so the primal
value is real. Fenchel–Rockafellar gives a maximizing q with value
-H*(-q)-g*(q). Since H*(-q)=f*(p-q), negation gives the first equality.
For any r, the two Fenchel inequalities give
(f+g)*(p) <= f*(p-r)+g*(r); the attaining q gives the reverse inequality
for the infimum. This proves both equalities without completeness or lower
semicontinuity and explains why adding those disclosed assumptions is safe.

The existential q may depend on E, f, g and p. There is no uniqueness,
uniformity, norm bound, or simultaneous choice assertion. It does not require
a primal minimizer. These dependencies match the source. Equality with both
the decomposition value and the infimum really asserts minimization, rather
than just an arbitrary decomposition or a weak inequality.

## Vacuity, junk values, readability, and warnings

A concrete non-vacuity example is E=real, f=g=0, p=0. All assumptions hold,
the sum conjugate at zero is zero, and q=0 attains the infimum zero. This is a
mathematical witness, not a separately compiled Lean test. It also works in the
zero-dimensional Banach space; no positive-dimension hypothesis is needed.

The qualification ensures the sum is proper. Every conjugate is bounded below
by evaluation at a finite-domain point, hence is never bottom. Consequently
neither top+bottom nor a false finite value produced by toReal enters the target.
There are no integrals, derivatives, division, compact-support predicates, weak
subsequence extractions, or unsupported vector-valued dual identifications.
All hypotheses have their standard convex-analysis meanings. The Banach-space
generality serves the stated duality applications; it is narrower than the source,
not an unexplained generalization. The target contains the substantive attained
conjugacy formula rather than a proof-internal lemma in its place.

Running `python3 tools/mfg.py coherence` read-only reported:

- FAIL: book/AnalysisBase/Convex/Conjugate-Sum.tex does not match its note.
- FAIL: docs/ledger.csv is out of date.
- Five unrelated proved-but-open task warnings (two FGU, two GPSM15, one GPSM16).
- An aggregate notice that 426 upstream declarations have no note.

It printed no argument-free Prop warning for this statement. Inspection of the
three project definitions likewise finds no hidden fixed proposition. The two
coherence failures concern generated records; they are not evidence of a false
statement and were not repaired because this task permits only this comparison.
