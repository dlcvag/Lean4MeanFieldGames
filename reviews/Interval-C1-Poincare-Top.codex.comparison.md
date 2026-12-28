# Fidelity comparison: Interval C1 Poincare endpoint

## Source premises reconstructed before reading the note or Lean

Only citation-location metadata was consulted to locate the source. Brezis,
Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011),
section 8.3, Proposition 8.13, printed p. 218, was checked in
literature/books/foundations/Brezis2011.pdf, together with the definition of
W_0^{1,p} and Theorem 8.12 on p. 217. The bibliography key ends in 2010,
but its actual year field is 2011, correctly matching the book.
The standing range in section 8.3 is 1 <= p < infinity. I=(a,b) is a
nonempty bounded open real interval. W_0^{1,p}(I) is the W^{1,p} closure
of compactly supported C1 functions; equivalently its continuous trace
vanishes at both endpoints. For each such I there exists C depending on
its length such that for every u in W_0^{1,p}(I),
||u||_{W^{1,p}} <= C ||u'||_Lp. The norm is the sum of the function and
derivative norms. The proof first uses u(a)=0 and the fundamental theorem
of calculus to obtain ||u||_infinity <= ||u'||_1, then Holder.
The displayed proposition is not an infinity-endpoint theorem for arbitrary
globally C1 functions vanishing only at the left endpoint. That variant
requires an independent argument and must be identified as a project lemma.

## Source against note

The note explicitly identifies this as a project lemma and explains that
Brezis's proposition is for finite p and zero trace at both endpoints. Its title
names the C1 restriction and its Statement imposes only u(a)=0. It does not
misrepresent the full W_0 theorem or the full W^{1,p} norm. The project-lemma tag
is present. Section 7 of plan.md permits such independently justified lemmas;
section 14 calls for this endpoint, and docs/SPEC_CHANGES.md, 29 November 2026,
records the added target. No source misprint was found.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| a : real | source | Left endpoint of I=(a,b). |
| b : real | source | Right endpoint of I=(a,b). |
| hle : a <= b | ruled (plan.md section 7, Restricted statements and project lemmas) | Includes the explicitly stated null-interval extension. |
| u : real -> real | ruled (plan.md section 7, Restricted statements and project lemmas) | Ambient scalar representative of the local C1 function. |
| hu : for every x in Icc a b, ContDiffAt real 1 u x | ruled (plan.md section 7, Restricted statements and project lemmas) | Stated C1 restriction instead of weak Sobolev regularity. |
| x in hu | typing | Bound point of the regularity predicate. |
| x belongs to Icc a b in hu | ruled (plan.md section 7, Restricted statements and project lemmas) | Includes neighbourhood regularity at endpoints. |
| hua : u a = 0 | source | Explicitly used in Brezis's proof; right trace is intentionally unnecessary for this project lemma. |

No project-defined bundles or fields occur. The exponent is fixed at top,
not a free p with suppressed hypotheses. The interpretation as Lebesgue measure
is the source's standing convention, and all normed-space instances are canonical.

## Note against Lean and independent proof

The displayed note signature agrees with challenge lines 62-67. Icc is the
closed real interval and volume.restrict is precisely its Lebesgue measure.
ContDiffAt real 1 at every point gives local C1 neighbourhoods whose union is
the required open neighbourhood; no differentiability outside it is imposed.
deriv u is the ordinary real derivative and ofReal(b-a) is its nonnegative
length because hle rules out negative lengths.

For a<b, continuity of u' on compact [a,b] gives a finite maximum M. Every
relative neighbourhood of each point has positive Lebesgue measure; hence this
maximum equals ess sup |u'|, including at the endpoints. The fundamental theorem
of calculus gives u(x)=integral_a^x u'(t)dt, and therefore
|u(x)| <= (x-a) M <= (b-a) M. Taking essential supremum proves the conclusion.
For a=b, restricted volume is zero and both norms are zero. This independently
proves the project lemma and justifies the changes from Brezis's setting.
The fixed constant is exactly b-a, depending only on the interval, never on u;
there are no existential witnesses or hidden constant dependencies. It is sharp
for u(x)=x-a on every nondegenerate interval. No right-endpoint condition is
needed, as this example also demonstrates.

## Vacuity, definitions, junk values and readability

For arbitrary a<=b, the function u=0 witnesses satisfiability; for a<b the affine
function x-a is a nonconstant witness and attains equality. The bound is not
assumed in hu. The null interval is explicitly handled in the mathematical note.

ContDiffAt implies genuine differentiability at every point of [a,b], so deriv's
zero fallback for nondifferentiable functions is never used on the domain.
Continuity of u and u' on a compact interval supplies AE strong measurability
and finite essential suprema. In the checked Mathlib LpSeminorm/Defs.lean,
eLpNorm returns infinity for non-AE-strongly-measurable functions; that branch
is excluded here. Under the zero measure all functions are AE measurable and
norms are zero. There is no average, division, integral totalization, or 0*infinity
loophole in the target.

No new definition is being audited. The definitions used have the appropriate
body and carrier: ordinary scalar derivatives, restricted Lebesgue measure,
and extended-nonnegative-real L-infinity seminorms which are finite here.
The norms are invariant under AE equality; the derivative belongs to the given
C1 representative, and no arbitrary representative selection or Classical.choose
is assumed. Each hypothesis is ordinary readable mathematics. This is a sharp
endpoint estimate on its disclosed class, not a weak auxiliary fact presented
as the complete source theorem.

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
