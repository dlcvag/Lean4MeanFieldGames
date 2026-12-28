# Fidelity comparison: Interval-Dirichlet-Classical-Regularity

Auditor: codex (OpenAI). Date: 2026-11-28. Independent re-audit.

## Source premises reconstructed before reading the note or Lean

The citation locator alone was consulted to find the source; the note's Statement,
Lean and challenge have not yet been read at the time of writing this section.
Source: literature/books/foundations/Brezis2011.pdf, Chapter 8, section 8.4,
printed pp. 220-223, especially Proposition 8.16 on p. 222 (PDF p. 237,
visually checked). Canonical key brezisFunctionalAnalysisSobolev2010 has year
2011 in bibliography/mfgv10_nn.bib and matches the book despite its key suffix.

Standing conventions: real-valued functions, I=(0,1), Lebesgue integration,
H^1=W^{1,2}, and H_0^1 the zero-trace Sobolev space. Boundary values of H^1
functions use their continuous representatives. For every alpha,beta in R
and every f in L^2(I), there exists a unique u in H^2(I) with
-u''+u=f on I (almost everywhere for L^2 data), u(0)=alpha, u(1)=beta.
It also minimizes one half the integral of (v'^2+v^2) minus the integral of
fv among all v in H^1 with those traces. In addition, if f is continuous on
the closed interval, that same u belongs to C^2([0,1]), and the equation is
classical. The source defines classical solutions on the closed interval,
not as globally C^2 functions on R. It imposes no conditions on f outside I.

The weak formulation quantifies over every v in H_0^1(I): integral u'v'
plus integral uv equals integral fv. Test functions are not assumed smooth;
compactly supported smooth tests are used to identify weak derivatives.
The solution depends on f,alpha,beta, and not on the test function or a
competitor. Uniqueness concerns the interval solution, not arbitrary values
of an extension outside [0,1]. There are no estimate constants in this clause.
Nonhomogeneous boundary data are already in Proposition 8.16 itself.

## Verdict and source-to-note comparison

Verdict: PASS

This is a faithful, explicitly limited version of the continuous-data classical clause
of Proposition 8.16. The title names continuous right-hand side, and the Statement
makes the global C² realization and interval-only uniqueness explicit. The Fidelity
section expressly excludes the general L² result. This meets the owner's decision of
22 November 2026 in plan.md section 7, “Restricted statements and project lemmas.”
It must not count as coverage of all of Proposition 8.16: H² regularity for general
L² data and energy minimization are not conclusions of this declaration.

There is a minor citation-description imprecision: “combined with nonhomogeneous
boundary values” could suggest an addition to the source, but Proposition 8.16 already
has alpha,beta. This does not change the Statement or warrant failing its fidelity.
The source page, proposition number, local PDF, and canonical bibliography key agree.
The global extension is mathematically harmless, as proved below; no global assumption
on f is smuggled into the theorem. In particular arbitrary behavior of f outside [0,1]
is permitted.

Fingerprint obtained for this audit:
`249b4bb00b745edbe15cd1b864693caf5bc3047248e3d74d411aa3e6bfd502ab`.

## Binder and hypothesis inventory

Every explicit input, existential witness, nested universal binder, and its hypothesis
is listed. There are no project-defined structures or bundles in this signature.
All definitions in the signature are upstream Mathlib definitions; proof-local helpers
such as `clamp01`, `primitive0`, and the restricted-measure abbreviation are not assumptions.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| α : ℝ | source | Arbitrary left boundary value in Proposition 8.16. |
| β : ℝ | source | Arbitrary right boundary value. |
| f : ℝ → ℝ | typing | An ambient representative of the prescribed interval function; no behavior outside [0,1] is required. |
| hf : ContinuousOn f (Icc 0 1) | ruled | Source's continuous-data clause, selected under plan.md section 7, owner's decision of 22 November 2026 permitting disclosed restrictions. |
| u : ℝ → ℝ, existential | source | The solution, represented by an extension; extension justification below. |
| ContDiff ℝ 2 u | ruled | Global realization of closed-interval C² regularity; plan.md section 14, concrete differential-calculus setting, with independent extension proof below. |
| u 0 = α | source | Left trace. |
| u 1 = β | source | Right trace. |
| x : ℝ in the equation for u | source | Every point of the interval. |
| x ∈ Icc 0 1 in that equation | standing | Closed-interval endpoint convention for continuous f,u,u''; interior equation extends by continuity. |
| -deriv (deriv u) x + u x = f x | source | The classical equation, with the correct sign and zeroth-order term. |
| v : ℝ → ℝ | source | Arbitrary H_0^1 test function, via its continuous interval representative. |
| v' : ℝ → ℝ | source | Its weak derivative, represented almost everywhere. |
| ContinuousOn v (Icc 0 1) | standing | One-dimensional H¹ continuous representative; not classical differentiability of v. |
| v 0 = 0 | source | Left zero trace in H_0^1. |
| v 1 = 0 | source | Right zero trace in H_0^1. |
| MemLp v 2 (volume.restrict (Ioo 0 1)) | source | The function lies in L²(I), as required by H¹. |
| MemLp v' 2 (volume.restrict (Ioo 0 1)) | source | The weak derivative lies in L²(I). |
| Universal weak-derivative identity for (v,v') | standing | The defining distributional derivative relation for H¹. |
| φ : ℝ → ℝ | standing | Every test function in that derivative relation. |
| ContDiff ℝ 1 φ | standing | C¹ compactly supported tests, as used on source p. 222. |
| HasCompactSupport φ | standing | Compact support of a test function. |
| tsupport φ ⊆ Ioo 0 1 | standing | Support lies strictly inside I, not merely compact support on a restricted measure. |
| x : ℝ in each integral and derivative integrand | typing | Bound integration variable, not an additional datum or hypothesis. |
| ∫ v φ' = -∫ v' φ | standing | Weak derivative with the correct minus sign. |
| ∫ u' v' + ∫ u v = ∫ f v | source | Weak formulation for every admissible pair, not a chosen test. |
| w : ℝ → ℝ | source | Every competing classical solution. |
| ContDiff ℝ 2 w | ruled | Global representative in the explicitly disclosed uniqueness class; plan.md section 7, owner's decision of 22 November 2026; every interval C² competitor extends, as shown below. |
| w 0 = α | source | Same left boundary value for the competitor. |
| w 1 = β | source | Same right boundary value. |
| x : ℝ in the equation for w | source | Every point where the competing equation is imposed. |
| x ∈ Icc 0 1 in that equation | standing | Same endpoint convention by continuity. |
| -deriv (deriv w) x + w x = f x | source | Same equation, not a stronger global ODE. |
| x : ℝ in the uniqueness conclusion | source | Every point of comparison. |
| x ∈ Icc 0 1 in the uniqueness conclusion | source | Uniqueness of the interval solution; no claim outside the interval. |
| w x = u x | source | Equality of the classical solutions on their source domain. |

The fixed real scalar, standard norm/topology, Lebesgue measure, exponent 2, and interval
(0,1) are source standing conventions, not additional variable hypotheses. The displayed
arrow assumptions sit inside universal test/competitor quantifiers; none is an assumption
of existence, regularity, or uniqueness of the unknown solution.

## Independent mathematical checks and witness dependencies

For continuous f on [0,1], choose the affine lift a(x)=(1-x)alpha+x beta. The source
weak existence theorem gives the homogeneous-boundary weak solution for f-a. Adding
a gives u with the desired traces and weak equation. In distributions u''=u-f;
one-dimensional H¹ functions have continuous representatives, so the right-hand side
is continuous. Integrating this relation twice gives a C² representative on [0,1].
It satisfies the equation in the interior; continuity extends it to both endpoints.
This recovers an actual classical solution, not just a formal identity with `deriv`.

For completeness, the global-realization argument is independent of the Lean proof.
For any C² closed-interval function q, extend it to x<0 by
q(0)+q'(0)x+q''(0)x²/2, and to x>1 by
q(1)+q'(1)(x-1)+q''(1)(x-1)²/2. Values, first derivatives, and second derivatives match
at each endpoint; the resulting function is C² on ℝ. Thus both the existential
solution and every interval C² competitor admit the stated global representatives.
This checks the concrete section 14 representation change rather than presuming a
C² extension theorem. The source equation is not imposed outside [0,1]. The source
solution's H² membership is automatic in this continuous-data case, since its first
two derivatives are bounded on the compact interval, but the general L² theorem
and variational minimization clause remain outside this declaration.

For uniqueness, z=w-u satisfies -z''+z=0 and has zero boundary values. Integration
by parts gives integral(z'²+z²)=0; nonnegativity and continuity force z=0 throughout
the interval. The weak formulation follows by integration by parts for every H_0^1
test. Conversely any H¹ weak solution for these data equals the classical one by
testing their difference in the weak equation. This latter argument supports the
note's explanation about regularity of weak solutions, although the target itself
quantifies uniqueness only over classical solutions.

The chosen global u may depend on alpha,beta and f and on the construction of its
extension. Its restriction to [0,1] depends only on alpha,beta and f on that interval.
It is chosen before v,v',φ,w and cannot depend on any of them. Different exterior
extensions are allowed, and no global uniqueness is claimed. There are no estimate
constants, compactness subsequences, or uniformity claims.

## Note-to-Lean and definitions

Read `lean/PDEBase/Elliptic/IntervalDirichlet.lean:619` and
`Challenges/PDEBase/Elliptic/IntervalDirichlet.lean:60`. The complete theorem signatures
are identical after whitespace normalization. The challenge imports only Mathlib.
The sign of the equation, coefficient of u, boundary data, exponent 2, all three weak
integrals, test-function quantifiers, and interval restriction in the uniqueness
conclusion agree exactly with the note. Global `ContDiff ℝ 2` is stated in the prose;
it is not silently substituted for closed-interval smoothness.

Although this is a theorem audit, the inline H_0^1 representation was checked on all
five definition criteria:

- **Body: PASS.** The L² membership of v and v' plus the integration-by-parts identity
  characterize an H¹ function and its weak derivative. The endpoint conditions give
  H_0^1 on this interval. The tests include smooth compactly supported functions;
  conversely every Sobolev weak derivative obeys the stated C¹ test identity.
- **Carrier/type: PASS.** Ambient functions ℝ → ℝ are restricted to the one-dimensional
  interval for membership and integration. Neither v nor v' must be differentiable
  as an ambient function. The test pair is not a bundled regularity theorem.
- **Representative independence: PASS.** Changing v' on a null set does not change
  L² membership or any integral. An H¹ class has a unique continuous representative
  on [0,1], so its traces are meaningful. Changes outside the interval are immaterial.
- **Characterization: PASS.** In one dimension the distributional relation with
  v,v' in L² yields the absolutely continuous representative
  v(x)=v(0)+∫₀ˣ v'(t)dt. ContinuousOn fixes it pointwise, including endpoints.
  Conversely such a Sobolev representative satisfies the relation. This is exactly
  H_0^1, not just a smooth subset or an unrestricted class of formal pairs.
- **Arbitrary choice: PASS.** No `Classical.choose`, default derivative, or arbitrary
  representative enters the statement's definition of admissibility. Existence of
  u allows nonunique exterior extensions, while the conclusion fixes the unique
  interval solution. No project-defined predicate occurs in the statement closure.

## Vacuity, junk values, readability, and known traps

The data f=0, alpha=beta=0 admit u=0; more generally for an arbitrary affine a,
f=a on [0,1] admits u=a with the corresponding endpoint data. Thus the input
hypotheses are satisfiable beyond one degenerate example. Test pairs include
v(x)=x(1-x), v'(x)=1-2x, and nonzero smooth bumps supported strictly inside (0,1).
The universal test clause is not empty.

`ContDiff ℝ 2 u` and `ContDiff ℝ 2 w` make both successive global derivatives genuine;
`ContDiff ℝ 1 φ` makes `deriv φ` genuine. The symbol v' is a supplied weak derivative,
not `deriv v`. Thus nondifferentiable Sobolev tests are not assigned a zero derivative.

Every integral is an actual integrable expression. On [0,1], u,u',f,v,φ,φ' are
continuous and bounded. The L² assumption on v' gives L¹ on the finite-measure
interval by Cauchy-Schwarz, so multiplying v' by bounded u' or φ is integrable.
The other products are continuous. Lebesgue endpoints have measure zero, so
`volume.restrict (Ioo 0 1)` and the oriented integral `0..1` (with positive orientation)
produce the same integrability conditions and values. Arbitrary finite endpoint
values of v' are harmless. There is no division in the audited target.

The compact-support trap is explicitly avoided by `tsupport φ ⊆ Ioo 0 1` alongside
`HasCompactSupport φ`. No assertion about (L∞)*, L¹ weak compactness, or arbitrary
vector targets occurs. There is no omitted exponent endpoint: this is the H¹/L²
energy problem, not an Lp theorem with a missing p=∞ case. The expanded signature
is long but each assumption has its usual PDE meaning, and the prose presents the
same test class readably. It proves an actual existence/regularity/uniqueness result,
not a preparatory lemma masquerading as one.

The note's excluded-data example is correct: for f the indicator of (1/2,1), a C²
solution would make -u''+u continuous, impossible even with almost-everywhere equality
to that step function on the two adjacent open intervals. This explains the genuine
restriction, not a failure of the audited continuous-data theorem.

## Owner's comments

- **2026-11-28: “Re-audit”.** Addressed by a fresh source-first comparison, a full
  nested-binder inventory, independent extension and uniqueness arguments, and
  explicit checks of weak representatives, interval endpoints, and integral
  nonvacuity. Earlier audits and other systems' comparisons were not consulted.

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` completed successfully: 986 notes, 0 problems.
It emitted no warning for this note or its audited declarations. In particular, no
argument-free Prop-valued definition was flagged in their statement closures.
The five warnings concerned open tasks for FGU-Theorem-Congestion-Growth,
FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold,
and GPSM16-Lemma-Parameters; none concerns this audit. The aggregate notice of
388 upstream declarations without notes is repository-wide and does not identify a
fidelity defect here. Meaning-bearing upstream definitions were inspected directly.

The production/challenge signature comparison was a whitespace-normalized source
comparison, not a new elaboration or kernel replay. No Lean build was run, and this
verdict is a fidelity assessment, not a fresh compilation certificate. No other
system's comparison or seeded expected-verdict fixture was read. Only the two
requested comparison files were written in the repository; no audit, approval,
review-record, or git-writing command was run.
