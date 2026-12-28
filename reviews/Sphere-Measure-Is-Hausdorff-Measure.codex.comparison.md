# Fidelity comparison: Sphere-Measure-Is-Hausdorff-Measure

Auditor: codex. Date: 2026-12-17.

## Source reconstruction, written before reading the note or Lean

Source inspected: `literature/books/foundations/EvansGariepy2015.pdf`,
Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised
edition, Definition 2.1 and remarks (printed pp. 81–82), Theorem 3.11
(printed p. 139), and Theorem 3.12 (printed p. 140, PDF page 156).
The formula on p. 140 was also checked visually in a rendered page.
The source copy is in the main checkout's literature library; this worktree
has no literature directory.

The source works in Euclidean real space R^n, with its Euclidean norm and
Lebesgue measure. The polar-coordinate application has positive integral
ambient dimension n: its preceding coarea theorem has n >= m, with m = 1
for the radial function. B(r) is the origin-centered ball, and its boundary
for r > 0 is the Euclidean sphere of radius r.

Definition 2.1 quantifies over every A subset of R^n, every real exponent
0 <= s < infinity, and every scale 0 < delta <= infinity. It defines H^s
by the limit as delta decreases to zero of covering costs
sum_j alpha(s) (diam C_j / 2)^s, with
alpha(s) = pi^(s/2) / Gamma(s/2 + 1). This is normalized Hausdorff measure,
not the unnormalized sum of powers of diameters. The remarks identify
alpha(n) with the volume of the unit n-ball and this normalization with
ordinary surface area in integral dimension.

Theorem 3.12 universally quantifies over real-valued Lebesgue-integrable
functions g on R^n. Its conclusion is
integral g dx = integral_(0,infinity) (integral_(boundary B(r)) g dH^(n-1)) dr.
It also asserts the radial derivative formula for Lebesgue-almost every
r > 0. There is no arbitrary angular measure or unspecified multiplicative
constant in this formula. The preceding Theorem 3.11 supplies summability
of the fiber restrictions almost everywhere. The norm map's derivative is
used only away from the origin.

The source does not name Mathlib's `sphereMeasure` or `toSphere`, nor does
Theorem 3.12 print an equality identifying a separately constructed angular
measure. Any such equality must be identified as a project bridge and
justified independently, rather than presented as the literal theorem.

## Source against note

The note is correctly tagged `project-lemma`. Its Statement, Why it matters,
Fidelity, and References all distinguish this bridge from the book's
Theorem 3.12. The citation key `evansgariepy2015` resolves to the revised
2015 edition in `bibliography/mfgv10_nn.bib`; the cited theorem, page, and
"Polar coordinates" anchor agree with the inspected source. No claim that
this lemma alone formalizes all of Theorem 3.12 is made.

The additional normalization check is Theorem 2.5, printed p. 91: H^d is
Lebesgue measure on R^d. This agrees with the note's convention. There is
no probability normalization: the unit sphere has mass n alpha(n), not 1.
The project-lemma ruling in `plan.md`, section 7, permits this unpublished
bridge with an independent proof sketch, supplied below. No source premise
on an integrand is silently removed: the bridge is an equality of measures,
not the source's integral theorem with its integrability hypothesis omitted.

## Binder and hypothesis table

The target is at
`lean/AnalysisBase/GeometricMeasure/PolarCoordinatesSphere.lean:264` and
`Challenges/AnalysisBase/GeometricMeasure/PolarCoordinatesSphere.lean:50`.

| Binder or hypothesis | Classification | Meaning and justification |
| --- | --- | --- |
| `{n : ℕ}` | standing | Arbitrary finite integral Euclidean ambient dimension. |
| `[NeZero n]`, including its sole field `NeZero.ne : n ≠ 0` | standing | The positive-dimensional setting of the radial coarea application; equivalent to n >= 1. The note explicitly explains the omitted trivial zero-dimensional bridge case. |
| `{r : ℝ}` | ruled (plan.md, section 7, project-lemma ruling) | Arbitrary radius in the independently justified bridge; this is an all-radii measure identity, not an almost-everywhere assertion copied from the source. |
| `hr : 0 < r` | ruled (plan.md, section 7, project-lemma ruling) | Positive radius for invertible positive dilation. The excluded endpoint can fail, as checked below. |
| Lambda binder `u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` | typing | Argument of the pushforward map on the angular measure's carrier, rather than an extra hypothesis on the theorem. |
| Subtype value `u.val : EuclideanSpace ℝ (Fin n)` | typing | The vector underlying a point of the unit sphere. |
| Subtype property `u.property : u.val ∈ Metric.sphere 0 1` | typing | Exactly the unit-sphere carrier condition, equivalently norm u.val = 1; not an additional restriction on an arbitrary ambient vector. |

These are all four outer binders and the inner map binder, with the relevant
bundle fields exposed. There is no project-defined structure or predicate in
the statement. `𝔼 n` is local notation for `EuclideanSpace ℝ (Fin n)`.
The Euclidean norm, Borel measurable spaces, scalar action, finite-dimensional
instances, and Lebesgue volume are fixed canonical instances, not additional
universally quantified inputs. In particular this is not a theorem about
an arbitrary norm or an arbitrary Haar normalization.

## Note against Lean and the challenge

The handwritten Statement matches the target: for every positive-dimensional
Euclidean space and every positive r, normalized H^(n-1) restricted to the
sphere centered at zero equals r^(n-1) times the pushforward of the unit
sphere measure under u -> r u. Both sides are measures on the ambient
Euclidean space, not measures on different subtypes. The map explicitly
coerces u to the ambient space before scaling. Equality holds as measures,
so testing arbitrary Borel ambient sets gives the intended intersection
with the sphere on the left and preimage under dilation on the right.

Natural subtraction `n - 1` is the correct codimension-one exponent because
`NeZero n` implies n >= 1. `ENNReal.ofReal (r ^ (n - 1))` is the ordinary
strictly positive, finite scaling coefficient here. The scalar multiplies
the pushed-forward measure, not its argument or the radius twice.
The unit-sphere case r = 1 is included, as is n = 1.

The production and challenge signatures agree textually after notation
expansion in their existing exports; their exported statement digests also
agree. Direct inspection of both source signatures confirms this. The
challenge imports only Mathlib and uses no production wrapper. Its `sorry`
is the target placeholder, not an assumption imported by the production
proof. This audit uses the existing compiled export as corroboration and
does not claim a fresh kernel replay or rebuild.

## Definitions, normalization, and choices

Although the audited item is a theorem, its two measures merit the five
separate definition checks required by section 7.

- Body: PASS. `Measure.toSphere`, in
  `.lake/packages/mathlib/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean:52`,
  pulls volume back through radial coordinates on nonzero vectors, restricts
  radii to (0,1), projects onto the unit sphere, and multiplies by finrank.
  `toSphere_apply'` at line 66 proves exactly the cone formula in the note.
  Here finrank is n. `Measure.euclideanHausdorffMeasure`, in
  `.lake/packages/mathlib/Mathlib/Geometry/Euclidean/Volume/Measure.lean:68`,
  is a dimension-dependent positive finite scalar times metric Hausdorff
  measure, normalized against volume on the model Euclidean d-space.
- Carrier/type: PASS. The angular measure lives on the actual unit-sphere
  subtype; normalized Hausdorff measure and the final pushforward live on
  EuclideanSpace R (Fin n) with its Borel measurable structure. The intrinsic
  Euclidean metric is used, not the sup metric on a raw function space.
- Independence of representatives: PASS. Sphere points are a subtype, not
  a quotient requiring a chosen representative. The coercion is canonical.
  No equivalence class representative enters either side.
- Characterization: PASS. `EuclideanSpace.euclideanHausdorffMeasure_eq_volume`
  at the same Mathlib file, line 187, fixes the normalization on R^d.
  Both this measure and the source's H^d are scalar multiples of the same
  diameter-based Hausdorff measure; Theorem 2.5 fixes their scalar to be
  identical by evaluation on a set of finite positive volume in R^d.
  This scalar depends only on d and therefore gives the source normalization
  also in the ambient R^n. Thus agreement is not merely an arbitrary measure
  that happens to agree with volume in one unrelated case. The degree-zero
  identity at line 82 gives H^0, hence counting measure, as needed for n = 1.
- Arbitrary choice/junk dependence: PASS. The upstream Haar scalar uses
  classical choice and has a fallback outside locally compact spaces
  (`Mathlib/MeasureTheory/Measure/Haar/Unique.lean`, under
  `.lake/packages/mathlib/`). The model space R^d is finite-dimensional and
  locally compact, so that fallback is inactive. The scalar is uniquely
  determined: its integral-ratio characterization has a nonzero denominator
  for a nonnegative compactly supported continuous test function positive
  at the origin. Thus different choices cannot change the measure.
  Radial coordinates are an explicit homeomorphism on nonzero vectors
  (`Mathlib/Analysis/Normed/Module/Ball/RadialEquiv.lean`, under the same
  dependency directory); division by the norm only occurs where it is
  positive. Neither measure is an unconstrained existential witness.

## Independent mathematical proof sketch and dependencies of constants

Fix n >= 1 and a Borel set S in the unit sphere, and regard S as an ambient
Borel set using the closed subtype inclusion. Its open truncated cone
C = {t u : 0 < t < 1, u in S} is Borel: away from zero it is the preimage
of S under the continuous radial projection, intersected with 0 < norm x < 1.
It is bounded, hence has finite Lebesgue measure. By definition,
sigma(S) = n volume(C).

Apply the scalar coarea formula to the globally 1-Lipschitz norm function
on C. Every x in C is nonzero, so its derivative has norm 1. For 0 < t < 1,
the slice is t S; outside that interval it is empty. Hausdorff scaling gives
H^(n-1)(t S) = t^(n-1) H^(n-1)(S). Nonnegative integration therefore gives
volume(C) = H^(n-1)(S) integral_0^1 t^(n-1) dt
          = H^(n-1)(S) / n.
The integral equals the positive finite number 1/n, including n = 1.
These equalities remain legitimate in extended nonnegative reals and imply
finiteness of the surface measure here; no infinity-minus-infinity or
zero-times-infinity cancellation is used. Multiplying by n identifies
sigma(S) with H^(n-1)(S).

For an arbitrary Borel ambient set B and r > 0, take
S = {u in the unit sphere : r u in B}. Its ambient image is
r^(-1)(B intersect sphere(0,r)). Hausdorff scaling then yields
r^(n-1) sigma(S) = H^(n-1)(B intersect sphere(0,r)).
The dilation is continuous, so its pushforward has exactly these values.
Equality on every Borel B proves equality of measures. This is also the
substance of the inspected production proof at lines 168–297.

There are no existential constants or witnesses in the conclusion.
The coefficient r^(n-1) depends exactly on n and r; the Haar normalization
of H^(n-1) depends only on n-1, and sigma depends only on the canonical
Lebesgue measure in dimension n. No coefficient depends on the tested set B,
on an integrand, or on a choice of chart. This matches the intended bridge
and the normalization in the source.

## Vacuity, endpoints, weak targets, and known traps

The hypotheses are satisfiable: n = 1 and r = 1 meet them. More substantively,
for any r > 0 in dimension one the angular measure has mass one at each of
-1 and 1, and both sides are unit atoms at -r and r. In dimension two the
whole sphere has mass 2 pi r on both sides. Thus this is not an equality
of zero measures caused by an empty carrier or impossible hypothesis.

The endpoint r = 0 is genuinely unavailable uniformly in dimension: for
n = 1 the left side is H^0 restricted to {0}, of mass one, whereas the
right side has coefficient 0^0 = 1 and collapses both unit-sphere atoms to
zero, of mass two. For n = 0 and r > 0 both spheres are empty, so the
bridge is trivially true; the note explicitly acknowledges omitting that
trivial case and uses the positive-dimensional setting of its intended
polar-coordinate application. No valid nontrivial endpoint is concealed.

No derivative or Bochner integral occurs in the target, so no default zero
for a nonexistent derivative or a nonintegrable integral can prove it.
In the proof sketch the norm derivative is evaluated away from zero, the
only radial inverse uses a positive radius, and the scalar integral is
finite. `Measure.map` is not its nonmeasurable-map zero fallback: the map
u -> r u is continuous and measurable, as the production proof explicitly
establishes at lines 270–272. The sphere being restricted to is closed.

The target is the full equality of angular and Hausdorff measures on every
positive-radius sphere, not just equality of their total masses or a
radial-function test. It serves the concrete purpose of converting the two
polar integration formulas. Its restriction to origin-centered spheres is
explicit in the note and both signatures. The compact-support-on-restricted-
domain, L-infinity duality, vector-target, and weak compactness traps in
section 7 do not arise in this measure identity. The auxiliary compactly
supported function used to characterize a Haar scalar is on the whole
model Euclidean space, not an alleged C_c function on an open restricted
domain. Every mathematical hypothesis is readable as a dimension, radius,
or carrier condition.

## Mechanical checks

`mfg.py coherence` emitted no fixed-Prop or other statement-specific warning.
The production export's `local_closure` consists only of this theorem and
its `statement_deps` list is empty: there is no project bundle with hidden
fields and no argument-free proposition supplying the conclusion.

`mfg.py coherence --upstream` identifies five upstream definitions used here
that still lack their own notes: `Measure.euclideanHausdorffMeasure`,
`Measure.map`, `Measure.toSphere`, `Metric.sphere`, and `Set.Elem`.
Their mathematical meanings are checked above: normalized Hausdorff measure,
measurable pushforward, cone measure, the metric sphere, and its subtype.
This documentation backlog does not add an assumption or change the target.
The command's sole failure is unrelated:
`book/AnalysisBase/GeometricMeasure/Distance-Function-Gradient-Norm-One.tex`
does not match its own note. Nothing outside the requested comparison was
changed to address it.

No other auditor's comparison or seeded-test fixture was read.

Verdict: PASS

The note accurately presents a project bridge, its definitions have the
source's normalization, every binder is accounted for, and the independent
cone/coarea argument establishes the precise measure identity without
hidden hypotheses, vacuity, or junk values.

Form validation: `mfg.py audit-form` accepted this comparison with PASS.
