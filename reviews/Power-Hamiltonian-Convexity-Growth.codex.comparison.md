# Fidelity comparison: power Hamiltonian convexity and growth

Auditor: codex. Date: 2026-12-10.

## Source premises recorded before reading the note or Lean

The primary source is Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
Example 2.12, in `literature/books/Tran2021/chapter2-HJ.tex:475`.
The source's formula is H(x,p) = |p|^m + V(x), for every x,p in R^n,
with V bounded and uniformly continuous. The exponent m is a real exponent;
the example prints no explicit positive-exponent hypothesis. It asserts that
p-convexity holds if and only if m >= 1; for m > 1, uniform superlinearity
holds; for m = 1, coercivity holds but uniform superlinearity does not.
The adjective subquadratic covers m < 2, superquadratic m > 2, and quadratic m = 2.
The usual finite, positive Euclidean dimension is understood. Every x and every
momentum p is quantified, and uniform growth must hold over all x, not separately
at each x. The source's superlinearity definition at lines 464-471 is
lim_{|p| -> infinity} inf_x H(x,p)/|p| = +infinity: equivalently, for every real
slope a there is a radius R (depending on H and a, but not on x or p) such that
H(x,p)/|p| >= a whenever |p| >= R.

The section's opening assumptions also list C^1 regularity, bounded uniform
continuity on momentum balls, and convexity of a general Hamiltonian. These
cannot be premises for every case of this example: the example itself tests
convexity and includes m = 1, for which |p| is not differentiable at zero. Its
own explicit premise is V in BUC, and it illustrates which of those opening
conditions each exponent satisfies. In particular, the omitted range of m
requires checking: at m = 0 the usual 0th-power convention makes H constant
in p and hence convex, contrary to the printed iff. This source issue has
been identified before inspecting any formalization.

## Verdict and scope

Verdict: PASS

The note correctly states all five formal conclusions, discloses the restriction
of the convexity equivalence to positive exponents and positive dimension, and
explains the harmless weakening from BUC potentials to bounded potentials.
The restricted equivalence satisfies the restricted-statement rule in `plan.md`
section 7; it must not count as unrestricted coverage of the printed equivalence.
No counterexample exists to the audited restricted statement. There is a source
counterexample, detailed below, which the note already acknowledges.

The citekey is present in `bibliography/mfgv10_nn.bib:16356`; the registered source
is the author's local LaTeX and PDF, not a verified publisher edition. I checked
the primary LaTeX, including the notation appendix and the preceding definition
of uniform superlinearity. I did not read another system's comparison.

## Source against note

Item 1 in the Statement explicitly imposes n >= 1 and m > 0. Its Fidelity section
expressly says that the book does not state the exponent restriction and that
the note proves less. This is an authorized restricted case, not a silent change
to Example 2.12. At m = 0, V = 0 and n = 1, H(p) = 1 under the continuous
zeroth-power convention, which is convex although m >= 1 is false. At n = 0
there is one momentum, and every real-valued function is convex; hence positive
dimension is also necessary for the iff. The source notation appendix says
n is a natural number without resolving whether 0 belongs to that convention.
The explicit n >= 1 restriction removes that ambiguity.

For a fixed x, V(x) is just a constant added to the function of p, so convexity
does not require any regularity or boundedness of V. For growth, |V| <= C is
enough: neither a modulus of continuity nor differentiability of V occurs.
This generalization is suitable for the concrete Euclidean Hamiltonians of
`plan.md` section 14. A proof for arbitrary bounded V is given below, rather
than inferred solely from the existing Lean proof. Allowing n = 0 in the two
positive growth claims adds the conventional vacuous case of growth outside
large balls; it does not remove their nonvacuous content for n >= 1.

The note covers both superlinearity formulations, the m = 1 coercivity endpoint,
and the failure of superlinearity there. The source's subquadratic/quadratic/
superquadratic vocabulary asserts no extra analytic theorem and is explicitly
excluded as terminology. No endpoint m = 1 is discarded. The m = 0 exclusion
is justified by a counterexample to the iff; negative exponents do not define
finite real powers continuously at the origin.

Record-hygiene finding: the Fidelity section correctly says that no existing
entry of `paper_registry/misprints/Tran2021.md` concerns Example 2.12. However,
its explicitly identified missing exponent range is a substantive source
problem and should be recorded there and as a finding in
`paper_registry/Tran2021.toml`, under the project's misprint rule. The concrete
counterexample is n = 1, m = 0, V = 0 above. I have not changed those files,
because this audit authorizes only this comparison. This missing registry entry
does not make the clearly disclosed restricted mathematical statement false
or add an unclassified hypothesis.

## Note against Lean and challenge

All five signatures appear in
`lean/PDEBase/HamiltonJacobi/MechanicalHamiltonian.lean` at lines 128, 174, 206,
230 and 252, respectively. Their counterparts in
`Challenges/PDEBase/HamiltonJacobi/MechanicalHamiltonian.lean` are at lines 63,
73, 84, 98 and 111. I compared them directly: the binders, inequalities,
strictness of m > 0 versus m > 1, infima, filters and negation are identical.
The JSON challenge configuration names all five declarations. The challenge
imports Mathlib and a Spec module, not its solution.

The formal norm is the Euclidean norm on `EuclideanSpace ℝ (Fin n)`, as required
by the source. Real exponentiation is used, not natural-number power.
`ConvexOn ℝ Set.univ` gives convexity on all momenta. The theorem fixes x before
testing convexity, exactly as the source does. The quantified growth theorem
puts the existential radius after K and before x,p, so the radius is uniform
in both x and p. `Filter.comap norm Filter.atTop` means precisely eventual
truth outside all sufficiently large momentum balls. Negating the m = 1 limit
asserts failure of the entire uniform-superlinearity condition, not merely
failure of one estimate for a preassigned radius.

## Binder and hypothesis table

Rows shared by several declarations explicitly identify every occurrence.
The five audited signatures use no project-defined structure or bundle, so
there are no hidden project fields to unpack.

| Binder or hypothesis | Classification | Mathematical meaning and justification |
|---|---|---|
| `n : ℕ`, in all five declarations | source | Finite Euclidean dimension; n = 0 cases are examined below. |
| `hn : 1 ≤ n`, in convexity iff and non-superlinearity | ruled (plan.md, section 7, Restricted statements and project lemmas) | Explicit positive-dimension restriction, stated and justified in the note. |
| `V : EuclideanSpace ℝ (Fin n) → ℝ`, in convexity iff | ruled (plan.md, section 14, The setting) | Arbitrary potential; its value at fixed x is only an additive constant. Proof below. |
| `x : EuclideanSpace ℝ (Fin n)`, in convexity iff | source | Arbitrary fixed position, universally quantified outside the iff. |
| `m : ℝ`, in convexity iff | source | Real power exponent. |
| `hm : 0 < m`, in convexity iff | ruled (plan.md, section 7, Restricted statements and project lemmas) | Disclosed restriction of the source's false unrestricted iff. |
| Lambda momentum `p : EuclideanSpace ℝ (Fin n)` inside the convexity statement | source | All momenta in the domain of the convex function. |
| `V : EuclideanSpace ℝ (Fin n) → ℝ`, in both superlinearity theorems and both m = 1 theorems | ruled (plan.md, section 14, The setting) | Only boundedness is required; removal of uniform continuity is justified by the estimates below. |
| `hV : ∃ C, ∀ x, abs (V x) ≤ C`, in the four growth declarations | source | The boundedness part of V in BUC, with a bound uniform in x. |
| Existential `C : ℝ` inside each `hV` | source | One global bound for this V; it is not quantified after x. |
| Universal `x : EuclideanSpace ℝ (Fin n)` inside each `hV` | source | The potential bound holds at every position. |
| Inequality `abs (V x) ≤ C` inside each `hV` | source | Ordinary two-sided boundedness. Nonnegativity of C follows by taking x = 0. |
| `m : ℝ`, in the two superlinearity declarations | source | Arbitrary real exponent in the specified range. |
| `hm : 1 < m`, in the two superlinearity declarations | source | Exactly the strict superlinear range in Example 2.12. |
| Universal `K : ℝ` in quantified superlinearity | source | Arbitrary prescribed growth slope. |
| Existential `R : ℝ` in quantified superlinearity | source | A sufficiently large radius chosen after K and before all x,p. |
| Universal `x : EuclideanSpace ℝ (Fin n)` in quantified superlinearity | source | Uniformity in position. |
| Universal `p : EuclideanSpace ℝ (Fin n)` in quantified superlinearity | source | Every momentum beyond the radius. |
| Hypothesis `R ≤ ‖p‖` in quantified superlinearity | source | The outside-large-balls condition. |
| Lambda momentum `p` in the quotient-limit theorem | source | The momentum tends to infinity in norm. |
| Infimum index `x` in the quotient-limit theorem | source | The infimum over all positions in the source definition. |
| Lambda momentum `p` in the m = 1 coercivity theorem | source | The momentum tends to infinity in norm. |
| Infimum index `x` in the m = 1 coercivity theorem | source | Uniform coercivity over all positions. |
| Lambda momentum `p` in the m = 1 non-superlinearity theorem | source | The same momentum filter as in the positive superlinearity claim. |
| Infimum index `x` in the m = 1 non-superlinearity theorem | source | The same infimum over positions as in the source definition. |

There are no excess assumptions. The standard instances supplying the real
Euclidean norm, vector-space structure, order, and topology are typing data
fixed by these types, not additional hypotheses on the mathematical objects.

## Independent proof sketches and dependence of witnesses

For m >= 1, the norm is convex and r -> r^m is increasing and convex on
nonnegative reals, so their composition is convex. Addition of V(x) preserves
convexity for any V. For 0 < m < 1 choose a unit vector e, which exists because
n >= 1. The midpoint inequality at 0 and 2e would require
1 <= 2^(m-1), which is false. The unit vector may depend on n only; it introduces
no analytic assumption and its choice does not enter the theorem's conclusion.

For m > 1, take a bound C >= 0 for |V| and any K. Set
A = max(K,0) + C + 1 and R = max(1, A^(1/(m-1))). If r = |p| >= R, then
r^(m-1) >= A and
r^m + V(x) >= A r - C >= K r. Thus R may depend on K,m and a global bound
for V; it does not depend on x,p. This is exactly the source's uniformity and
also establishes the permitted removal of uniform continuity. Replacing R by
max(R,1) makes division by r legitimate and gives the infimum-limit formulation.
Conversely, the infimum-limit estimate implies each individual estimate by
the defining order property of the real infimum. There is no unintended
constant required to be independent of the chosen potential.

At m = 1, inf_x H(x,p) >= |p| - C, so for each target level K one can choose
R = K + C (or max(1,K+C)). The radius depends only on K and the potential bound.
For |p| >= 1 the infimum of H(x,p)/|p| is at most its value at x = 0, which is
at most 1+C. In dimension n >= 1, vectors r e exist for arbitrarily large r,
so a limit to +infinity would eventually force the same quantity above C+2,
a contradiction. This proves non-superlinearity without requiring any regularity
of V. These are the full advertised conclusions, not lemmas standing in for them.

## Vacuity, junk values, definitions, and known traps

Nonvacuity: n = 1 and V = 0 satisfy all potential and dimension assumptions;
m = 2 realizes the superlinear case and m = 1 the linear endpoint. For the
negative convexity direction, m = 1/2 provides a concrete admissible case.
At n = 0 the norm is constantly zero and the norm-at-infinity filter is bottom:
the two positive limit conclusions are the ordinary vacuous large-radius
statements on a bounded singleton. The quantified form also holds vacuously
with R = 1. This optional degenerate extension is not used to establish the
nonvacuous conclusions: the two claims that fail in zero dimension explicitly
require n >= 1. No contradictory hypotheses or nullary project propositions
are present.

For each fixed p the family over x is nonempty (x = 0 exists) and bounded below
by |p|^m - C, or |p| - C. For the quotient with |p| > 0, it is bounded below
by (|p|^m - C)/|p|. Thus every infimum used in the asymptotic assertions is a
genuine real greatest lower bound, not the arbitrary conditional-infimum
fallback. At p = 0 Lean's quotient by zero is 0; the whole family is then
constant zero, so the infimum is still genuine. This value is immaterial to
the large-norm limit. The proof of the quotient theorem explicitly works
beyond max(R,1). The exponent denominator m-1 in the witness is positive.
Real powers at zero are ordinary 0 for all exponents used by the theorems;
the troublesome m <= 0 range is not part of the convexity claim. No integral,
derivative, quotient representative, or chosen minimizer enters any target.

For the formula H(x,p) itself, body: PASS (exactly |p|^m+V(x)); carrier/type:
PASS (real-valued on the specified Euclidean product in the audited exponent
ranges); independence of representatives: PASS (points and potentials are
ordinary functions, with no quotient); characterization: PASS (no opaque
predicate replaces convexity or uniform growth); arbitrary-choice dependence:
PASS (the Hamiltonian is explicit, and real infima are genuine as just checked).
There is no project-defined bundle in these signatures, despite the broader
file importing Lagrangian definitions for its other, unaudited examples.

Readability: every hypothesis translates directly into finite-dimensional
Euclidean mathematics and ordinary boundedness. No use is made of compact
support on restricted measures, L-infinity duality, weak subsequences in L1,
or a missing target-space completeness hypothesis. The vector space is the
concrete finite-dimensional Euclidean space throughout.

## Mechanical checks

The read-only `mfg.py coherence` run reported no statement-closure warning for
this note, including no argument-free Prop-valued definition. The global
command exited unsuccessfully because generated book pages for
Discounted-Value-Function, Front-Propagation-Constant-Speed, and
Maximal-Subsolution-With-Vertex were stale; these are unrelated to the five
power-Hamiltonian targets. Its upstream-note advisory concerned 436 missing
upstream notes globally and was not a mathematical warning for these statements.
No generated pages, source, note, challenge, registry or audit records were
changed. This is a fidelity review, not a fresh kernel replay or build.

Form validation: `mfg.py audit-form` was run on this comparison with the required
tools and accepted its verdict and binder table.

