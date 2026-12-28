# Fidelity comparison: Orthogonal-Hyperplane-Splitting

## Premises recorded before project Lean

No printed source is cited (`sources: []`). The task record
`tasks/ORTHOGONAL-HYPERPLANE-SPLITTING.toml` describes a project lemma, not a
printed theorem. Before opening the note body or Lean, the mathematical
premises are: for every natural d>=1 and every nu in R^d with norm nu=1,
choose orthogonal coordinates on nu-perp, giving an isometry T:R^(d-1)->R^d
with image nu-perp. The coordinate map (w,y)|->w nu+T y is a linear
measure-preserving bijection for ordinary Lebesgue measures. For every
Lebesgue-integrable real f, Fubini gives the integral over R^d as the iterated
integral in these coordinates. The choice T depends on d,nu, not on f. The
change y|->-y preserves transverse measure. In d=1, R^0 has unit point mass,
so the result is still meaningful. This must be justified independently under
plan.md section 7's project-lemma ruling.

The checkout has no `literature/` directory. There are no bibliography keys to
resolve for this note; no fidelity to a printed source is claimed or certified.

## Binder and hypothesis table

Here E_k denotes `EuclideanSpace ℝ (Fin k)`. Repeated w,y binders are listed
by their clause to make the scope of each universal quantifier explicit.

| Binder or hypothesis | Classification |
| --- | --- |
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `hd : 1 ≤ d` | ruled (plan.md section 7, project-lemma ruling) |
| Existential family `emb : E_d → ℝ → E_(d-1) → E_d` | ruled (plan.md section 7, project-lemma ruling) |
| Geometric clause: `ν : E_d` | ruled (plan.md section 7, project-lemma ruling) |
| Geometric clause: `‖ν‖ = 1` | ruled (plan.md section 7, project-lemma ruling) |
| Existential `e : (ℝ × E_(d-1)) ≃ᵐ E_d` | ruled (plan.md section 7, project-lemma ruling) |
| Required `MeasurePreserving e volume volume` | ruled (plan.md section 7, project-lemma ruling) |
| Coordinate-agreement clause: `w : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Coordinate-agreement clause: `y : E_(d-1)` | ruled (plan.md section 7, project-lemma ruling) |
| Projection-identity clause: `w : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Projection-identity clause: `y : E_(d-1)` | ruled (plan.md section 7, project-lemma ruling) |
| Squared-norm clause: `w : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Squared-norm clause: `y : E_(d-1)` | ruled (plan.md section 7, project-lemma ruling) |
| Decomposition clause: `w : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Decomposition clause: `y : E_(d-1)` | ruled (plan.md section 7, project-lemma ruling) |
| Reflection clause: `ν : E_d` | ruled (plan.md section 7, project-lemma ruling) |
| Reflection clause: `‖ν‖ = 1` | ruled (plan.md section 7, project-lemma ruling) |
| Reflection clause: arbitrary `f : E_d → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Reflection clause: `w : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Left transverse integral: `y : E_(d-1)` | typing |
| Right transverse integral: `y : E_(d-1)` | typing |
| Fubini clause: `ν : E_d` | ruled (plan.md section 7, project-lemma ruling) |
| Fubini clause: `‖ν‖ = 1` | ruled (plan.md section 7, project-lemma ruling) |
| Fubini clause: `f : E_d → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Fubini clause: `Integrable f volume` | ruled (plan.md section 7, project-lemma ruling) |
| Pullback integrand: `p : ℝ × E_(d-1)` | typing |
| Ambient integral: `x : E_d` | typing |
| Outer iterated integral: `w : ℝ` | typing |
| Inner iterated integral: `y : E_(d-1)` | typing |
| Euclidean inner products and canonical Lebesgue/product measures | standing |

There is no project-defined structure hidden in these premises. Mathlib's
`MeasurableEquiv` contains a map, inverse, two inverse identities, forward
measurability and inverse measurability. `MeasurePreserving` requires
measurability and equality of the pushed-forward measure with target volume.
They are requested conclusions, not assumptions that already assert Fubini.

## Independent proof and comparison

For every unit nu choose the Householder isometry R_nu with R_nu e_0=nu, and
let S(w,y) be the coordinate concatenation (w,y). Set emb_nu=R_nu S. The
coordinate map is a measurable bijection preserving the standard product
Lebesgue measure, and an orthogonal automorphism preserves Euclidean volume.
This proves existence of e and its measure equality. Inner-product preservation
gives <nu,emb_nu(w,y)>=w, and Pythagoras gives the squared-norm identity.
Linearity yields the decomposition. At w=0 the projection identity makes
the transverse term orthogonal to nu. Surjectivity of e identifies its
w=0 image with the entire hyperplane, not a proper subset.

For reflection, the map R_nu^(-1) R_(-nu) sends e_0 to -e_0 and preserves
e_0-perp. Its restriction induces an orthogonal automorphism T of E_(d-1),
with emb_(-nu)(w,y)=emb_nu(-w,T y). Changing variables by T proves the
transverse integral identity. This uses a genuine invertible measure-preserving
map, so integrability is equivalent on the two sides. For integrable f,
change of variables gives integrability of its pullback, followed by ordinary
Fubini for the stated integral equality. In d=1 the transverse point has mass
one; S and all formulas reduce to w |-> w nu.

The note's four clauses match
`lean/AnalysisBase/Lp/HyperplaneSplitting.lean:435` and
`Challenges/AnalysisBase/Lp/HyperplaneSplitting.lean:36`, including the
unconditional reflection clause and the explicit integrability condition for
Fubini. The challenge imports Mathlib only. The existential family is chosen
before nu,f,w, so it cannot change with the integrand. Each e may depend on
d and nu, but not on f or w. No joint continuity/measurability in nu, canonical
choice, or unique embedding is asserted. The note deliberately promises the
listed properties, not additional linearity of every family satisfying them.
This is a full splitting and integration result, not just a pointwise norm
identity standing in for Fubini.

## Definitions, nonvacuity and totalized integrals

The public signature has no project-defined predicate. The proof uses
`orthoEmbedOrZero` at production line 417. Body: PASS, Householder coordinates
on unit directions and zero elsewhere. Carrier/type: PASS, a family on all
Euclidean vectors. Representative independence: PASS, no quotient or a.e.
choice is used. Characterization: PASS on unit vectors, exactly the domain on
which the note asserts properties. Choice dependence: PASS for this theorem;
values on non-unit vectors are intentionally unconstrained. Every clause is
guarded by norm(nu)=1, and -nu is also unit. Thus the zero branch cannot
satisfy or trivialize any required geometry. On a unit direction a zero map
would contradict the projection identity at w=1 and could not be an equivalence.

The reflection identity is intentionally an equality of totalized Bochner
integrals for arbitrary f, including nonmeasurable or nonintegrable functions.
The note's Fidelity section expressly discloses the zero-for-nonintegrable
convention. This clause alone makes no integrability claim; invertible change
of variables preserves failure of integrability as well as success. The
substantive Fubini clause separately assumes Integrable f and concludes
Integrable of its pullback. Almost every transverse section is integrable;
it does not falsely promise that for every w. These distinctions prevent the
junk-integral trap.

Nonvacuity: d=1, unit nu=1 or -1, with f an interval indicator or a Gaussian,
gives genuine nonzero finite integrals. In arbitrary d use nu=e_0 and a
Gaussian. All measures are the standard ones, including unit point mass in
dimension zero. There is no fderiv, boundary-support, duality or weak-L1
compactness issue. The statement is real scalar and geometrically readable.

## Mechanical checks and verdict

`mfg.py coherence` warns that this note is proved while task
`ORTHOGONAL-HYPERPLANE-SPLITTING` remains `claimed`. That is a workflow record
warning and imposes no mathematical hypothesis. It reports no nullary-Prop
or disguised-theorem warning. The global ledger is stale; neither it nor the
task was modified. No fresh kernel replay is claimed.

Verdict: PASS — the existential scopes, geometric identities and genuine Fubini clause match the note; the non-unit fallback and totalized reflection identity are explicitly limited and harmless.

Validation: `mfg.py audit-form` accepted this comparison. All audited target
signatures match their challenge signatures after whitespace normalization.
