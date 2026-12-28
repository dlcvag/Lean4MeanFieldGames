# Fidelity audit: GU-Classical-Gradient

Auditor: codex (OpenAI), 28 November 2026. Independent comparison; no other auditor's comparison read.

## Source premises recorded before opening the note or Lean

Source: `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`, SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`, cited by `gomesExistenceStructureFirstOrder2026`. Checked the registry pin and bibliography. The local unpinned main.tex differs only editorially in the relevant mathematics (checked by a full diff).

Standing setting (Problem 1 and section 2.1): finite T > 0; spatial flat unit torus of dimension d; Q = (0,T) × torus, with Lebesgue product measure. Functions are real valued unless a spatial vector is specified. H is measurable, continuous in (p,m) and differentiable in p with continuous p-gradient, for almost every (t,x), on p in R^d and m >= 0. Initial m0 is continuous nonnegative; terminal uT is C1. BV means L1 with finite distributional derivative; the paper additionally works with an absolutely continuous spatial derivative Du in L1. The time derivative splits uniquely into an L1 density and a singular signed measure. Boundary values of BV functions are interior traces, not arbitrary point values.

Problem 1 and Definition 1.1 use the ordinary spatial gradient Dv, in R^d, of C1 test functions (including the prescribed C1 uT). Each component is the derivative in the corresponding coordinate; no derivative is asserted for a nondifferentiable function. A gradient has d real coordinates and no normalization factor.

## Version and mechanical checks

Current exported fingerprint: `e18cf81da77653c121db7104970344ea6ba77c9e9af940bd590b9afac4cb6c8d`. The dispatching tool owns the pre-audit fingerprint; this is an additional read-only snapshot, not a recorded audit. Read the production `Spec/Definitions.lean` and the current exported signatures, including the listed constructors and projections. No challenge is assigned to this definition.

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` ran against an already-current export, without rebuilding or writing the ledger. It emitted no warning for this note and no argument-free Prop warning in these fourteen closures. Its two failures concern stale generated book editions; its five task warnings concern other notes (including GPSM15-Lemma-Parameters and GPSM15-Remark-Threshold), and it reports 388 unnoted upstream declarations globally. These are not mathematical evidence against this definition. No other comparison or seeded-test fixture was read.

## Binder and hypothesis inventory

Each constructor repeats the parameters of its structure and takes exactly the fields listed below. Repeated binders are listed once with their scope. Upstream Mathlib structures are not project-defined bundles.

| Binder or hypothesis | Classification | Source or interpretation |
|---|---|---|
| d : Nat | standing | Finite spatial dimension; Point d is Fin d → R. |
| f : Field d | source | Scalar function; source application is C1 terminal cost. |
| x : Point d | source | Evaluation point. |
| i : Fin d | typing | Standard coordinate index; basisFun i is e_i. |

## Comparison

Gradient d unfolds to Point d → Point d. classicalGradient f x i is exactly fderiv R f x applied to the i-th coordinate basis vector. The carrier has the supremum norm, but this evaluation yields the usual partial derivatives: the finite-dimensional Frechet derivative is unchanged under equivalent norms. No Riesz map for a sup-norm inner product is being invented. In the source application uT is C1 and spatially periodic, so these components are the ordinary DuT and are periodic too.

The Statement explicitly says that the value is zero at nondifferentiability points. Thus it describes the totalized function, without asserting differentiability. For example, in dimension one f(x)=abs(x) has formal gradient zero at the origin but its usual derivative is absent; this is precisely the disclosed convention and never enters the C1 terminal-data use. For f(x)=x_i the gradient is e_i, showing the definition is nontrivial.

## Definition checks

- Body: PASS; the coordinate evaluations have the correct direction and no extra factor.
- Carrier/type: PASS; a vector field R^d → R^d, with the stated totalization on arbitrary scalar fields.
- Representative independence: PASS for actual pointwise functions. It is intentionally not a derivative on arbitrary a.e. equivalence classes; for C1 functions equality a.e. on an open set implies equality there and hence equal derivatives. No such quotient descent is claimed for nonsmooth functions.
- Characterization: PASS; on differentiable functions it is exactly the classical spatial gradient, not merely some vector consistent with one identity.
- Arbitrary choice: PASS; no chosen gradient witness. The only junk fallback is explicitly in the Statement and excluded in the source use.

Dimension zero gives the empty gradient, consistently. No integration, exponent, compact-support, scalar-duality or weak-compactness claim occurs. There are no theorem witnesses/constants and no hidden strengthening of the terminal-data regularity.

Verdict: PASS — the ordinary coordinate gradient on its source domain, with the off-domain fallback stated explicitly.
