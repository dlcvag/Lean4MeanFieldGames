# Fidelity comparison: Hopf-Lax-Minimizer-Exists

Auditor: codex (OpenAI). Date: 2026-11-24. Independent source reconstruction was written before opening the Lean declaration or challenge. Only citation metadata was used to locate the sources; no other comparison or seeded-test expectations were read.

## Source premises and quantifiers (recorded first)

Source checked: Lawrence C. Evans, *Partial Differential Equations*, second edition, local `literature/books/foundations/Evans2010.pdf`, printed pp. 123–129 (PDF pp. 139–145), bibliography key `evansPartialDifferentialEquations2010`. Section 3.3.2 assumes a finite-dimensional Euclidean space R^n (positive integer n in the book), a smooth convex superlinear Hamiltonian H:R^n→R, its Legendre transform L=H*, and a globally Lipschitz initial datum g:R^n→R. L is finite, convex and superlinear; H=L*. The Hopf–Lax expression is u(x,t)=inf_y {t L((x-y)/t)+g(y)} for all x and every t>0, with continuous extension g at t=0. These are global hypotheses, not only hypotheses at a minimizer.

Theorem 4, equation (21), and proof Step 3 (pp.123–124) assert that for every x∈R^n and t>0, there exists y∈R^n attaining the displayed infimum. The minimizing y may depend on x,t,L,g. It also identifies the value with the infimum over C¹ paths ending at x; the attainment subclaim is separable from that path representation.

## Comparison and verdict

Verdict: PASS

The statement is precisely the attainment subclaim of Evans's Hopf–Lax formula, with the disclosed extension to finite convex L rather than unnecessary smoothness. `IsLeast` asserts both that the value occurs in the range and that it is below every member. It is not merely a conditional lower bound or an assumed existence theorem. The note explicitly limits itself to attainment; it does not pretend to prove the separate equality with a path-action infimum.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | ruled | `plan.md` section 14: concrete Euclidean settings; inclusion of dimension zero is checked below. |
| `L : EuclideanSpace ℝ (Fin n) → ℝ` | standing | Source Lagrangian, finite on the whole space. |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` | standing | Source initial datum. |
| `K : NNReal` | standing | A nonnegative Lipschitz constant for the source datum; `NNReal` packages its sign. |
| `hL : ConvexOn ℝ univ L` | standing | Convexity inherited from the source's Legendre transform. |
| `hs : Superlinear L` | standing | The source's superlinear growth hypothesis/consequence for the Lagrangian. |
| `hg : LipschitzWith K g` | standing | Equation (20). |
| `x : EuclideanSpace ℝ (Fin n)` | source | Arbitrary spatial point in Theorem 4. |
| `t : ℝ` | source | Time in Theorem 4. |
| `ht : 0 < t` | source | Strictly positive time in equation (21). |
| `y` in the range and `hopfLaxInf` infimum | source | Arbitrary minimization point, over the whole Euclidean space. |
| `q` in `Superlinear L` | standing | The variable tending to spatial infinity in the source growth condition. |
| `Superlinear`'s `Tendsto (L q / ‖q‖) (comap norm atTop) atTop` | standing | Exactly uniform growth as the norm tends to infinity, not a single-ray hypothesis. |
| Inferred Euclidean norm, real scalar and finite-coordinate instances | typing | Canonical Mathlib realization of R^n; no additional mathematical hypothesis. |

These are all declaration binders. The only project definitions in the statement closure relevant to meaning are `hopfLax`, `hopfLaxInf`, and `Superlinear`; they are functions/predicates rather than bundles, and have no hidden fields.

**Independent proof and the allowed generalization.** A finite convex L on R^n is continuous. For A=K+1, superlinearity and continuity on a compact ball give M with L(q)≥A‖q‖−M for every q. Thus the objective F(y) satisfies
F(y)≥g(x)−tM+‖x−y‖.
Consequently a minimizing sequence stays in a fixed compact ball; continuity gives a global minimizer y₀. This proves both membership and the lower-bound part of `IsLeast` without smoothness or a chosen Hamiltonian. This is the same concrete Euclidean setting allowed by `plan.md` section 14, with weaker regularity, and supplies the audit's own justification rather than relying on the proof's successful compilation. In dimension zero the objective has exactly one value tL(0)+g(0), so the assertion remains true despite the growth filter being empty.

**Source against note.** The note gives the correct global Lipschitz and convex-superlinear assumptions, every x, every positive t, and a minimizing point allowed to depend on L,g,x,t. Its reference to source smoothness is imprecise: on printed p.123 the standing sentence explicitly says H is smooth, whereas L is its convex dual. Nothing here needs L smooth. The note also says the definitions have no notes and live outside `Spec/`; that paragraph is stale. The actual definitions are in `lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean`, and `Hopf-Lax-Function` and `Superlinear-Growth` notes now exist, consistently with the migration recorded in `docs/SPEC_CHANGES.md`. These bibliographic/maintenance inaccuracies do not change the Statement or its source subclaim.

**Note against Lean.** The actual signature in `lean/PDEBase/HamiltonJacobi/HopfLaxValue.lean:121` matches the printed formula, including the real infimum, scalar multiplication by t⁻¹, universal x, positive t and both components of `IsLeast`. There is no challenge specified; no challenge equality or kernel replay is claimed by this audit.

**Definitions.** Body: PASS under the stated hypotheses—`hopfLax` selects `hopfLaxInf` at t>0, and that is the displayed real infimum. Carrier/type: PASS—real-valued functions on R^n, not a quotient or extended-real value left unspecified. Representatives: PASS—ordinary functions, so none are chosen. Characterization: PASS—nonempty bounded-below range and attainment make this the actual minimum, not an arbitrary compatible value. Choice: PASS—the infimum is unique; any nonuniqueness of y₀ changes no value. `Superlinear` has precisely the stated asymptotic body, and its division by zero at q=0 is irrelevant to the filter for n>0. At n=0 its vacuity is explicit and harmless.

**Vacuity and junk values.** L(q)=‖q‖²/2, g=0, K=0, t=1 satisfy the assumptions in every positive dimension; n=0 was checked separately. Positive t prevents division by zero. Coercivity proves boundedness below before the conditional real infimum is used; no unbounded-infimum fallback can establish the result. There is no derivative or integral in the conclusion. No normed-space completeness or finite-dimensional compactness is hidden in an extra user-supplied hypothesis: the Euclidean type supplies them.

**Witness and constant dependence.** There is no uniform radius or constant in the conclusion. Membership in the range yields y₀ depending on L,g,x,t (and dimension); the source permits exactly this. The auxiliary M may depend on L,K,n and is not an asserted universal constant.

**Readability, target and known traps.** Each premise is ordinary Euclidean convex analysis. This is a substantive attainment statement, not a tautology about a selected minimizer. The support/restricted-measure, L∞-duality, vector-valued-integrability and L¹ weak-subsequence traps do not arise. Positivity of time is necessary for this displayed formula; the separate initial-data extension covers t=0.

## Mechanical warnings

The coordinator ran read-only `python3 tools/mfg.py coherence`; I read the complete output in `/tmp/lean4mfg-audit-coherence.txt`. Exit status 1 is explained by stale built book and status editions. The three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; an aggregate note reports 388 upstream declarations without notes. None names this statement or its project definitions, and no nullary-`Prop` warning appears for it. This review does not claim global coherence passed, does not audit all upstream declarations, and performs no build or audit registration.
