# Fidelity comparison: Heat-Classical-Solution-Interval

Auditor: codex (OpenAI), 5 December 2026. The requester identifies the statements
as written by another family. No other system's comparison was consulted.

## Source reconstruction (written before opening the note or Lean)

Source: Lawrence C. Evans, *Partial Differential Equations*, second edition (2010),
bibliography key `evansPartialDifferentialEquations2010`. I read the local main
checkout's `literature/books/foundations/Evans2010.pdf`; the audited worktree has
no literature directory. Relevant pages: printed 51–52 (cylinder convention),
62–63 (§2.3.4(a), (40), Theorem 10), 64 (Theorem 11, for comparison), and 702
(Appendix A.3, function spaces). Printed 62–64 and 702 were visually checked
in the PDF (PDF pages 78–80 and 711); extracted text supplies the cylinder
convention on PDF pages 67–68. The bibliography identifies the correct edition.

Before reading the formalization, the source's premises and quantifiers are:

- Fix a dimension n and an open bounded set U in R^n with C¹ boundary. Fix T > 0.
  The spatial interval specialization would require a < b and U = (a,b).
- Evans defines U_T = U × (0,T], including its top, and Γ_T as the bottom and
  lateral boundary of the closed cylinder. Its closure is Ū × [0,T].
- Fix forcing f and boundary/initial data g. A candidate solution u is real
  valued, belongs to C²₁(Ū_T), satisfies u_t − Δu = f at every point of U_T,
  and equals g on Γ_T. This is a condition on each candidate, not an existence
  assumption about all possible data. The uniqueness argument compares any two
  such candidates for the same f and g.
- Appendix A.3 describes the anisotropic class using continuity of u, D_x u,
  D_x² u, and u_t; the bar denotes continuous extension of the relevant
  derivatives to the boundary. It does not ask for u_tt or mixed derivatives.
  On a compact closed cylinder these continuous extensions are uniformly
  continuous. Boundary derivative values are traces, not derivatives of an
  arbitrary continuation outside the domain.
- Theorem 10 concerns uniqueness in that class, with (40) as the equation and
  prescribed parabolic boundary values. Theorem 11 instead prints a joint C²
  hypothesis for its backward uniqueness assertion. Neither theorem is itself
  a definition of an unrestricted bundle for empty or collapsed cylinders.
- There are no quantitative constants or existential bounds in this definition
  of the solution class. First and second spatial derivatives and the first
  time derivative are determined by u on the nondegenerate cylinder.

The questions to check after reading the formalization are whether it records
these derivatives faithfully, which boundary data are bundled separately,
whether its PDE includes the terminal time, and how it describes degenerate
parameters and values outside the cylinder.

## Verdict and scope

Verdict: PASS

The note accurately describes the present bundle, including its limitations.
This is a pass for the six requested declarations and the explicitly qualified
interval definition, not a claim that the bundle is Evans's full forced
initial/boundary-value problem for arbitrary parameters or forcing. The
nondegenerate regularity agrees with Evans; the open-time equation and
degenerate cases are expressly distinguished in the Statement and the main
Lean docstring. The recorded decision of 4 December 2026 in
`docs/SPEC_CHANGES.md` authorizes this qualified interpretation. No excess
hypothesis, hidden conclusion, or derivative fallback was found.

Read after the source reconstruction: the complete requested note and
`lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean`. There is no challenge.
I also checked the existing `zeroSolution` witness, `exists_classicalSolution`,
and the interval uniqueness signatures in
`lean/PDEBase/Parabolic/EnergyUniqueness.lean`, without treating these as
additional audited theorems. The Spec module imports only Mathlib and defines
no other project-specific bundle used by this structure.

## Binder and hypothesis table

The parameter rows apply to the structure, its constructor and all four
projections, whether parameters are explicit or implicit in the generated
signature. Each field row is also the corresponding constructor argument.
Nested quantifiers are expanded below so that their endpoint restrictions are
not hidden in the field rows. `Q` below abbreviates `[0,T] × [a,b]`, time first.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `a : ℝ` | ruled (plan.md section 7, Restricted statements; docs/SPEC_CHANGES.md, 4 December 2026) | Left endpoint of the disclosed one-dimensional interval specialization; arbitrary and degenerate values have the recorded literal-bundle interpretation. |
| `b : ℝ` | ruled (plan.md section 7, Restricted statements; docs/SPEC_CHANGES.md, 4 December 2026) | Right endpoint, with the same qualification; no implicit `a < b` is assumed in Lean. |
| `T : ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026) | Evans's positive final time is retained in the nondegenerate interpretation; nonpositive T is explicitly handled as a literal bundle. |
| `f : ℝ → ℝ → ℝ` | source | Prescribed real forcing in (40); time-first currying is representation only. No extra regularity of f is silently assumed. |
| Global real-coordinate function carriers rather than functions only on Q | typing | Total functions implement the local data; all constraints are localized to the appropriate slices. Outside values do not express source assumptions. |
| `value : ℝ → ℝ → ℝ` | source | Candidate scalar solution u. |
| `dx : ℝ → ℝ → ℝ` | source | First spatial derivative data in the anisotropic class, with the explicit degenerate-case qualification. |
| `dxx : ℝ → ℝ → ℝ` | source | Second spatial derivative data, with the same qualification. |
| `dt : ℝ → ℝ → ℝ` | source | First time derivative data, with the same qualification. |
| `cont : ContinuousOn (Function.uncurry value) Q` | source | Continuous solution up to the boundary. |
| `dx_cont : ContinuousOn (Function.uncurry dx) Q` | source | Continuous extension of the first spatial derivative. |
| `dxx_cont : ContinuousOn (Function.uncurry dxx) Q` | source | Continuous extension of the second spatial derivative. |
| `dt_cont : ContinuousOn (Function.uncurry dt) Q` | source | Continuous extension of the first time derivative. |
| `has_dx` derivative identity | source | First spatial derivative is linked to u, including boundary-time slices by continuous extension; see the equivalence argument below. |
| `has_dx`: `t : ℝ` | typing | Universally quantified slice coordinate. |
| `has_dx`: `t ∈ Icc 0 T` | standing | Time slices include both faces of the closed regularity cylinder. |
| `has_dx`: `x : ℝ` | typing | Universally quantified spatial coordinate. |
| `has_dx`: `x ∈ Ioo a b` | standing | Ordinary spatial differentiation is imposed at interior spatial points. |
| `has_dxx` derivative identity | source | The derivative of dx is dxx, rather than an unrelated second-derivative witness. |
| `has_dxx`: `t : ℝ` | typing | Universally quantified slice coordinate. |
| `has_dxx`: `t ∈ Icc 0 T` | standing | Both boundary-time slices are included in the regularity. |
| `has_dxx`: `x : ℝ` | typing | Universally quantified spatial coordinate. |
| `has_dxx`: `x ∈ Ioo a b` | standing | Interior spatial differentiation. |
| `has_dt` derivative identity | source | Actual time derivative of value, including lateral spatial slices by continuous extension. |
| `has_dt`: `t : ℝ` | typing | Universally quantified time coordinate. |
| `has_dt`: `t ∈ Ioo 0 T` | standing | Ordinary time differentiation in the interior; boundary-time values are continuous traces. |
| `has_dt`: `x : ℝ` | typing | Universally quantified spatial coordinate. |
| `has_dt`: `x ∈ Icc a b` | standing | Closed spatial cylinder, including lateral boundary traces. |
| `equation`: `dt t x - dxx t x = f t x` | source | The one-dimensional form of u_t − Δu = f. |
| `equation`: `t : ℝ` | typing | Universally quantified time coordinate. |
| `equation`: `t ∈ Ioo 0 T` | ruled (docs/SPEC_CHANGES.md, 4 December 2026) | The recorded qualified class imposes the equation for t < T. The note explicitly distinguishes Evans's inclusion of T. |
| `equation`: `x : ℝ` | typing | Universally quantified spatial coordinate. |
| `equation`: `x ∈ Ioo a b` | standing | The PDE is imposed inside the spatial domain. |
| Solution argument of `.value`, `.dx`, `.dxx`, `.dt` | typing | The bundle from which the named component is projected. |
| Real arguments to the functions returned by the four projections | typing | Time then space evaluation; the projections themselves return the curried functions. |

There is no `a < b` or `0 < T` constructor field to overlook. There is also no
boundary datum g, boundary equality, energy identity, integral finiteness,
second time derivative, mixed derivative, or assumed uniqueness theorem hidden
in the bundle. The omission of g is appropriate for a PDE solution class:
initial and boundary conditions are separately supplied to the consumers.

## Source against note

The title and Statement expressly specialize to an interval, and Fidelity
identifies Evans's higher-dimensional bounded-domain setting. This is the
restricted setting allowed in plan.md section 7, not coverage of the full
source result. Time-first coordinates consistently reverse Evans's printed
coordinate order. Appendix A.3 supports the four continuous fields without
joint C² regularity. The note correctly distinguishes Theorem 11's stronger
printed regularity assumption; no backward uniqueness proof is being audited
here.

There are two deliberate differences from the source, both disclosed rather
than silently treated as equivalent:

1. The type accepts arbitrary a, b, T. The note and declaration docstring
   reserve the Evans interpretation for a < b and T > 0, and describe all
   other parameters literally. This is the 4 December recorded decision.
2. The equation uses (0,T), not (0,T]. For discontinuous endpoint forcing the
   classes differ. Taking a = 0, b = T = 1, all four fields zero, and
   f(t,x) = 1 when t = 1 and 0 otherwise, satisfies this bundle and fails
   Evans's terminal equation. This verifies the note's distinguishing example,
   rather than refuting its qualified statement. If f is continuous on Q,
   passing to the limit t ↑ T proves the missing terminal identity. No such
   continuity is a field of the structure or an implicit assumption here.

The note does not assert existence for arbitrary forcing or include prescribed
initial/boundary values. Its explanation is consistent with the consumers,
whose equality assumptions on initial/lateral traces are separate.

## Note against Lean and characterization argument

The four numbered conditions of the Statement match the twelve fields exactly:
four functions, four continuity proofs, three derivative identities and the
PDE. `Function.uncurry` gives `(t,x) ↦ value t x`, and likewise for the other
fields. Spatial derivatives use `HasDerivAt (value t)` and then
`HasDerivAt (dx t)`, so the second derivative is correctly linked. Time uses
`HasDerivAt (fun s => value s x)`. The intervals and the order of subtraction
are exactly as stated. The constructor adds no further assumptions, and the
projections return precisely their stored functions.

For a < b and T > 0, these conditions characterize the advertised regularity,
not just a sufficient subclass. Here is an independent argument for both
directions, including the apparently stronger slice requirements:

- From a bundle, the three derivative identities give u_x, u_xx and u_t in
  the open rectangle. The four continuity fields give their continuous
  extensions to Q. This is C²₁ up to the boundary.
- Conversely, start with Evans regularity and its continuous derivative traces
  on Q. On each compact interior spatial subinterval [c,d], the identity
  u(t,d) − u(t,c) = integral from c to d of u_x(t,y) holds for interior t.
  Continuity on the compact rectangle lets t approach 0 or T uniformly in y.
  The same identity therefore holds on the endpoint-time slices; the
  fundamental theorem of calculus gives their interior spatial derivatives.
  Apply the same argument to u_x and u_xx to obtain `has_dxx` on those slices.
  Likewise, integrate u_t on any compact interior time subinterval and let x
  approach a or b. This proves `has_dt` along the lateral spatial faces.
  Thus these fields impose no unadvertised boundary regularity. Extend the
  four functions arbitrarily off Q to obtain total real-coordinate functions.
  All derivative tests occur where the differentiated coordinate stays in Q
  in a neighborhood, so the extension does not affect the tests.
- Derivatives are unique in the open rectangle. That rectangle is dense in Q,
  so continuity uniquely fixes all three derivative traces on Q. There is no
  demand that arbitrary outside extensions have the same derivative at the
  boundary in the transverse direction.

The PDE condition is then exactly the advertised open-time equation. This
argument verifies the qualified equivalence used in the recorded decision;
it does not silently generalize Evans's PDE to the terminal face.

## Separate definition verdicts

- **Body: PASS.** `ClassicalSolution` is exactly the data and propositions
  listed above. `.mk` packages these fields. `.value`, `.dx`, `.dxx` and `.dt`
  project them without modifying them or choosing substitutes.
- **Carrier/type: PASS.** The result is `Type`, since it contains function
  data, not merely a proposition. The scalar real, one-dimensional domain is
  explicit. Currying and the use of global functions are accurately disclosed;
  degenerate parameters carry the stated literal meaning.
- **Independence of representatives: PASS.** This is not a quotient or an
  almost-everywhere equivalence class. Changing functions off Q can change the
  Lean inhabitant and the global projection values, exactly as the note says.
  It cannot change the conditions or traces on Q: every derivative test has a
  neighborhood within its allowed coordinate slice. Thus the local
  mathematical object is independent of outside extensions, without asserting
  false equality of the global bundles.
- **Characterization: PASS.** The preceding two-direction argument proves
  equality with the nondegenerate C²₁ regularity class with the open-time PDE.
  The terminal-forcing counterexample rules out a broader equivalence that
  the current note expressly does not claim. For degenerate parameters only
  the literal field conditions are asserted and those are correctly stated.
- **Arbitrary choice/junk dependence: PASS.** No field is implemented through
  `Classical.choose`, division, an integral, or a total derivative operator
  that returns zero on failure. `HasDerivAt` is a genuine derivative relation
  (checked in the local Mathlib `Analysis/Calculus/Deriv/Basic.lean`), not such
  an operator. The stored witnesses are unique on nondegenerate Q for a fixed
  solution trace. Outside Q and in degenerate cases, unconstrained data remain
  explicitly supplied witnesses, not a hidden canonical choice.

The principal docstring's initial informal description must be read with its
immediately following explicit parameter qualification. Its later phrase
about continuity extending derivatives is valid in that qualified,
nondegenerate interpretation, not a new assertion of derivative uniqueness
on a collapsed rectangle. The note spells out the distinction in detail.

## Vacuity, edge cases, witnesses and other traps

The existing Lean definition `zeroSolution (a b T)` gives a concrete inhabitant
for zero forcing at every parameter value: all four functions are zero,
continuity is `continuousOn_const`, the three derivative proofs are
`hasDerivAt_const`, and the equation is `sub_self`. I inspected that constructor;
no new build or independent kernel replay was performed for this audit.
Nondegenerate examples also include u(t,x) = x² + 2t, dx = 2x, dxx = dt = 2,
f = 0. Thus the regularity/PDE assumptions are simultaneously satisfiable and
do not hide an energy identity or uniqueness conclusion.

The note's less regular example is valid: u(t,x) = |t − 1/2|^(3/2) is C¹ in
time, with continuous first derivative vanishing at t = 1/2, and is constant
in space. Take dx = dxx = 0 and f = dt. Its second time derivative fails at
1/2; the present bundle permits it, as Evans's anisotropic class should.

I checked each degenerate regime rather than assuming empty interiors made
every condition vacuous:

- If a = b and T > 0, the spatial derivative and PDE conditions are vacuous,
  but continuity on the vertical line and the time derivative condition remain.
  The note's u = dt = 0, dx = 7, dxx = 11, f = 0 example is valid. It would
  refute an unqualified derivative claim, which the note explicitly disavows.
- If T = 0 and a < b, time differentiation and the PDE are vacuous, but the
  two spatial derivative conditions at time zero and continuity remain.
  The dt trace can be arbitrary continuous data, unrelated to time derivatives.
- If a = b and T = 0, continuity is on a singleton and all three derivative
  conditions and the PDE are vacuous.
- If b < a or T < 0, Q is empty and every continuity condition is vacuous.
  Every derivative and equation condition is also vacuous, since at least one
  of its coordinate restrictions is empty. These are literal bundles only.

There are no theorem constants or quantitative witnesses whose permitted
parameter dependence could be misstated. `.mk` takes its data explicitly;
the projections depend only on the supplied bundle. The unique trace claim
in the nondegenerate case depends on the fixed value trace, not an arbitrary
choice of derivatives.

All hypotheses admit the ordinary mathematical descriptions in the table.
The interval restriction serves the stated energy uniqueness application. The
target is a definition, with no claimed proof of Evans's uniqueness theorem,
so it is not a weak auxiliary lemma presented as that theorem. The four
specific known traps in plan.md section 7 (compact support on restricted
measures, L∞ duality, vector target assumptions, and L¹ weak compactness) do
not occur: this definition uses real scalar functions, continuity and pointwise
derivative relations, and no measure, integral, duality or compactness claim.

## Mechanical checks and limitations

I ran, from the audited worktree:

`python3 -B 'tools/mfg.py' coherence`

It printed no warning or failure naming this note or any of its six requested
declarations, and no warning about an argument-free Prop in their closure.
Direct inspection likewise finds no fixed local Prop masquerading as an
unproved theorem: each proof field constrains the actual parameters and data.
The command exited 1 because of 14 unrelated book/note text mismatches. It also
printed five unrelated open-task warnings and the aggregate notice that 422
upstream declarations lack notes. These do not certify repository-wide
coherence, and none was repaired in this audit.

Only this comparison is edited. No other comparison or seeded-test fixture was
read, and no audit/review/approval recording or writing git command was run.

Form validation: the required command
`python3 'tools/mfg.py' audit-form reviews/Heat-Classical-Solution-Interval.codex.comparison.md`
reported `the form is right (PASS)`; it was rerun after adding this record.
