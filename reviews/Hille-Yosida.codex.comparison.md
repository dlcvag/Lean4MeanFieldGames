# Hille–Yosida fidelity comparison (codex)

## Source premises reconstructed before reading Lean

Source checked: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations* (2011), Theorem 7.4, printed p. 185 (PDF p. 200),
including footnote 2. The canonical key is `brezisFunctionalAnalysisSobolev2010`;
despite its suffix, the bibliography correctly gives 2011. The worktree has no
`literature/`; I read the shared copy at
`literature/books/foundations/Brezis2011.pdf`.
I also checked §7.1, p. 181, §2.6's unbounded-operator definition, and §5.1,
pp. 131–132. The theorem page was checked visually as well as by text extraction.
Only citation/front-matter metadata was inspected before this reconstruction;
the note body, solution, challenge and project definitions have not yet been read.

1. Universally fix a real Hilbert space H: the scalar product is real bilinear,
   the norm is its induced norm, and H is complete. These are standing conventions.
2. Universally fix a linear subspace D(A) of H and a linear map A: D(A) → H.
   “Unbounded operator” does not assert that A is discontinuous or require that
   D(A) is all of H. No boundedness, symmetry or finite dimension is assumed.
3. Assume monotonicity: for every v in D(A), (Av,v) ≥ 0. Assume maximality in
   the source's sense: for every f in H there exists v in D(A) with v+Av=f.
   Density and closedness are consequences (Proposition 7.1), not extra premises.
4. For every u₀ in D(A), there exists a unique trajectory u on [0,∞) with
   u(0)=u₀, u(t) in D(A), continuous first time derivative in H, and continuity
   into D(A) with its graph norm ‖v‖+‖Av‖ (or the equivalent Hilbert graph norm).
   At zero the derivative is the right derivative. For every t ≥ 0,
   u′(t)+Au(t)=0, ‖u(t)‖ ≤ ‖u₀‖, and ‖u′(t)‖=‖Au(t)‖ ≤ ‖Au₀‖.
5. Uniqueness compares all classical solutions with the same initial value on
   the nonnegative time interval; it assumes no estimates on competitors.
   The witness depends on H, A and u₀; the estimate constants are exactly 1,
   uniform over all nonnegative times and initial data. No time horizon,
   extra resolvent data, solution witness or regularity premise is supplied.

The comparison below is added after this source-first record.

## Verdict

Verdict: PASS

The note and Lean express Brezis Theorem 7.4, with all its existence, regularity,
initial-value, equation and estimate conclusions. The explicitly disclosed
stronger uniqueness class is valid by the source's Step 1 energy argument,
independently verified below. There are no excess premises, hidden solution
assumptions or weakened targets. This is a statement-fidelity verdict, not a new
kernel replay or an approval record.

## Binder and hypothesis table

The table expands both project predicates in the statement's closure. Neither
is a structure or bundle; their full bodies are recorded below. For additional
transparency it also expands the upstream `LinearPMap` fields and the linear
subspace/map laws they carry. Repeated time binders are listed by occurrence.
The typeclasses in the predicates repeat exactly the H structures in the first
four rows and introduce no new assumptions.

| Binder or hypothesis | Classification | Mathematical meaning and source |
| --- | --- | --- |
| `{H : Type*}` | standing | The arbitrary Hilbert space of §7.1; its universe level is only a typing detail. |
| `[NormedAddCommGroup H]` | standing | Additive group and norm of that Hilbert space. |
| `[InnerProductSpace ℝ H]` | standing | Compatible real scalar product and vector-space structure, §5.1. |
| `[CompleteSpace H]` | standing | Completeness in the definition of Hilbert space, p. 132. |
| `{A : H →ₗ.[ℝ] H}` | source | Arbitrary unbounded linear operator of §7.1. |
| `A.domain : Submodule ℝ H` | standing | Linear subspace D(A), §2.6 definition. |
| `A.domain` carrier | standing | The subset of H on which the operator is defined. |
| `A.domain.zero_mem'` | standing | A linear subspace contains zero. |
| `A.domain.add_mem'` (all x, y in D(A)) | standing | A linear subspace is closed under addition. |
| `A.domain.smul_mem'` (all real c and x in D(A)) | standing | A linear subspace is closed under scalar multiplication. |
| `A.toFun : A.domain →ₗ[ℝ] H` | standing | The linear map on that domain, §2.6. |
| Underlying function of `A.toFun` | standing | A single-valued operator, without boundedness assumed. |
| Additivity law of `A.toFun` (all domain x, y) | standing | Linearity of A. |
| Scalar law of `A.toFun` (all real c and domain x) | standing | Real linearity of A. |
| `hA : IsMaximalMonotoneLinear A` | source | The theorem's maximal monotonicity premise. |
| `hA.1 : IsMonotoneLinear A` | source | Monotonicity in the definition on p. 181. |
| `v : A.domain` in `IsMonotoneLinear` | source | Universally every v in D(A). |
| `0 ≤ ⟪A v, (v : H)⟫` | source | The exact monotonicity inequality. |
| `f : H` in `hA.2` | source | Universally every right-hand side in the range condition. |
| `∃ u : A.domain` in `hA.2` | source | A domain solution, allowed to depend on f. |
| `(u : H) + A u = f` in `hA.2` | source | Surjectivity of I+A. |
| `u₀ : A.domain` | source | Every initial datum in D(A), including its membership condition. |
| `∃ u : ℝ → H` | source | The solution on nonnegative times, harmlessly extended to negative times. |
| `∃ w : ℝ → H` | typing | Explicit representative of Au; constrained by the equation below, not extra input. |
| `∃ hu_dom` | source | Witness that the solution stays in D(A). |
| `t : ℝ` and `0 ≤ t` in `hu_dom` | source | Domain membership at every nonnegative time. |
| `u t ∈ A.domain` in `hu_dom` | source | The source's D(A)-valued trajectory. |
| `u 0 = (u₀ : H)` | source | Initial condition (6). |
| `t : ℝ` in the graph equality | source | Every time on the evolution interval. |
| `ht : 0 ≤ t` in the graph equality | source | Restriction to [0,∞), including zero. |
| `A ⟨u t, hu_dom ht⟩ = w t` | typing | Identifies the auxiliary witness with Au, without adding a premise. |
| `ContinuousOn u (Set.Ici 0)` | source | Continuity of u in H, part of the asserted regularity. |
| `ContinuousOn w (Set.Ici 0)` | source | Continuity of Au in H, equivalent with the preceding row to graph-norm continuity. |
| `t : ℝ` and `0 ≤ t` in the derivative clause | source | Equation (6) holds at every nonnegative time. |
| `HasDerivWithinAt u (-w t) (Set.Ici 0) t` | source | Actual derivative −Au, right derivative at zero. |
| `t : ℝ` and `0 ≤ t` in the u estimate | source | The first estimate is uniform for all t ≥ 0. |
| `‖u t‖ ≤ ‖(u₀ : H)‖` | source | First estimate, constant exactly 1. |
| `t : ℝ` and `0 ≤ t` in the w estimate | source | The second estimate is uniform for all t ≥ 0. |
| `‖w t‖ ≤ ‖A u₀‖` | source | Second estimate, constant exactly 1. |
| `v : ℝ → H` in uniqueness | source | Arbitrary competing solution; Step 1 applies to the stated larger class. |
| `hv_dom` | source | Competitor takes values in the operator domain. |
| `t : ℝ` and `0 ≤ t` in `hv_dom` | source | Domain condition at every nonnegative time. |
| `v t ∈ A.domain` in `hv_dom` | source | Av is genuinely defined. |
| `v 0 = (u₀ : H)` | source | Competitor has the same initial value. |
| `t : ℝ` and `ht : 0 ≤ t` in the competitor equation | source | Equation at every nonnegative time. |
| `HasDerivWithinAt v (-(A ⟨v t, hv_dom ht⟩)) (Set.Ici 0) t` | source | Differentiable solution of the same equation; the Step 1 argument needs no continuous derivative. |
| `t : ℝ` and `0 ≤ t` in the final equality | source | Uniqueness on the source's interval only. |
| `v t = u t` | source | Equality of the two solutions there. |

The membership proofs inside subtype constructors are typing evidence, not
independent restrictions. No project-defined structure supplies any additional
field. The rows for the competitor cite the source's proof, not a claim that
its displayed theorem explicitly quantifies over this larger class.

## Source against note

The citation, theorem number, page, sign of the equation, linearity and real
Hilbert setting all match the checked source. The source defines maximality by
surjectivity of I+A, exactly as the note says. Neither the note nor Lean adds
dense domain, closed graph, bounded A, finite dimension, symmetry, or initial
membership in D(A²). The latter occurs in an intermediate proof step only.

The graph-norm footnote is essential. For any two domain vectors x,y, their
graph distance is ‖x−y‖+‖Ax−Ay‖. Thus a domain-valued u is graph-norm continuous
if and only if both u and Au are H-continuous. With w=Au and u′=−w, the two
continuity clauses give precisely the source's regularity. Conversely a source
solution supplies these witnesses. A function on [0,∞) can be extended to ℝ
(for example constantly to the left); the clauses only observe its restriction.
This is not an assertion of two-sided differentiability at zero.

The derivative-norm equality in Brezis is not a separate conjunct, but follows
immediately from u′=−w=−Au and ‖−z‖=‖z‖. Nothing is lost. The theorem need not
state the separate semigroup correspondence discussed in Remark 5: the cited
Theorem 7.4 is exactly the classical evolution problem, which is fully stated.

Independent proof of the stronger uniqueness claim: fix a competitor v from
the conclusion and set z=v−u. Domain linearity gives z(t) in D(A), and
z′(t)=−Az(t). On any [0,T], differentiability within [0,∞) implies continuity
including at zero, and ordinary differentiability on (0,T). The real function
q(t)=‖z(t)‖² has derivative −2⟨Az(t),z(t)⟩ ≤ 0 in the interior. The mean value
theorem therefore makes q nonincreasing on [0,T]. Since q(0)=0 and q≥0,
q vanishes. T was arbitrary. No continuity of Av or v′ is needed. This is the
source's Step 1 calculation with its minimal requirements made explicit, as
the note's Fidelity section explains. It strengthens the conclusion without
restricting the premise setting or hiding an assumed theorem.

## Note against Lean and challenge

Inspected `lean/AnalysisBase/Monotone/HilleYosida.lean:734`, the challenge, and
`lean/AnalysisBase/Spec/Monotone/Linear.lean`. The complete theorem signatures
in the solution and challenge are byte-identical from `theorem hilleYosida`
through the proposition before `:= by`. Every item 1–6 of the note is a
corresponding conjunct in that proposition. In particular the interval is
`Set.Ici 0` throughout, not `Ioi 0`; the initial datum is a domain subtype;
and uniqueness assumes neither the estimates nor an independently supplied
existence result.

The existential order is H, A, hA, u₀, followed by u, w and a domain-membership
proof, then all times and all competitors. The trajectory may depend on the
space, operator and initial datum, but it is chosen once for all times and
competitors. The bounds contain no hidden constant or time-dependent parameter.
The witness w is fixed by Au on nonnegative times; hu_dom is proof-irrelevant.
Only values outside the source's interval remain arbitrary. Uniqueness is
correctly pointwise on that interval, rather than equality of arbitrary
extensions as functions on all of ℝ.

## Definition checks

For `IsMonotoneLinear`:

- **Body: PASS.** It is exactly ∀ v in D(A), ⟨Av,v⟩≥0. For a linear operator
  this also characterizes the usual two-point monotonicity, by applying it to
  x−y and conversely setting y=0.
- **Carrier/type: PASS.** It is a predicate on real partial linear maps; the
  underlying Hilbert assumptions are supplied at theorem level. It does not
  impose a bounded or everywhere-defined operator.
- **Representative independence: PASS.** Domain subtypes carry actual vectors;
  two membership proofs for one vector give the same argument and value.
- **Characterization: PASS.** This is the source's defining inequality, not
  merely a sufficient condition, surrogate proposition, or solution property.
- **Arbitrary choice: PASS.** No choice, fallback or totalized derivative occurs.

For `IsMaximalMonotoneLinear`:

- **Body: PASS.** Its two conjuncts are the preceding monotonicity predicate and
  ∀ f in H, ∃ u in D(A), u+Au=f, exactly §7.1's definition.
- **Carrier/type: PASS.** The same arbitrary real partial linear operator; no
  bundled resolvent, solution, density or regularity assumption.
- **Representative independence: PASS.** Again only proof-irrelevant domain
  witnesses, with no quotient representatives to choose.
- **Characterization: PASS.** It matches Brezis's explicit definition of
  maximal monotone linear operator, rather than importing the desired evolution
  theorem as part of maximality.
- **Arbitrary choice: PASS.** The existential range condition does not select
  an operator by `Classical.choose` and has no junk branch.

Upstream `LinearPMap` has precisely `domain` and `toFun`, verified in the pinned
Mathlib source. The notation uses the identity scalar homomorphism, hence real
linearity, not arbitrary semilinearity. Its application requires a domain
element. The inherited subtype topology is not accidentally used as a graph
topology: the theorem explicitly imposes continuity of both graph components.

## Vacuity, junk values, readability and known traps

The premises are satisfiable in a nontrivial space. On H=ℝ take D(A)=ℝ and
A=0. Monotonicity reads 0≥0; for every f choose u=f in the range condition.
For any u₀, u(t)=u₀ and w(t)=0 satisfy the conclusion. For A=I, monotonicity
is x²≥0, the range witness is f/2, and u(t)=w(t)=e^(−t)u₀ gives a nonconstant
example. These are independent mathematical witnesses; this audit did not
compile an additional witness file or rely on the note's claim of doing so.
Zero-dimensional H is also harmless; there is no nonzero-denominator condition
being lost there. Genuinely unbounded operators are permitted by `LinearPMap`.

`HasDerivWithinAt` asserts existence of the derivative with the given value.
It is not `deriv`, `fderiv`, or a zero fallback at nondifferentiable points.
The domain [0,∞) has arbitrarily close other points even at zero, so the
within-derivative assertion is not vacuous on an isolated set. No integrals or
division occur in the statement. The resolvent's choice/fallback definition
and Yosida's inverse parameter belong to proof machinery, not the statement's
definition closure, and cannot trivialize these conclusions.

Every mathematical premise has standard Hilbert-space terminology. The
auxiliary w improves the faithful encoding of graph continuity. Completeness
and inner product geometry supply the vector-valued hypotheses actually
needed. There is no support/density claim, L∞ dual identification, or L¹ weak
subsequence inference in this statement. None of the listed known traps is
present. The target asserts the full cited existence theorem, not just its
uniqueness lemma or a conditional statement assuming an evolution exists.

## Mechanical checks and scope

Before running coherence I checked that the existing export's `inputs.sha`
matches `project.input_hash` for this worktree. Thus no rebuild/export was
needed. `PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` returned 1:
its only failure was `docs/ledger.csv is out of date`. Its warnings concerned
five unrelated FGU/GPSM tasks, and it reported an aggregate backlog of 426
upstream declarations without notes. It printed no warning or failure for
Hille–Yosida, either monotonicity predicate, or this statement's closure. I did
not run `--write` or change the ledger.

The current production and challenge exports each list exactly the target
theorem, `IsMaximalMonotoneLinear` and `IsMonotoneLinear` in the local statement
closure. Both predicates have `prop: false` in the export's zero-argument-Prop
test: they have H/typeclass/A arguments. There is no fixed `Prop` smuggling an
unproved theorem into the hypotheses. The current challenge check record says
`PASS AnalysisBase.Monotone.hilleYosida`, with an empty `unproved` list.

No other comparison was consulted, no fixture was read, no audit/approval was
recorded, and no git-writing command was run. The only repository file changed
by this audit is this comparison.

Form validation: ran the required shared tool at
`tools/mfg.py` with
`audit-form reviews/Hille-Yosida.codex.comparison.md`; it reported
`the form is right (PASS)`. The final read-only git status showed only this
new comparison file.
