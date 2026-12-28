# Fidelity comparison (codex)

## Source premises reconstructed before Lean inspection

Source: main checkout `literature/books/Tran2021/chapter1-HJ.tex`, in
`` (this worktree has no literature directory).
I inspected citation metadata and the notes' citation/difference search excerpts to locate the
source; the reconstruction below precedes opening any target Lean or challenge.
Source SHA256 `f499d1731e07b5688a8122c1a5d06cf943fba5fa8f8e4ca8b122627e828c84fb`
matches `paper_registry/inventory/Tran2021-sources.sha256`.

Standing conventions: real finite-dimensional Euclidean space; spatial gradient and Laplacian,
time derivative separately; C¹ touching tests at interior space-time points. Definition 1.5
uses BUC on finite time slabs and initial inequalities when speaking of the Cauchy problem.
Its printed Du in the test inequality is Dφ, as shown by the preceding derivation and recorded
in the Tran2021 misprint register. Local strict/non-strict contacts are interchangeable by
quadratic perturbation, and additive constants normalize contact values.

Theorem 1.34 (1678–1714) uses H BUC on momentum slabs and uniformly coercive,
u₀ C¹ with finite C¹ norm and C₀>0 bounding |H(x,Du₀)|. It defines u pointwise as
the supremum of values of ALL continuous subsolutions between the two linear barriers.
For positive time the lower barrier makes the set nonempty and the upper barrier makes
it bounded above. The display declares t≥0 but its competitors are defined only for
t>0; the boundary value must be supplied by continuous extension, which the barriers
force to equal u₀. There is no source meaning to a supremum of arbitrary extensions at
negative times, nor an empty or unbounded real supremum.

## Comparison

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| d | standing | Finite Euclidean dimension. |
| H | source | Autonomous Hamiltonian, order (x,p). |
| u₀ | source | Initial datum parameter. |
| C₀ | source | Barrier parameter; the definition is total for arbitrary real values, as the note explains. |
| Competitor v | source | All real-valued functions; restriction to positive time is what matters. |
| Family component: ContinuousOn v (Ioi 0 ×ˢ univ) | source | Continuity on the open half-space. |
| Family component: z | source | Every space-time point. |
| Family component: z∈Ioi 0×ℝᵈ | source | Positive time. |
| Family component: lower inequality | source | u₀(x)−C₀t≤v(t,x). |
| Family component: upper inequality | source | v(t,x)≤u₀(x)+C₀t. |
| Family component: IsViscositySubsolution | source | Autonomous subsolution test, expanded below. |
| Evaluation z | typing | Totalized to all space-time; only positive times have source meaning. |
| Value r | typing | Real elements of the value set. |
| Existential competitor v in sSup body | source | All family members are ranged over. |
| v∈perronSubsolutions | source | Membership in the three-component family. |
| v z = r | typing | Image-set encoding of the pointwise values. |

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| Viscosity predicates: dimension d | standing | Same Euclidean space as the enclosing statement. |
| Viscosity predicates: time set I | standing | The enclosing open time set; Ioi 0 and Ioo 0 T are open. |
| Viscosity predicates: Hamiltonian H | source | The enclosing equation, including the displayed autonomous specialization. |
| Viscosity predicates: function u | source | The function being tested; initial and continuity assumptions remain separate. |
| Test φ | source | Every real-valued space-time test function. |
| ContDiff ℝ 1 φ | standing | C¹ tests; local domain tests extend by a smooth cutoff without changing their germ. |
| Test time t₀ | source | Every time in the PDE domain. |
| t₀ ∈ I | source | Interior time membership. |
| Test space point x₀ | source | Every Euclidean point. |
| IsLocalMaxOn (u − φ) (I ×ˢ univ) (t₀,x₀) | ruled | docs/SPEC_CHANGES.md, 3 December 2026: relative extrema. On these open sets they equal ambient extrema. |
| Subsolution residual ≤ 0 | source | Time derivative plus Hamiltonian of spatial derivative. |

Verdict: PASS

Separate definition verdicts:

- Body: PASS. `sSup {r | ∃ v∈perronSubsolutions H u₀ C₀, v z=r}` is exactly the
  pointwise value supremum, not a selected competitor or a supremum over fewer functions.
- Carrier/type: PASS for the explicitly documented totalization. Real-valued functions
  on all space-time represent a construction whose source meaning is at positive time.
- Independence of representatives: PASS on the source domain. Restriction to positive
  time maps the Lean family onto the source family: arbitrary extensions exist and all
  extensions have the same membership. The image set at a positive point is unchanged.
- Characterization: PASS on that domain for nonempty family. The upper barrier makes
  every value set bounded above; in the source setting the lower barrier is a member,
  making this the unique real least upper bound.
- Arbitrary choices/junk: PASS with the note's explicit convention and scope. Empty
  and unbounded real sets yield the library fallback 0. This is not the source
  supremum in those cases, and the note explicitly says so rather than asserting a
  theorem using it. No arbitrary choice of a competitor enters a meaningful value.

The formal body matches the note exactly; there is no challenge. Its parameters need
not carry theorem hypotheses merely to define the family and totalized real supremum.
For H=0,u₀=0,C₀=0 the value is genuinely zero at positive times. For any nonempty
family, values at a fixed nonpositive-time point range over all ℝ by modifying an
extension there. Thus the fallback is actually always zero at t≤0, whether the family
is empty or nonempty. In particular for H=0,u₀=1,C₀=0 the positive-time value is 1
but the t=0 value is 0. This is allowed by this definition note's explicit warning;
it cannot be used as an unmodified solution attaining u₀ at zero. A continuous
extension assigned u₀ at zero is a different function. The separate false Behaviour
claim in Perron-Subsolutions does not alter this inspected set comprehension.

The construction is a definition, not a weak theorem masquerading as existence.
Its dependence is exactly on H,u₀,C₀ and the evaluation point. No derivative of u₀,
integral, or division appears in its body. The only derivatives reached through family
membership are protected by C¹ test regularity.

### Definitions and known traps

The project predicates are definitions, not structures with concealed fields. The table
expands their test binders and logical components. Continuous linear functionals encode
Euclidean gradients isometrically; composing the full derivative with `inr` extracts
exactly the spatial derivative, and application to `(1,0)` extracts the time derivative.
C¹ tests make both genuine derivatives. On open time domains relative extrema depend
only on the function's restriction. Quadratic strictification and local cutoff extension
justify the source's strict/domain-local tests versus Lean's non-strict/global tests.
There is no compact-support, L∞-duality, vector-target, or weak-L¹-compactness trap here.
Statements use real functions on explicit Euclidean cylinders and readable analytic
hypotheses. No integral is used.

### Mechanical checks and limitations

`python3 tools/mfg.py coherence` was attempted without `--write`. It stopped before
producing warnings with `PermissionError` opening the shared
`~/WorkLocal/lean4mfg/memory.lock`. Consequently this comparison does **not**
claim a successful coherence run or an empty machine-generated warning list. I read the
`disguised_theorems` check in `tools/coherence.py` and inspected the project definitions
in the statement directly: the viscosity predicates have parameters, and the Perron
family/supremum, where used, have parameters and explicit bodies. There is no
argument-free project proposition or hidden hypothesis bundle in this inspected closure.
No other system's comparison or seeded fixture was read. No build, recording command,
or Git write was performed. This is a fidelity review, not a fresh kernel verification.

