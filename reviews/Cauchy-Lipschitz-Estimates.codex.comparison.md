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

Theorem 1.36 (1789–1868; exercise 1922–1924) assumes H is BUC on every
momentum slab, uniformly coercive in momentum, and obeys both structural Lipschitz
inequalities with some C>0. Initial u₀ is C¹ with finite C¹ norm. A constant C₀>0
bounds |H(x,Du₀)| for all x. The theorem asserts existence and uniqueness of a solution,
Lipschitz in both variables, hence an a.e. derivative bound. Steps 1–2 separately show
that any such barrier solution satisfies |u(x,t)-u(x,s)|≤C₀|t-s| for every x and
s,t≥0, by autonomous time translation and comparison. Step 3 obtains a uniform spatial
Lipschitz constant from coercivity and the time estimate. The theorem does not expressly
quantify a uniform constant over different solutions; the proof yields dependence only
on H and C₀ for the spatial estimate. The upper barrier in Step 1 has a printed minus
sign; Theorem 1.34 and the following inequalities require a plus sign.

## Comparison

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| Time theorem: d | standing | Finite Euclidean dimension. |
| Time theorem: C | source | Structural bound. |
| Time theorem: C₀ | source | Barrier slope. |
| Time theorem: hC | ruled | plan.md section 14, include the valid endpoint C=0; comparison proof below works there. |
| Time theorem: H₀ | source | As reconstructed from the source above. |
| Time theorem: hHp | source | ∀p,q,x, momentum bound. |
| Time theorem: hHx | source | ∀p,x,y, spatial bound. |
| Time theorem: u₀ | source | Initial datum. |
| Time theorem: u | source | Any barrier solution, rather than construction of one. |
| Time theorem: hu_bdd | standing | ∀T>0, bounded on [0,T]×ℝᵈ. |
| Time theorem: hu_uc | standing | ∀T>0, uniformly continuous on that slab. |
| Time theorem: hu_sol | source | ∀T>0, viscosity solution on (0,T). |
| Time theorem: hu_init | source | ∀x, u(0,x)=u₀(x). |
| Time theorem: hu_lower | source | ∀t≥0,x, lower barrier. |
| Time theorem: hu_upper | source | ∀t≥0,x, corrected upper barrier. |
| Combined theorem: d | standing | Finite Euclidean dimension. |
| Combined theorem: C | source | Structural bound. |
| Combined theorem: C₀ | source | Barrier slope. |
| Combined theorem: hC | ruled | plan.md section 14, include the valid endpoint C=0; comparison proof below works there. |
| Combined theorem: H₀ | source | As reconstructed from the source above. |
| Combined theorem: hHp | source | ∀p,q,x, momentum bound. |
| Combined theorem: hHx | source | ∀p,x,y, spatial bound. |
| Combined theorem: u₀ | source | Initial datum. |
| Combined theorem: u | source | Any barrier solution, rather than construction of one. |
| Combined theorem: hu_bdd | standing | ∀T>0, bounded on [0,T]×ℝᵈ. |
| Combined theorem: hu_uc | standing | ∀T>0, uniformly continuous on that slab. |
| Combined theorem: hu_sol | source | ∀T>0, viscosity solution on (0,T). |
| Combined theorem: hu_init | source | ∀x, u(0,x)=u₀(x). |
| Combined theorem: hu_lower | source | ∀t≥0,x, lower barrier. |
| Combined theorem: hu_upper | source | ∀t≥0,x, corrected upper barrier. |
| Combined theorem: hH₀_coercive | source | Uniform-in-x coercivity. |
| Space theorem: d | standing | Euclidean dimension. |
| Space theorem: C₀ | source | As reconstructed from the source above. |
| Space theorem: hC₀ | ruled | plan.md section 14, valid endpoint C₀=0; proof below. |
| Space theorem: H₀ | source | As reconstructed from the source above. |
| Space theorem: hH₀_cont | source | Continuity implied by source BUC on slabs. |
| Space theorem: hH₀_coercive | source | Uniform coercivity. |
| Space theorem: u | source | As reconstructed from the source above. |
| Space theorem: hu_cont | source | Continuous on every closed finite slab. |
| Space theorem: hu_sub | source | Subsolution on every open finite slab. |
| Space theorem: hu_time | source | Uniform time estimate from Step 2. |
| p | source | Every momentum in the structural/coercivity hypotheses. |
| q | source | Every comparison momentum in hHp. |
| x | source | Every spatial point in all three statements. |
| y | source | Every comparison spatial point in hHx and the spatial conclusion. |
| T | source | Every finite time horizon. |
| T>0 | source | Positive horizon. |
| t | source | Every nonnegative time in barrier/time hypotheses and conclusions. |
| t≥0 | source | Includes zero. |
| s | source | Every time increment. |
| s≥0 | source | Includes zero increment. |
| M | source | Every coercivity threshold. |
| R | source | Coercivity radius exists after M, before p and x. |
| R≤‖p‖ | source | Large-momentum condition. |
| L : NNReal | source | Existential spatial constant, before all t,x,y. |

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
| IsLocalMinOn (u − φ) (I ×ˢ univ) (t₀,x₀) | ruled | docs/SPEC_CHANGES.md, 3 December 2026: the supersolution minimum version of the same open-domain test. |
| Supersolution residual ≥ 0 | source | Reverse inequality for tests from below. |
| IsViscositySolution: subsolution conjunct | source | No additional hidden assumption. |
| IsViscositySolution: supersolution conjunct | source | Both PDE inequalities, without an implicit initial trace. |

Verdict: PASS

All three production signatures equal the corresponding challenge signatures exactly.
The Statement matches their quantifiers. The title concerns estimates, and the Statement
and Fidelity explicitly separate them from source existence/uniqueness; the note does
not claim those missing theorems. The permitted stepping-stone rule in plan.md section 7
therefore applies to the estimates extracted from the source proof. The assumptions
about a barrier solution are precisely the object studied by those steps, not hidden
extra hypotheses on an advertised existence theorem.

Independent proof check: fix s≥0. The barriers give an initial discrepancy at most C₀s
between u and its time translate. Autonomous comparison, applied twice after shifting
by constants, gives the same discrepancy at every later time. This works for C=0.
The barrier inequalities at t=1 imply C₀≥0 even though the time and combined theorems
do not assume it separately. For the space theorem, a test from above at a fixed time
can be lifted using time penalization; the time Lipschitz estimate bounds its temporal
slope below by −C₀ (up to an arbitrarily small error). Thus a spatial supergradient p
must obey H₀(p,x)≤C₀. Choose the coercivity radius at threshold C₀+1; all such
supergradients have uniformly bounded norm. The supergradient characterization of
Lipschitz functions then gives the spatial bound at positive time, and continuity
passes it to t=0. This also covers C₀=0. It uses only joint continuity and uniform
coercivity, so the omission of the source's stronger slab bounds is valid. The combined
theorem obtains joint continuity from hHp and hHx and composes these arguments.

Constants: the time constant is exactly C₀. Formally the existential L occurs after u,
so it may depend on u as well as H₀,C₀,d; it is uniform in t,x,y. The note's Statement
asserts exactly that. The docstring's stronger “only H₀,C₀” is supported by the coercivity
proof just given, but is not encoded by this binder order; the Fidelity section explicitly
flags this limitation. The source theorem gives no stricter dependence claim.

Nonvacuity: H₀(p,x)=‖p‖, u=u₀=0, C=1, C₀=0 works for all three, with L=0.
No derivative of u is presumed in the statement. This is not use of a junk fderiv to
claim a bound: it concludes actual differences, and the only defining derivatives are
of C¹ test functions. The strict time domains and closed-slab continuity are correctly
separated. The source upper-barrier typo is recorded as Tran2021 row 26 and corrected
openly in the note. No sSup, division or integral enters these three conclusions.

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

