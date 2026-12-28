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

Lemma 1.29 (1458–1499) assumes continuous H(x,p), a family of continuous
subsolutions of u+H(x,Du)=0, and finite continuous pointwise supremum u. Every family member
is quantified universally; finiteness implicitly requires a nonempty family. It concludes
that u is a subsolution. The time-dependent counterpart is used in Theorem 1.34, not printed
as this lemma. Its proof uses a strictified test, near-maximizing family members and compact
local maximizers; continuity of H passes the inequality to the limit. No uniform bound on
all space is assumed. The remark discusses semicontinuous envelopes if continuity is removed.

## Comparison

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| d : ℕ | standing | Finite Euclidean dimension; d=0 also has the same proof, with zero spatial derivative. No arbitrary Banach target. |
| ι : Type* | typing | Index type and its universe encode the source family. |
| [Nonempty ι] | source | A finite real supremum excludes the empty family. |
| I : Set ℝ | ruled | plan.md section 14, explicit Euclidean cylinders; local proof below applies to any open time set. |
| hI : IsOpen I | standing | Interior PDE domain. |
| H | ruled | plan.md section 14, explicit time-dependent PDE; local proof below justifies the extra time dependence. |
| hH_cont | source | Joint continuity on the cylinder and all momenta. |
| f | source | The indexed family. |
| hf_cont | source | For every i, continuity on the cylinder. |
| hf_sub | source | For every i, the subsolution test. |
| hbdd | source | For every z in the cylinder, its value range is bounded above. |
| _hu_cont | source | Continuity of the supremum, explicitly assumed although unused. |
| sSup form: d | standing | Same dimension. |
| sSup form: I | ruled | plan.md section 14; same local proof. |
| sSup form: hI | standing | Open time set. |
| sSup form: H | ruled | plan.md section 14; same time-dependent proof. |
| sSup form: hH_cont | source | As reconstructed from the source above. |
| F | source | Set of competitors, indexed by its subtype. |
| hF_ne | source | Nonempty set. |
| hF_cont | source | Every v∈F continuous. |
| hF_sub | source | Every v∈F a subsolution. |
| sSup form: hbdd | source | Every cylinder point has a bounded set of values. |
| hu_cont | source | Continuity of the set supremum. |
| Inner index i | source | Universally quantified in family hypotheses and ranged over in the supremum. |
| Inner competitor v | source | Universally quantified subject to v∈F. |
| v∈F | source | Membership restriction. |
| Inner point z | source | Every cylinder point. |
| z∈I×ℝᵈ | source | Domain restriction on the boundedness assertion. |
| Value r and witness v in value set | typing | Exactly r=v(z) for some v∈F; not a further hypothesis. |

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

The note identifies a time-dependent counterpart, not a literal transcription of the
static equation. Its two Statements agree with the production declarations; both
production signatures are byte-for-byte identical to their challenge signatures.
The local cylinder generalization has an identified use in PerronCauchy.

Independent proof sketch for the generalization: at a test contact z₀ choose a closed
ball contained in the open cylinder. Add a positive quadratic to the test. Choose a
family member within 1/k of the supremum at z₀, and maximize its difference from the
perturbed test on the ball. The defining upper bound by the supremum and the strictified
contact give squared distance to z₀ at most 1/k. Thus maximizers are interior eventually,
the subsolution inequality applies there, and continuity of H and the test derivative
passes it to z₀. This works with H depending jointly on time, space and momentum.
The set form is obtained by indexing by F. This also explains why the continuity
hypothesis on the supremum is not needed by this particular touching-test proof;
it remains present in the audited signatures. The result does not purport to prove
the more general upper-semicontinuous-envelope formulation.

Nonemptiness and hbdd prevent real-supremum junk on the domain. Outside it values are
irrelevant to relative tests. A nonvacuous witness is H=0, f_i=−i for i∈ℕ,
with supremum 0, or a singleton zero function. I=∅ is allowed but does not make the
whole theorem vacuous. No conclusion constant or existential witness has a dependence
issue: the supremum is fixed by the whole family.

Source detail: line 1495 of the source proof prints H(x_n,φ(x_n)), where Dφ(x_n)
is required; the following limit uses Dφ. This is an unregistered proof typo, not a
fault in this target. The note's claim that the register contains no relevant row is
literally accurate. I have not changed the register, as instructed.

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

