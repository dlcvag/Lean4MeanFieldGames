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

Lemma 1.41, label lem: finite speed 2 (2006–2056), fixes C>0 from the
section's structural constant, R>0, and a viscosity subsolution w of w_t-C|Dw|=0.
It assumes w(x,0)≤0 for every |x|<R, and concludes w(x,t)≤0 for every 0≤t≤R/C
and |x|<R-Ct. The ambient time domain is positive time; the BUC convention supplies
boundary continuity. The proof compares against radial moving cutoffs, then shrinks the
cutoff transition width to zero. The terminal ball is empty. No witness is chosen in the conclusion.

## Comparison

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| d : ℕ | standing | Finite Euclidean dimension; d=0 also has the same proof, with zero spatial derivative. No arbitrary Banach target. |
| C | source | As reconstructed from the source above. |
| R | source | As reconstructed from the source above. |
| hC : 0 < C | source | As reconstructed from the source above. |
| hR : 0 < R | source | As reconstructed from the source above. |
| w | source | As reconstructed from the source above. |
| hw_bdd | standing | Boundedness on the closed finite slab, from the chapter BUC convention. |
| hw_uc | standing | Uniform continuity on the same slab. |
| hw_sub | source | Front propagation subsolution on the interior slab. |
| hinit | source | w(0,x)≤0 on the initial open ball. |
| Initial x | source | Every Euclidean point. |
| Initial x∈ball 0 R | source | Strict spatial radius. |
| Conclusion t | source | Every time. |
| t∈Icc 0 (R/C) | source | Includes initial and terminal time. |
| Conclusion x | source | Every Euclidean point. |
| x∈ball 0 (R−C*t) | source | Strict cone inequality. |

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

The note's Statement matches the production theorem and the source in the chapter's
BUC class. The production and challenge signatures are byte-for-byte identical.
Requiring the PDE only before R/C is a valid localization: the proof never uses later
times. BUC on the closed slab is obtained from the source's convention on a longer
half-open time slab. The endpoint R/C has empty open ball; at zero the conclusion is
the initial hypothesis. C>0 prevents division-by-zero junk. Positivity of R and C makes
the interior cone nonempty, including in d=0. There is no missing nontrivial exponent
endpoint; C=0 is outside the source's chosen positive structural constant, and an
independent Hamiltonian can be bounded by any positive structural constant.

Proof check: choose a nonnegative global upper bound M for w, and a nondecreasing
smooth cutoff of ‖x‖+Ct between R−δ and R, with height M. Before (R−δ)/C the
cutoff is flat near x=0, hence smooth despite the norm there, and its PDE residual is
zero. It dominates w initially; comparison bounds w by it. At any strict interior
cone point choose δ smaller than its margin, making the cutoff zero there.
A witness is w=−t, C=R=1, or w=0. The conclusion introduces no constants; its cone
uses precisely the given C and R. The note's proof prose writes “0=ψ” in the initial
ball, which should read “0≤ψ”; the stated construction and theorem use the latter.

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

