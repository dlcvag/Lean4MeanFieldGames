# Independent codex fidelity comparison: Convergent-Sequences-Dual

## Source-first reconstruction

Written on 2026-11-23 before opening the note, its Fidelity section, any relevant Lean or challenge, or any previous comparison. Source: `literature/books/foundations/Brezis2011.pdf`, canonical key `brezisFunctionalAnalysisSobolev2010`, Proposition 11.20, printed p. 359 / PDF p. 374, with sequence-space conventions on printed pp. 356-359 / PDF pp. 371-374 and proof continuation printed p. 360 / PDF p. 375.

The real space c consists of all convergent scalar sequences, equipped with the supremum norm. The space c0 consists of null sequences. The space ell1 consists of absolutely summable real sequences, with norm sum_k |u_k|. Coordinates in the book start at 1, an indexing convention only. For every continuous linear real functional phi on c there exists a unique pair (u,lambda) in ell1 x R such that for every x in c,

    phi(x) = sum_k u_k x_k + lambda lim_k x_k.

Moreover, ||phi|| = ||u||_1 + |lambda|. The pair depends on phi, not on x. Uniqueness concerns the representation itself, not merely representers additionally satisfying a norm condition. The source proof also establishes that every such pair defines a continuous functional. No statement about the full dual of ell-infinity being ell1 is made: the limit term is essential on c, and finite sequences are dense only in c0. Absolute summability of u and boundedness of x guarantee an actual convergent series. The limit exists for every element of c. The proof identifies u from the restriction to c0, and lambda = phi(1,1,...) - sum_k u_k. Thus neither the limit nor the coefficients are arbitrary choices.


## Source against note

PASS. The note retains the real space c with the supremum norm, an arbitrary continuous linear functional, one representing pair (u,l0) in ell1 x R, its formula on every convergent sequence, uniqueness of the representation, and the exact norm sum. Starting at coordinate 0 rather than 1 is a bijective reindexing, with no coordinate or endpoint lost. The note does not replace c by c0 or ell-infinity and does not omit the limit term.

The source's headline Proposition 11.20 is representation plus uniqueness and norm equality; these are all present. Although the source proof also constructs a functional for every pair, the theorem's coverage claim does not silently substitute a one-way weak pairing result for the headline representation. The converse interpretation mentioned in “Why it matters” is valid: an ell1 sequence paired with a bounded sequence is absolutely summable, the limit is linear on c, and the bound (norm(u)+abs(l0))*norm(x) gives a continuous functional.

## Note against Lean and challenge

PASS. Read `lean/AnalysisBase/FunctionalAnalysis/SequenceDuals.lean:364` and `Challenges/AnalysisBase/FunctionalAnalysis/SequenceDuals.lean:60`. Their signatures agree. The existential pair precedes every x and every candidate limit l, hence a single pair represents the whole functional. The uniqueness clause quantifies over all alternative u',l0' satisfying only the representation formula; it does not assume the norm identity to obtain uniqueness. That is the source's full uniqueness statement.

The characterization hC has BOTH directions. It therefore determines C to be exactly all convergent bounded sequences, rather than allowing an arbitrary smaller subspace with a vacuous implication. Every convergent real sequence is bounded, so the initial ambient ell-infinity type loses none of c. Closedness, stated in the note but not assumed separately in Lean, follows from this characterization: a uniform limit of convergent sequences has Cauchy tails by a three-epsilon estimate, and hence a real limit. The inherited submodule norm is the supremum norm.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `C : Submodule ℝ (lp (fun _ : ℕ => ℝ) ⊤)` | source | The source real linear space c, represented as a subspace of bounded real sequences. |
| `hC : ∀ x, x ∈ C ↔ ∃ l, Tendsto x atTop (nhds l)` | source | Exact membership definition of c from p. 357; it assumes no dual representation. |
| `x : lp (fun _ : ℕ => ℝ) ⊤` inside hC | source | Every bounded scalar sequence is tested for membership. |
| Existential `l : ℝ` inside hC | source | Existence of the sequence's real limit. |
| `Tendsto` inside hC | source | The convergence required by the definition of c. |
| `φ : StrongDual ℝ C` | source | An arbitrary continuous real linear functional on c. |
| Existential `u : lp (fun _ : ℕ => ℝ) 1` | source | One absolutely summable representing sequence. |
| Existential `l₀ : ℝ` | source | The coefficient of the limit term. |
| Universal `x : C` in the representation formula | source | The same representer works on all convergent sequences. |
| Universal `l : ℝ` in the representation formula | source | Any real number which is the limit of x; uniqueness of limits makes this equivalent to the source notation. |
| Premise `Tendsto x atTop (nhds l)` in that formula | source | Specifies that l is the actual limit, not an arbitrary scalar in the formula. |
| Formula `φ x = tsum (u_k*x_k) + l₀*l` | source | Exactly the representation in Proposition 11.20. |
| Equality `‖u‖ + abs(l₀) = ‖φ‖` | source | Exact source norm equality, not only an inequality. |
| Universal `u' : lp (fun _ : ℕ => ℝ) 1` | source | Every alternative absolutely summable sequence is tested for uniqueness. |
| Universal `l₀' : ℝ` | source | Every alternative limit coefficient is tested for uniqueness. |
| Alternative representation hypothesis | source | The only property required of a competitor is the same formula for every x and its limit. |
| Universal `x : C` in the alternative representation | source | Tests that competitor on the whole domain c. |
| Universal `l : ℝ` in the alternative representation | source | Tests its formula at the actual limit of every x. |
| `Tendsto` premise in the alternative representation | source | The same source limit condition as in the first formula. |
| Conclusion `u' = u ∧ l₀' = l₀` | source | Joint uniqueness of the representing pair. |
| Natural-number binders `n`, `k`, and the index in `fun _ : ℕ => ℝ` | typing | Coordinate variables for the source scalar sequence; the shift from one-based to zero-based indexing is harmless. |

There are no project-defined bundles or structure fields in this signature. The only bundled carrier C is a standard upstream submodule; its carrier and algebraic closure are fixed by hC. `StrongDual` and `lp` are upstream definitions, inspected below, not custom structures concealing the theorem as a field.

## Definitions, witnesses, and adversarial checks

Definition body: PASS. Inspected `Memℓp` and `lp` in `Mathlib/Analysis/Normed/Lp/lpSpace.lean`. `Memℓp f top` means the coordinate norms are bounded above, while at exponent 1 it means summability of the coordinate norms. `lp` is the corresponding subgroup of actual functions. Its norm at top is the supremum of the coordinate norms, and at 1 is their sum. Neither the finite-support p=0 branch nor a general-exponent endpoint is used here. Inspected `StrongDual` in `Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean`: it abbreviates the continuous linear maps C->R and carries the usual operator norm in this normed setting.

Carrier and characterization: PASS. C contains exactly the convergent sequences by hC, and its norm is inherited from ell-infinity. This is not merely a consistent test predicate: the reverse implication includes every convergent sequence. A satisfying C can be constructed directly as the submodule with carrier “there exists a real limit”; zero, addition, and real scalar multiplication preserve convergence. Thus hC is satisfiable and is not a disguised fixed theorem or an arbitrary axiom about the dual.

Representative independence: PASS. These sequence spaces are subtypes of functions, not almost-everywhere quotient classes. Each coordinate is unambiguous; extensional equality gives equality in ell1. Limits in R are unique since atTop on N is nontrivial and R is Hausdorff. Quantifying over l with a `Tendsto` premise expresses the actual limit without a fallback value.

Choice: PASS. Coefficients are characterized by u_k=φ(e_k), and l0=φ(1)-sum_k u_k. The implementation uses these constructions. Proof witnesses for membership or convergence are irrelevant to the functional or its values. There is no arbitrary selected limit in the public statement.

Witness dependence and full strength: PASS. The pair depends on φ (on the fixed characterized C), never on x or l. Evaluating alternative formulas at e_k forces every coordinate u'_k=u_k; evaluating at the constant-one sequence then forces l0'=l0. This checks joint uniqueness rather than separate existence of coordinates. No finite-dimensional, finite-support, nonzero-functional, or extra regularity hypothesis weakens the theorem.

Vacuity and substantive examples: PASS. The zero functional has u=0 and l0=0; coordinate evaluation at j has u=e_j and l0=0; the continuous limit functional has u=0, l0=1, and norm one. That last example checks the essential boundary term on constant sequences. The representation condition is not vacuous for x in C: hC explicitly gives a limit for every such x.

Junk values: PASS. For every u in ell1 and x in ell-infinity, sum_k abs(u_k*x_k) <= norm(x)*sum_k abs(u_k) < infinity. Thus both the main formula and all alternative-representer formulas use genuinely summable series, and `tsum` cannot default to zero through nonsummability. The proof explicitly establishes this domination in `hmul_summable`. The supremum norm is also meaningful: N is nonempty and the coordinate norms have a bound by `Memℓp`. No `fderiv`, integral, division, or `finrank` is used in the public statement.

Known traps and readability: PASS. This is c', not the full dual of ell-infinity; no false ell-infinity-dual identification follows. No bounded-L1 weak-subsequence assertion or vector-valued target is substituted. All sequences and functionals are real, and the concrete sequence-space abstraction exactly serves the cited book result under plan.md section 14.

Verdict: PASS


## Independence and mechanical scope

The note records `authored_by: ["antigravity"]`; this comparison is by codex. No earlier comparison or audit verdict was read. Only this comparison file was changed for this note. No build, audit/approve/review/object command, review-record update, commit, or push was performed.

The coordinating auditor supplied the result of a read-only coherence run: no warning specific to the requested notes and no zero-argument `Prop` warning. The global command exited 1 because of a stale generated book edition. It also reported three unrelated GPSM task-status warnings and an aggregate 331 upstream declarations missing notes. Those global findings do not certify these statements and are not silently treated as a clean global gate. This comparison independently inspected the mathematical statements and relevant definitions; it does not claim a fresh compilation or kernel replay. Existing generated “proof checked” labels were treated as status data, not as evidence of source fidelity.

Read-only `mfg.py fingerprint` result for this inspection: `9a173897cb60dadecf1030bb290bc03baab90da31fb5ba5f5dc62b34a546ea4f`. No record was made against it. Read-only form validation returned one PASS verdict line and no binder-table problems.
