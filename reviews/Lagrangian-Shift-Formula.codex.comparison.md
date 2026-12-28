# Lagrangian-Shift-Formula — fidelity comparison (codex)

Source premises reconstructed before opening the note, its Lean, or its challenge:
`literature/books/Tran2021/chapter-periodic.tex:1023-1046` assumes a continuous, spatially integer-periodic Hamiltonian, with convex superlinear momentum sections, and fixes arbitrary p ∈ ℝⁿ. Chapter standing assumptions at lines 32 and 71-78 include continuity and uniform coercivity. Line 1040 identifies the conjugate in q of H(x,p+q) with L(x,v) − p·v, for every x,v. L is the Legendre supremum from `chapter2-HJ.tex:704-707`. The algebraic identity is pointwise in x and needs no spatial periodicity; any standalone auxiliary formulation must make finiteness of those real suprema legitimate. There is no existential constant or special choice of p, x or v.

Verdict: PASS

The algebraic assertion is exactly the computation at `literature/books/Tran2021/chapter-periodic.tex:1040`. The note accurately calls it a project lemma rather than a separately numbered source theorem. Its local assumptions at y, with no conditions at other spatial points, are sufficient. The target at `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLagrangian.lean:112` and its counterpart in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLagrangian.lean` have the same binders and equality, including the minus sign and order p+q of the shift.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, finite-dimensional real Euclidean setting | standing |
| `H : ℝⁿ → ℝⁿ → ℝ`, needed only at fixed y | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `y : ℝⁿ`, arbitrary spatial point | source |
| `hconv : ConvexOn ℝ univ (H y)` | source |
| `hsup : Superlinear (H y)` | source |
| `p : ℝⁿ`, arbitrary momentum shift | source |
| `v : ℝⁿ`, arbitrary dual velocity | source |
| `z` in the shifted Hamiltonian lambda | typing |
| `q` in the shifted Hamiltonian lambda | source |
| Momentum variable in the conjugate supremum | source |
| Variable tending to norm-infinity in `Superlinear` | source |
| Dual functional `innerSL ℝ v`, standard Euclidean identification | standing |

No project structure with additional fields is assumed. `ConvexOn` is Mathlib convexity on the full space, not local convexity or strict convexity; `Superlinear` is the project limit predicate whose body is checked below.

Independent proof: a finite real convex function on all of ℝⁿ is continuous, so q·v−H(y,q) is bounded above on compact balls. For large ‖q‖, superlinearity bounds H(y,q) below by (‖v‖+1)‖q‖; Cauchy–Schwarz then bounds the expression above by −‖q‖. Its supremum is finite and its indexing set is nonempty. Translation q↦p+q is a bijection, and q·v=(p+q)·v−p·v. Thus the shifted supremum is the old finite supremum minus p·v. This also shows why removing all spatial assumptions and retaining assumptions at y only is legitimate under the project-lemma ruling. The Lean proof explicitly provides boundedness on both sides before using real suprema. No constants or optimizer witnesses appear in the conclusion; p,y,v are all unrestricted.

Definition checks:

- Body: PASS. `lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean:31` evaluates the extended-real conjugate at `innerSL ℝ v` and takes `toReal`. `lean/AnalysisBase/Spec/Convex/Basic.lean:39` defines that conjugate as the supremum of the linear pairing minus H. Symmetry of the real inner product gives the source pairing q·v.
- Carrier/type: PASS. Finiteness just proved makes `EReal.toReal` the usual real Legendre transform. Finite-dimensional convex continuity supplies the local bound; superlinearity alone for an arbitrary discontinuous function would not suffice.
- Representatives: PASS. These are functions on Euclidean space, with no quotient representatives. Values of H away from y never enter either side.
- Characterization: PASS. The supremum defines the actual conjugate, not merely a function satisfying one Fenchel inequality. `Superlinear` at `lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean:40` is the limit of H(q)/‖q‖ along `comap norm atTop`, so it imposes growth in every large-norm direction.
- Arbitrary choice/junk: PASS under the hypotheses. No `Classical.choose` defines L. The conjugate is neither infinity because q=0 gives a finite lower value and the preceding estimate bounds it above. The division at q=0 in `Superlinear` is ignored by norm-infinity. For n=0 the space is a singleton and the identity is simply −H(y,0)=−H(y,0); the vacuous growth filter does not corrupt the conjugate.

Vacuity test: H(z,q)=½‖q‖²+A(z) works with arbitrary real A. Then the two transforms are ½‖v‖²−A(y)−p·v and ½‖v‖²−A(y), so the sign is checked explicitly. A useful stress test of the guard is n=1, H=0, p=v=1: dropping the hypotheses makes each conjugate +∞ and each `toReal` zero, so the proposed identity would read 0=−1. The present hypotheses exclude that failure. This is not a counterexample to the audited statement.

Readability and strength: the statement is a transparent momentum-translation identity, with a real purpose in the shifted Cauchy problem. It asserts equality for every velocity, not an inequality or a single special shift. None of the compact-support, L∞-duality, vector-space, or L¹ compactness traps occurs. Citations were checked against the local Tran source; no comparison by another system was consulted.

Mechanical check and scope: `mfg.py coherence` was run without `--write`. It exited 1 solely with `docs/ledger.csv is out of date`, and also noted 371 upstream declarations without notes. It printed no statement-specific warning, including no zero-argument Prop warning, for these targets. This is not a claim that the whole-project coherence gate passed. The relevant specification bodies were inspected directly; no hidden fixed proposition was found. No ledger regeneration, build, audit recording, approval, or Git write was performed. This is a source/statement audit, not a fresh kernel replay. The final comparison form was checked with `mfg.py audit-form`.

A whitespace-normalized text comparison of the complete target signatures against their challenges found exact matches for every target of this note (seven target signatures across the five notes). This confirms textual agreement; it is not a new compiled challenge check.
