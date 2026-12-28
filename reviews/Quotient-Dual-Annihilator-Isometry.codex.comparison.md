# Fidelity comparison: Quotient-Dual-Annihilator-Isometry

Auditor: codex. Source-first reconstruction recorded before reading the note body, Lean declaration, or challenge.

## Source premises and quantifiers

Brezis (2011), §11.2, Proposition 11.9, pp.353–354. Standing assumptions: E is a real Banach space, M is a closed linear subspace, E/M consists of cosets with quotient norm ‖[x]‖=inf_{m∈M}‖x−m‖, and π:E→E/M is the canonical quotient map. For every ξ∈(E/M)′, π′ξ=ξ∘π belongs to M⊥={f∈E′:∀m∈M,f(m)=0}; π′ is bijective from (E/M)′ to M⊥ and ‖π′ξ‖=‖ξ‖ for every ξ. Thus the dual of the quotient and the annihilator are linearly isometric. The inverse sends f∈M⊥ to [x]↦f(x), independently of representative. The canonical map depends only on E and M, not an arbitrary chosen isomorphism.

Source inspected: `literature/books/foundations/Brezis2011.pdf`; citation key `brezisFunctionalAnalysisSobolev2010` resolves in `bibliography/mfgv10_nn.bib` to this 2011 book (the key is unchanged).


## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `E` | typing | Lean universe bookkeeping. |
| `{E : Type*}` in the generalized normed setting | ruled | `plan.md` section 14, “The setting”: functional analysis may use normed spaces when completeness is unnecessary; independent proof below. |
| `[NormedAddCommGroup E]` | standing | The source's norm and additive vector-space structure. |
| `[NormedSpace ℝ E]` | standing | Real scalar field and compatible norm. |
| `M : Submodule ℝ E` | source | The closed linear subspace. |
| `hM : IsClosed (M : Set E)` | source | Closedness required by §11.2. |
| `f : StrongDual ℝ (E ⧸ M)` in norm equality | source | Every continuous linear functional on the quotient. |
| `e : StrongDual ℝ (E ⧸ M) ≃ₗᵢ[ℝ] M.orthogonalBilin (topDualPairing ℝ E).flip` | source | The surjective linear isometry supplied by π′. |
| `f : StrongDual ℝ (E ⧸ M)` in the formula for e | source | Formula holds for every quotient functional, with one fixed e. |
| `g : E′` in the annihilator carrier | source | Functionals in the full continuous dual. |
| `x : E` in the annihilator definition | source | Universally quantified test vector. |
| `x ∈ M` in the annihilator definition | source | Tests range exactly over the subspace. |

`Submodule`, `StrongDual`, and `LinearIsometryEquiv` are upstream Mathlib bundles; no project-defined bundle is used. For explicit bundle semantics: M contains 0 and is closed under addition and real scalar multiplication; quotient and ambient dual elements are linear continuous scalar-valued maps; e has a linear map, a two-sided inverse, and norm preservation. These are the stated source meanings, with inverse-map bookkeeping implementing bijectivity, not hidden hypotheses.

## Source, note, and Lean

The note correctly identifies Proposition 11.9, printed p.353 (proof continues on p.354), and explicitly discloses the change from Banach to normed E. Its three assertions match `lean/AnalysisBase/FunctionalAnalysis/Quotients.lean:78` and the independent challenge at `Challenges/AnalysisBase/FunctionalAnalysis/Quotients.lean:20`: range equals the annihilator, norms agree for every f, and there is a linear isometric equivalence whose underlying functional is f∘π. Thus the result identifies the canonical adjoint, not merely two abstractly isomorphic spaces.

The generalized setting is legitimate under plan.md §14 and serves the same quotient-space duality API. Here is an independent proof without completeness. Let q:E→E/M and A(f)=f∘q. Since q(m)=0 for m∈M, A(f) annihilates M. Conversely, for g annihilating M, define f([x])=g(x). If x−y∈M then g(x)=g(y), so this is well defined and linear. For every m∈M, |f([x])|=|g(x−m)|≤‖g‖‖x−m‖; taking the infimum gives |f([x])|≤‖g‖‖[x]‖. Hence f is continuous and ‖f‖≤‖g‖. Since ‖q(x)‖≤‖x‖, ‖A(f)‖≤‖f‖. Applying the preceding descent bound to g=A(f) gives the reverse inequality. Surjectivity of q gives injectivity of A. These constructions yield the required canonical linear isometry, using no completeness or nearest representative. This proves the exact generalized result.

The isometry e depends only on E,M; its formula fixes it uniquely on every f. No representative choices can change its values. The norm constant is exactly 1, independent of E,M,f. The norm-preserving map is onto the full annihilator and not a proper subspace, so the target is not weak.

## Definitions, vacuity, junk values, and traps

Definition-body check: PASS. `StrongDual ℝ X` abbreviates continuous linear scalar functionals. `topDualPairing ℝ E g x = g x`; with `.flip`, `M.orthogonalBilin` is exactly {g:∀x∈M,g x=0}, confirmed in Mathlib's `SesquilinearForm/Orthogonal.lean`. Carrier/type check: PASS. E/M is the actual algebraic quotient with its quotient norm; hM ensures that norm is separated, even though the code can reason about its seminorm without using hM. Representative independence: PASS by the explicit descent argument above. Characterization check: PASS, annihilation is both necessary and sufficient and the conclusion fixes the adjoint formula. Arbitrary-choice check: PASS, the inverse is uniquely determined by descent; no `Classical.choose` or fallback definition appears in the public statement.

Every coset has a representative, every submodule contains 0, and distance values are bounded below by 0. Quotient-norm infima therefore avoid both empty-set and unbounded-below junk values. Take E=ℝ² with Euclidean norm and M=ℝ×{0}; the quotient and annihilator are both one-dimensional and the correspondence is evaluation on the second coordinate with norm |a|. M=0 yields the identity duality and M=E yields two zero spaces. All assumptions are satisfiable. The proof uses approximate representatives, not an unsupported assertion that quotient norm minima are attained.

There is no claim that (L∞)′=L¹: all duals here remain full continuous duals, including if E happens to be an L∞ space. No derivative/integral, compact-support restriction, or L¹ subsequence claim occurs. Abstract real normed spaces and closed subspaces are ordinary, useful functional-analysis data. No excess hypotheses or lost source conclusions were found.

## Mechanical warnings

The root auditor ran read-only `python3 tools/mfg.py coherence` for this batch. It exited 1 because the built book edition is out of date. Its only open-task warnings concerned unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters; it also summarized 331 upstream declarations without notes. It emitted no statement-specific warning for this note and no zero-argument `Prop` warning for its statement closure. These unrelated repository findings do not supply a premise or alter this statement. No build or ledger write was performed for this comparison.

Verdict: PASS — The explicitly disclosed normed-space generalization is valid under plan.md §14, and all canonical identification and norm assertions match the source.
