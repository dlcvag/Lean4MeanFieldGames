# Fidelity comparison (codex, 2026-11-23)

## Source reconstruction recorded before reading the statement or Lean

I checked `literature/books/foundations/Brezis2011.pdf`, Chapter 5, printed pp. 131-132 and 143-144. The bibliography key `brezisFunctionalAnalysisSobolev2010` correctly resolves to the 2011 Springer book despite the key's year suffix. The chapter works with a real vector space H, a positive-definite symmetric bilinear scalar product, its induced norm, and completeness. Theorem 5.11 quantifies over every separable Hilbert space H and asserts existence of an orthonormal basis. On p. 143 the source defines such a basis as a sequence of unit, pairwise orthogonal vectors whose linear span is dense. The proof on p. 144 starts from a countable dense set and performs Gram-Schmidt, skipping dependent vectors. Its sequence notation implicitly treats infinite dimension; the finite and zero cases require finite or empty index sets. No preassigned basis or norm bounds are assumed, and the basis is allowed to depend on the Hilbert space and a dense sequence chosen in its proof.

## Source against note

The note accurately states the real theorem, repairs the source's implicit infinite-sequence convention by allowing a subset S of N, and explicitly identifies the complex version as a project extension. I also checked Section 11.4, printed pp. 364-365: it says Chapter 5 applies to the underlying real Hilbert space and lists projection and representation examples; it does not itself state a complex orthonormal-basis theorem. The note correctly avoids claiming it does. The production docstring still overstates Section 11.4 as saying “the complex case is unchanged”; this is an attribution defect in that comment, but the audited note explicitly corrects it and its mathematical statement is accurate.

The scalar extension is allowed by plan.md section 14's functional-analysis setting, subject to an actual proof sketch and identified use. The note identifies Fourier expansions on the torus (where complex Hilbert spaces naturally occur) and separable Sobolev-space Galerkin constructions. My independent proof sketch for both fields: start with a countable dense sequence, process it successively by subtracting its orthogonal projection on the finite orthonormal family already constructed, discard a zero residual, and normalize any nonzero residual. Every input vector lies in the span accumulated by its step. Thus the resulting finite or countably infinite orthonormal family has dense span. The same argument uses the complex inner product with conjugation in the appropriate slot and is valid over every RCLike field, which is a copy of R or C. Its index set can be the subset of successful step indices in N. For the zero space take S empty. This proves the extension without treating real orthogonality as complex orthogonality.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| 𝕜 : Type* | ruled | Real/complex scalar extension explicitly disclosed by the note; plan.md section 14, functional-analysis setting and target spaces, with the independent proof sketch and Fourier use above. |
| [RCLike 𝕜] | ruled | The same real/complex extension under plan.md section 14; standard copies of the two scalar fields, not a hypothesis on H's reflexivity or basis. |
| H : Type* | source | The universally quantified Hilbert space. |
| [NormedAddCommGroup H] | standing | Chapter 5's induced norm and additive structure. |
| [InnerProductSpace 𝕜 H] | ruled | Source real inner product, extended to complex inner products under plan.md section 14 with the proof sketch above. |
| [CompleteSpace H] | standing | Completeness is part of “Hilbert space” in Chapter 5. |
| [TopologicalSpace.SeparableSpace H] | source | Theorem 5.11's separability hypothesis. |
| ∃ S : Set N | typing | An index subset accommodates finite, countably infinite, and zero-dimensional spaces. It adds no input hypothesis. |
| ∃ e : S → H | source | The orthonormal-basis witness, after choosing its countable indexing. |
| ∀ i : S, norm(e i)=1 in Orthonormal | source | Source definition, p. 143, unit lengths. |
| ∀ distinct i j : S, inner(e i,e j)=0 in Orthonormal | source | Source definition, p. 143, pairwise orthogonality; complex scalar extension is classified above. |

There are no project-defined structures or bundles in the statement. Orthonormal, Submodule.span, and topologicalClosure are Mathlib definitions; no theorem-like field is hidden in an input structure.

## Note against Lean, dependencies, and traps

The note, production target, and challenge all say there exist S : Set N and e : S → H, orthonormal over 𝕜, with the topological closure of the 𝕜-linear span of range(e) equal to the whole space. This is a Hilbert basis (dense finite linear combinations), not a Hamel basis. Mathlib's `Orthonormal` expands to unit norms and pairwise zero inner products. Its complex inner-product slot convention differs from some books, but zero orthogonality and unit norms are invariant under that convention. `topologicalClosure = top` is norm density, the topology the source uses.

The existential S and e may depend on H, its scalar field and Hilbert structure, and noncanonical choices such as a countable dense sequence. The theorem asserts existence only; it does not claim a canonical basis or a basis independent of H. Its proof may use choice to select and reindex a basis, which is legitimate for this existential conclusion and does not define an arbitrary choice as a canonical mathematical object. There is no numerical constant whose dependence can be lost.

Nonvacuity: H=R with S={0} and e(0)=1 is a witness; H=C over C has the same one-element witness. For H={0}, the empty index set is necessary and correct. Infinite-dimensional examples include l2 over R or C. Completeness and separability are actual Hilbert-space assumptions rather than hidden theorem hypotheses. The conclusion also happens to have useful variants without completeness, but that does not make the source's Hilbert-space premise excessive.

No totalized derivative, integral, quotient representative, division by zero, or finite-dimension default occurs in the statement. A normalization in the proof is used only after testing the residual is nonzero. The full existence and density result is present; there is no weak substitute for the source theorem. Readability is standard functional analysis, and the complex target has an identified use. No L-infinity duality claim or L1 weak compactness claim is made; no compact-support interpretation occurs.

## Mechanical warnings and verification limits

The root auditor ran read-only `python3 tools/mfg.py coherence` for this audit. It exited 1 because the built book is stale; its unrelated warnings concerned three GPSM notes with open tasks and upstream declarations without notes. It printed no warning for this statement, including no zero-argument Prop warning. No project-defined parameterless proposition occurs as an assumed hypothesis here. Production and challenge signatures were compared textually, and the relevant Mathlib definitions were inspected. No Lean rebuild, audit/approve/review, git write, or reading of another system's comparison was performed.

Verdict: PASS — The note and Lean agree, the real source theorem is preserved including finite and zero-dimensional cases, and the explicitly disclosed complex extension has a valid independent proof under plan.md section 14. The stale attribution in the production docstring should be corrected separately.
