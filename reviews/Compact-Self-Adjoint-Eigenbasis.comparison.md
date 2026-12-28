# Fidelity comparison: Compact-Self-Adjoint-Eigenbasis

Auditor: codex. Date: 2026-11-24.

## Source premises, recorded before reading the note body or Lean

Brezis, local `literature/books/foundations/Brezis2011.pdf`, Theorem 6.11, printed pp. 167–168. Universally quantify a separable real Hilbert space H and a compact self-adjoint bounded linear operator T:H→H. There exists a Hilbert basis of H, finite or countable as appropriate, each vector an eigenvector of T. Zero is allowed as an eigenvalue, and ker(T) can be infinite dimensional; all nonzero eigenspaces are finite dimensional. The source constructs orthonormal bases of ker(T) and of each nonzero eigenspace and takes their union. Quantifiers are ∀H,T satisfying the premises, ∃ index set, orthonormal complete family and corresponding real eigenvalues. The basis and eigenvalues may depend on T and H; no uniform ordering or canonical choice is claimed. Completeness and real inner-product structure are standing Hilbert-space conventions, and separability is explicit.

The citation metadata alone was used to locate these sources. This source reconstruction was written before opening the note body, solution, or challenge.

## Binder and field inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe level | typing | Universe polymorphism. |
| H : Type* | source | The Hilbert space. |
| [NormedAddCommGroup H] | standing | Underlying normed additive structure of a Hilbert space. |
| [InnerProductSpace ℝ H] | standing | Real Hilbert-space convention in Brezis. |
| [CompleteSpace H] | standing | Hilbert means complete. |
| [SeparableSpace H] | source | Explicit separability premise in Theorem 6.11. |
| T : H →L[ℝ] H | source | Bounded everywhere-defined linear operator. |
| hT_compact : IsCompactOperator T | source | Compactness. |
| hT_sa : IsSelfAdjoint T | source | Self-adjointness. |
| w : Set H (existential) | source | The set of basis vectors; reindexing the source basis by its image. |
| b : HilbertBasis w ℝ H (existential) | source | An orthonormal complete family. |
| b.repr : H ≃ₗᵢ[ℝ] ℓ²(w,ℝ) | source | Standard Mathlib field encoding completeness and orthonormality, not an assumed extra premise. |
| w.Countable | source | Finite or countably infinite basis, as separability supplies. |
| ⇑b = Subtype.val | typing | Indexing by the actual vectors, rather than external labels; every basis can be reindexed injectively. |
| u : w | source | Every basis vector. |
| μ : ℝ (existential under each u) | source | An eigenvalue for this vector, including zero. |
| HasEigenvector: membership in eigenspace | source | T(bu)=μ bu. |
| HasEigenvector: b u ≠ 0 | source | Eigenvectors are nonzero. |

## Source → note → Lean

The signature at `lean/AnalysisBase/FunctionalAnalysis/SpectralCompact.lean:305` matches the challenge at `Challenges/AnalysisBase/FunctionalAnalysis/SpectralCompact.lean:35`. The note spells out the set indexing, countability, actual-vector enumeration, and nonzero eigenvector property. No nontriviality or infinite-dimensionality hypothesis is introduced. `Countable` includes finite sets and the empty set; the source's finite-dimensional and zero-space boundary cases are preserved. The eigenvalue μ is inside ∀u, so it can differ with the basis vector and can equal zero. The result does not discard the kernel.

Independent proof check: for every real μ choose an orthonormal basis of the closed eigenspace ker(T−μI), including μ=0. Different eigenspaces are orthogonal by self-adjointness. The union is an orthonormal family. Its orthogonal complement is T-invariant, and the compact self-adjoint restriction cannot have a nonzero eigenvalue because that would supply a vector already in the union's closed span. A compact self-adjoint operator with no nonzero spectral value is zero, so this complement is contained in ker(T), whose basis was already included. The complement is therefore zero. Separability makes the union countable; indexing by its distinct vectors gives the stated w and b. In the note's shorter argument, the missing explicit observation that the nonzero complement cannot carry the zero operator is supplied by its orthogonality to the already included zero eigenspace. The theorem does not depend on that omitted explanatory sentence.

## Definition checks and dependencies

No custom project structure or predicate is used in this target. **Body: PASS:** `IsCompactOperator` has the compact-neighborhood-image characterization, equivalent here to relative compactness of bounded images. `IsSelfAdjoint` on continuous endomorphisms of a real Hilbert space is equality to the Hilbert adjoint, equivalent to ⟨Tx,y⟩=⟨x,Ty⟩. **Carrier/type: PASS:** `HilbertBasis` packages a linear isometric equivalence H≃ℓ²(w,ℝ), so its vectors form an orthonormal complete family, not merely an algebraic or noncomplete orthogonal family. `Module.End.HasEigenvector` includes both the eigen-equation and nonzeroness. **Representative independence: PASS:** the vectors and maps are ordinary elements; subtype membership proofs do not affect them. **Characterization: PASS:** every textbook orthonormal complete basis yields this representation, and conversely. Reindexing by the image of the basis is possible because norm-one orthogonal vectors are distinct. **Choice/junk: PASS:** classical choice of bases is permitted by the existential conclusion; there is no assertion of a canonical basis and no totalized inverse or zero fallback.

The witnesses w,b may depend on H and T, and μ may additionally depend on the selected vector. This is precisely the source quantifier order. No eigenvalue ordering, uniform gap, nonzero-only spectrum, or universal basis independent of T is asserted.

## Vacuity, traps and strength

On H=ℝ, T=0 is compact and self-adjoint and the one-vector unit basis has eigenvalue zero. On H={0}, w=∅ is a valid basis and causes no false claim that an eigenvector exists. On infinite-dimensional separable ℓ², T=0 gives the usual infinite basis, all with zero eigenvalue; this checks the infinite-dimensional kernel case explicitly. No integral, derivative or division appears, and no L∞ identification, L¹ subsequence principle or support issue is involved. The theorem proves completeness of the eigenvectors and countability, not just existence of one eigenpair.

Verdict: PASS

The full compact self-adjoint eigenbasis theorem, including the zero eigenspace and finite/empty boundary cases, matches the source and independent challenge.

## Mechanical warnings and audit scope

The parent ran `python3 tools/mfg.py coherence` without `--write`. It printed no warning specific to these declarations and no zero-argument `Prop` warning for them. Its exit status was 1 because generated book/status editions were stale; it also reported three unrelated GPSM task warnings and a global count of 388 undocumented upstream declarations. This is not a claim that the whole coherence gate passed. No build or audit-recording command was run. No other system's comparison or seeded-test answer was read.
