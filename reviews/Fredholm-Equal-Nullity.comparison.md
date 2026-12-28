# Fidelity comparison: equality of Fredholm nullities

Auditor: codex. Date: 2026-11-24.

## Source premises recorded before reading the note body or Lean

Friedman, *Foundations of Modern Analysis*, §5.2, standing assumptions p.189,
Lemma 5.2.2, and Theorem 5.2.9 p.192 (`literature/books/foundations/Friedman1982.pdf`,
PDF spreads 98–100, inspected as images): X is a Banach space, T is a completely
continuous linear operator X→X, and λ is any nonzero scalar. Write Nλ=ker(λI−T)
and Nλ*=ker(λI−T*) in X and its continuous dual respectively. Both are finite
dimensional (Lemma 5.2.2) and have the same dimension (Theorem 5.2.9). The dual
operator is the transpose on linear functionals, with the same λ, not a Hilbert
adjoint with conjugated eigenvalue. No reflexivity or Hilbert structure is assumed.
The dimensions depend on X,T,λ; there is no uniform bound or existential constant.

## Source against note; note against Lean

The note states exactly the finite-dimensionality and equality of nullities
from Lemma5.2.2 and Theorem5.2.9. It does not replace the Banach transpose by
a Hilbert adjoint. The implementation
`lean/AnalysisBase/FunctionalAnalysis/CompactComplements.lean:585` and challenge
`Challenges/AnalysisBase/FunctionalAnalysis/CompactComplements.lean:57` have the
same parameters and all three conjuncts. The finite-dimensionality assertions
are essential and present, so `Module.finrank=0` in infinite dimension is not
being substituted for a genuine dimension statement.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level `u_1` | typing | Universe of the scalar carrier. |
| Universe level `u_2` | typing | Universe of the space carrier. |
| `𝕜 : Type u_1` | standing | The source's scalar field, real or complex. |
| `X : Type u_2` | standing | The source Banach space. |
| `[RCLike 𝕜]` | typing | Mathlib presentation of real or complex scalar arithmetic; no extra restriction on either source field. |
| `[NormedAddCommGroup X]` | standing | Additive normed structure of the Banach space. |
| `[NormedSpace 𝕜 X]` | standing | Compatible scalar action and norm. |
| `[CompleteSpace X]` | standing | Completeness in the standing Banach-space assumption on p.189. |
| `T : X →L[𝕜] X` | standing | Continuous linear endomorphism. |
| `hT : IsCompactOperator T` | standing | T is completely continuous (compact) in §5.2. |
| `μ : 𝕜` | standing | The arbitrary scalar λ of §5.2. |
| `hμ : μ ≠ 0` | standing | The nonzero-scalar restriction printed on p.189. |

The conclusion's dimension operations introduce no further quantified choices.
All hypotheses are accounted for above.

## Independent proof sketch and checks

Scale T by μ⁻¹. The unit ball in ker(I−T) is compact because there T acts as
the identity, so the kernel is finite dimensional. Schauder gives compactness
of the transpose and the same conclusion for its kernel. To compare dimensions,
choose bases for the two finite kernels and continuous dual coordinate functionals
by Hahn–Banach. If primal nullity were smaller than dual nullity, a finite-rank
perturbation annihilates the primal kernel and leaves a nonzero dual obstruction,
producing an injective I−K with K compact that is not onto, contradicting the
Fredholm alternative. Applying the same argument to T* and using the canonical
embedding of the primal kernel into the double-dual kernel gives the reverse
inequality. This is the argument printed on pp.192–193. It uses no finrank
convention to evade a dimension comparison and works for both source fields.

The bibliography entry `friedmanFoundationsModernAnalysis1982` is present in
`bibliography/proposed.bib:37` and the source scan is available. The empty
front-matter `sources` list is a catalog limitation, not a missing citation in
the note's Fidelity prose; no key was invented for this audit.

There are no project-defined bundles or structures in the target. Mathlib's
`IsCompactOperator` says a neighborhood of zero has image in a compact set;
for bounded linear maps this is the usual relative compactness of bounded
images. `StrongDual` consists of continuous linear functionals, and `T.precomp`
acts by f↦f∘T. In particular the transpose is complex linear, so μ is not
conjugated. All carriers are actual normed spaces/subspaces, not unspecified
representatives. Definitions have no arbitrary choice affecting their values.

Vacuity: T=0, μ=1 works in any real or complex Banach space, including infinite
dimensional ones; the zero-dimensional ambient space also causes no exception.
No derivatives, integrals, real coercions, or division occur in the statement.
The proof's rescaling by μ⁻¹ is protected by hμ. The theorem has no hidden
existential constant: all asserted subspaces depend only on X,T,μ. It is valid
without reflexivity. It does not identify (L∞)* with L¹, and its dual is the full
continuous dual. No claim uses boundedness in L¹ to obtain weak subsequences.
The target-space structure is the required Banach structure, not a missing
vector-valued assumption. There are no compact-support tests.

`mfg.py coherence` without `--write` printed no warning for this statement and
no zero-argument Prop warning. Its two failures concern stale generated book
editions; its GPSM15/16 task warnings and global upstream-note count are unrelated.
No new build, proof check, or audit-recording command was run by this audit.

Verdict: PASS
The note and independent challenge faithfully express Friedman's equal finite
nullities, including the finiteness needed to avoid the `finrank` junk value.
