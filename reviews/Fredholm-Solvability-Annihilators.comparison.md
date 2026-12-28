# Fidelity comparison: Fredholm solvability by annihilators

Auditor: codex. Date: 2026-11-24.

## Source premises recorded before reading the note body or Lean

Friedman, *Foundations of Modern Analysis*, §5.2, standing assumptions p.189 and
Theorem 5.2.4 p.190 (`literature/books/foundations/Friedman1982.pdf`, PDF spreads
98–99, inspected as images): X is a Banach space, T a completely continuous linear
operator, and λ any nonzero scalar. The two assertions are
range(λI−T)=ker(λI−T*)⊥ in X and range(λI−T*)=ker(λI−T)⊥ in X*.
Orthogonality means annihilation by the dual pairing, not Hilbert orthogonality.
Equivalently, for every right-hand side y (respectively functional y*), solvability
is equivalent to annihilating the entire corresponding nullspace. No reflexivity,
uniqueness, or quantitative bound is asserted. The transpose is complex linear
when the scalar field is complex, without conjugating λ.

## Source against note; note against Lean

Both equalities of Theorem5.2.4 are retained. The note explicitly spells out
annihilation, preventing confusion with Hilbert orthogonality. The implementation
at `lean/AnalysisBase/FunctionalAnalysis/CompactComplements.lean:480` and challenge
at `Challenges/AnalysisBase/FunctionalAnalysis/CompactComplements.lean:41`
match exactly. The first equality uses `topDualPairing 𝕜 X`; the second uses its
flip, with kernels and ranges in the correct spaces. No closure operator weakens
the asserted range equality.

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
| `y ∈ X` in expanded first equality | source | Every possible primal right-hand side. |
| `f ∈ ker(μI−T*)` in expanded annihilator | source | Every obstructing dual nullvector. |
| `g ∈ X*` in expanded second equality | source | Every possible dual right-hand side. |
| `x ∈ ker(μI−T)` in expanded annihilator | source | Every obstructing primal nullvector. |

These last four are bound variables after expanding equality of sets and the
annihilator definition, not extra hypotheses imposed on T.

## Definitions and independent proof sketch

In Mathlib `S.orthogonalBilin B` has carrier
`{y | ∀ x ∈ S, B x y = 0}`. With the dual pairing B(f,x)=f(x), its first use
is precisely the annihilator of the dual kernel inside X. Flipping B gives
precisely the annihilator of the primal kernel inside X*. Thus body, carrier,
representative independence, characterization, and absence of arbitrary choice
all pass for these instantiated definitions.

Scale by μ⁻¹. For I−K with K compact, its range is norm closed: represent a
convergent sequence of images by vectors bounded modulo the kernel; otherwise
normalize, use compactness of K, and contradict distance one from the kernel.
A bounded sequence of such representatives has a convergent image under K,
which produces a preimage of the original limit. Closed range and Hahn–Banach
then give range(S)=ker(S*)⊥. Conversely, every continuous functional vanishing
on ker(S) descends to X/ker(S); the closed-range/open-mapping estimate makes
its induced functional on range(S) bounded, and Hahn–Banach extends it to X.
This gives range(S*)=ker(S)⊥. This proof is valid over R and C and does not
assume reflexivity or replace norm-closed range by weak-star closure.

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
Both exact solvability characterizations match the source and note, with the
correct dual pairings and no hidden closed-range hypothesis.
