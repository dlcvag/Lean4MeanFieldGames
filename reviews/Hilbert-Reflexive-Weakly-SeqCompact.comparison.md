# Fidelity comparison: Hilbert-Reflexive-Weakly-SeqCompact

Auditor: codex (OpenAI), 2026-11-24. No other comparison or audit fixture was read.

## Source premises recorded before inspecting the statement and Lean

Source: `literature/books/foundations/Friedman1982.pdf`, printed pp. 201, 207,
160–163 (PDF pages 104, 107, 84–85), read visually because this is a scanned PDF.
Citation metadata was used only to locate these passages first.

Definition 6.1.1 assumes a complete complex inner-product space H; its final
paragraph explicitly extends Sections 6.1–6.4 to real Hilbert spaces. There is
no separability or finite-dimensionality assumption. Corollary 6.2.6 says every
such H is reflexive and hence weakly complete, and every subset K of H is weakly
compact exactly when it is bounded and weakly closed.

The quantifiers must be read using Definition 4.10.2, printed p. 161: weak
convergence means convergence under every bounded scalar-linear functional;
weak completeness concerns every weak Cauchy sequence; weak compactness means
every sequence in K has a subsequence converging weakly to a point of K; weak
closedness means K contains the weak limit of each weakly convergent sequence
in K. Thus these are explicitly sequential notions, not an unstated
identification of topological compactness and sequential compactness.
Theorems 4.10.8 and 4.10.9, pp. 162–163, supply those consequences for a reflexive
Banach space. All subsets, all sequences, all continuous linear functionals
and all candidate limits are universally quantified; subsequence indices and
subsequential limits may depend on the sequence and K. No uniform numerical
constant is asserted.

## Binder and hypothesis inventory

The solution is `lean/AnalysisBase/FunctionalAnalysis/SeparableHilbert.lean:155`;
the challenge is `Challenges/AnalysisBase/FunctionalAnalysis/SeparableHilbert.lean:21`.
Their signatures agree. No project-defined structure or hypothesis bundle enters
this statement; the dual, double-dual map, bornology and filters are upstream objects.
Repeated binders are listed by their role, including the conclusion's witnesses.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| Universe levels of the scalar and Hilbert-space types | typing | No mathematical restriction. |
| `𝕜 : Type*` | standing | Scalar field in Definition 6.1.1. |
| `[RCLike 𝕜]` | standing | Real or complex scalars, both explicitly covered on p. 201. |
| `H : Type*` | source | Arbitrary Hilbert space. |
| `[NormedAddCommGroup H]` | standing | Underlying normed additive space. |
| `[InnerProductSpace 𝕜 H]` | source | Hilbert inner product and its compatible norm. |
| `[CompleteSpace H]` | source | Completeness in Definition 6.1.1(v). |
| Every double-dual element `Φ` implicit in `Function.Surjective` | source | Reflexivity is onto the entire continuous double dual. |
| Preimage `x : H` implicit in that surjectivity conclusion | source | May depend on `Φ`; evaluation at x equals Φ. |
| `u : ℕ → H` in the weak completeness clause | source | Every weak Cauchy sequence. |
| `f : StrongDual 𝕜 H` in the weak Cauchy assumption | source | Every continuous scalar-linear functional. |
| `CauchySeq (fun n => f (u n))` for every f | source | Exactly weak Cauchy, Definition 4.10.2. |
| `n : ℕ` in that scalar sequence | typing | Index of the sequence. |
| Existential `x : H` in the completeness conclusion | source | One weak limit for the whole sequence. |
| `f : StrongDual 𝕜 H` and `n : ℕ` in its convergence conclusion | source | The same x works for every functional. |
| `K : Set H` | source | Every subset; no convexity, separability or norm-closedness substitution. |
| `u : ℕ → H` on the compactness side | source | Every sequence in K. |
| `n : ℕ` and assumption `∀ n, u n ∈ K` | source | All its terms lie in K. |
| Existential `x : H` and condition `x ∈ K` | source | The subsequential weak limit lies in K. |
| Existential `φ : ℕ → ℕ` | source | A subsequence index map. |
| `StrictMono φ` | source | Strictly increasing indices, not repetition of one term. |
| `f : StrongDual 𝕜 H` and `n : ℕ` in subsequential convergence | source | A single subsequence converges for every functional. |
| `Bornology.IsBounded K` on the right side | source | Norm boundedness. |
| `u : ℕ → H` in weak sequential closedness | source | Every sequence. |
| `x : H` in weak sequential closedness | source | Every proposed weak limit. |
| `n : ℕ` and assumption `∀ n, u n ∈ K` in closedness | source | The sequence stays in K. |
| `f : StrongDual 𝕜 H` and convergence under every f in closedness | source | Weak convergence, not norm convergence. |
| `n : ℕ` in the closedness convergence expression | typing | Sequence index. |

## Source, note, and formal statement

The Statement reproduces all three source conclusions. It correctly spells out
the sequential convention instead of silently replacing it by a topological
one. The file name `SeparableHilbert` does not introduce a separability
hypothesis. `StrongDual` has a normed topology, but the statement tests its
elements separately, so it asks for weak convergence in H, not convergence in
the norm topology of its dual. The challenge and production types have the
same conjunctions and iff, including membership of the limit in K.

The completeness limit x may depend on u but not on f. In compactness, x and
φ may depend on K and u but not on f. These dependencies exactly match the
source. The reverse implication imposes weak sequential closedness, not the
strictly weaker assertion that K is norm closed. There is no unproved
subsequence assumption hidden in a project bundle.

An independent mathematical check is as follows. Riesz representation implies
surjectivity of the evaluation map. A weak Cauchy sequence is norm bounded by
uniform boundedness; its scalar limits define an element of the continuous
double dual, represented by x. For the compactness direction, pass to the
closed separable span of a given bounded sequence and use a diagonal argument
on an orthonormal basis, then weak closedness. Conversely, an unbounded K has
a sequence with norm exceeding its index; a weakly convergent subsequence
would be norm bounded. Applying sequential compactness to a weakly convergent
sequence and uniqueness of weak limits proves weak sequential closedness.
This works for nonseparable ambient H because only the sequence's span is
made separable.

## Definition, vacuity, and trap checks

No new definition is the audited target. The standard dual consists of actual
continuous linear functionals, and the double-dual embedding is evaluation,
not an arbitrary isomorphism. Its body/type and characterization are correct;
there is no quotient representative choice in this statement. All witnesses
are ordinary existential witnesses, with no zero fallback. There are no
integrals, derivatives, divisions, or potentially divergent sums.

The assumptions are inhabited by H=ℝ, H=ℂ, and ℓ². The zero Hilbert space is
also legitimate. K=∅ satisfies both sides with the expected vacuity of its
sequence premise; K={0} is a nonempty check. In infinite-dimensional ℓ² the
unit sphere is norm closed but not weakly sequentially closed: the basis
vectors converge weakly to zero. The theorem correctly excludes that set
from its right side. It does not infer weak compactness from L¹ boundedness,
assert L∞ duality, or use compact support on a restricted measure. All target
space hypotheses needed for the vector-valued setting are present.

The statement is readable standard Hilbert-space mathematics and is the full
three-part source assertion, not a weaker preparatory lemma.

## Mechanical warnings and verification limits

`python3 tools/mfg.py coherence` was run without `--write`. It printed no
warning or problem for this note or declaration and no nullary-Prop warning.
It exited 1 for two unrelated global problems: the built book and status
editions are out of date. Its three open-task warnings concern GPSM15/16
parameter results; its aggregate upstream-note count was 388. Those are not
evidence against this signature. This audit compares sources, types and
definitions; it did not rebuild Lean or record an audit.

Verdict: PASS
The source's premises and sequential quantifiers, the note, and the independent
challenge and production signatures agree without an excess hypothesis.

