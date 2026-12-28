# Fidelity comparison: Reflexive-Weakly-Sequentially-Complete

Auditor: codex (OpenAI), 2026-12-04. Independent source-first audit.

## Source premises and quantifiers (written before opening the note or Lean)

Source: Friedman, Foundations of Modern Analysis (Dover, 1982), Theorem 4.10.9,
printed p. 163 (PDF page 85), with Definition 4.10.2 on p. 161, the reflexivity
definition on p. 160, and the natural bidual embedding on p. 159. The real and
complex normed-space conventions were checked on pp. 124-125. Citekey
`friedmanFoundationsModernAnalysis1982` is in `bibliography/proposed.bib`.
Read the main checkout's `literature/books/foundations/Friedman1982.pdf`;
SHA-256 `1a205ffba93cfc75bcfae4bdc3878e220d2f33454dbd31c6bca6b75ff6d41e00`
matches the registry.

For every reflexive normed linear space X and every sequence x_n in X, if for
every bounded linear functional f in X* the scalar sequence f(x_n) is Cauchy,
there exists one x in X such that for every f in X*, f(x_n) tends to f(x).
The existential x precedes the universal test functional: it is independent of f
and works for the whole sequence, not just a subsequence. Scalars are real or
complex under the book's normed-space conventions. Reflexivity means that the
canonical evaluation embedding X -> X** is onto; the definition on p. 160 is
phrased for a Banach space. Thus completeness is present in the source convention
(and also follows from surjectivity of this isometric embedding). Neither
separability of X or X* nor a separately supplied norm bound is a premise.
The proof derives boundedness, extracts a weakly convergent subsequence by
reflexivity, and uses uniqueness of scalar Cauchy limits to conclude convergence
of the whole sequence. The limit may depend on X and x_n, but not on the test
functional; no uniform rate of convergence is promised.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level `u_1` | typing | No mathematical restriction on the carrier. |
| `{E : Type u_1}` | source | Arbitrary normed linear space X. |
| `[NormedAddCommGroup E]` | standing | Additive structure and separating norm from the book's normed-space convention. |
| `[NormedSpace ℝ E]` | ruled | Real case: plan.md section 14, target-space/scalar policy, and section 7, Restricted statements and project lemmas, decision of 22 November 2026. The Statement names real scalars and Fidelity explicitly excludes the complex case. |
| `hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)` | source | Reflexivity of the canonical embedding, not an arbitrary isomorphism with the bidual. |
| Bidual element quantified inside surjectivity | source | Every bounded linear functional on E* must be evaluation at some point of E. |
| Preimage point and its image equality inside surjectivity | source | The existential evaluation representative required by reflexivity. |
| `{x : ℕ → E}` | source | Arbitrary sequence in X. |
| `hx : ∀ f : StrongDual ℝ E, CauchySeq (fun n => f (x n))` | source | Definition 4.10.2's weak Cauchy condition. |
| `f : StrongDual ℝ E` within `hx` | source | Every continuous linear scalar functional, with no norm restriction. |
| `n : ℕ` in the hypothesis's evaluation sequence | source | The sequence index; starting at zero merely reindexes the book's sequence. |
| Conclusion witness `y : E` | source | One weak limit in the original space. |
| Conclusion test `f : StrongDual ℝ E` | source | All test functionals after choosing y. |
| `n : ℕ` in the conclusion's evaluation sequence | source | The whole original sequence. |
| Scalar convergence `Tendsto ... atTop (𝓝 (f y))` | source | Ordinary real convergence to f(y). |

There are no project-defined structures or bundled assumptions in the statement.
The upstream continuous-linear-functional bundle contains linearity and
continuity, exactly what the source means by X*. It contains no assumption that
the sequence converges. Normed space instances contain the usual algebra, norm
and scalar compatibility laws, not hidden compactness or completeness assumptions.

## Source against note; note against Lean

The source applies to real or complex spaces. The Statement explicitly says real,
and Fidelity acknowledges the omitted complex case. This is an allowed,
transparent restricted case under section 7, not a claim of full real-and-complex
coverage of the book's result. There is no exponent endpoint to omit. Completeness
need not be an additional Lean hypothesis: the canonical map is an isometry into
the Banach space E**, so its surjectivity implies completeness of E.

The production theorem and the challenge have identical signatures. The binder
order is correct: `∃ y, ∀ f, Tendsto ...`, not a separate point for each f.
The quantified dual is all continuous real linear functionals. There is neither
a separability assumption nor a supplied boundedness condition. `CauchySeq` is
ordinary scalar Cauchy convergence. The conclusion is convergence of x itself,
not just a subsequence or a weak-star limit in the bidual.

Definition checks: body PASS; carrier/type PASS; independence of representatives
PASS; characterization PASS; arbitrary-choice independence PASS.
`StrongDual ℝ E` abbreviates `E →L[ℝ] ℝ`
(`Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean:96`).
`NormedSpace.inclusionInDoubleDual` is the canonical evaluation map
(`Mathlib/Analysis/Normed/Module/DoubleDual.lean:58`), with
`inclusionInDoubleDual ℝ E x f = f x` by definition. Its surjectivity is therefore
exactly source reflexivity. No quotient representative, chosen isomorphism, or
conditional value is concealed in these definitions. The scalar limit is stated
by `Tendsto`, not by a totalized limit operator.

## Independent proof sketch and witness dependencies

For every f, the Cauchy sequence f(x_n) is bounded. Apply uniform boundedness to
the evaluation maps J(x_n) on the Banach space E*: there is a finite common
operator-norm bound C. Hahn-Banach gives ||J(x_n)||=||x_n||, so x_n is norm bounded.
For an alternative proof avoiding subsequence extraction, define
L(f)=lim_n f(x_n). Scalar completeness gives a genuine limit for each f. Taking
limits proves linearity, and |L(f)|<=C||f|| proves continuity, so L is in E**.
Surjectivity yields y with J(y)=L. Then f(x_n) tends to f(y) for every f.
This proves the reviewed real statement without assuming completeness or
separability of E separately, and validates the chosen setting independently.

The production proof instead extracts a subsequence from the bounded sequence
using reflexivity. For each f, scalar Cauchy convergence and uniqueness of limits
identify the full-sequence limit with the subsequence's f(y). This gives the same
conclusion. The auxiliary bound C may depend on the space and sequence but is
not a conclusion constant. The witness y depends on E and x and is independent
of f. In fact Hahn-Banach separates points, so y is unique, although uniqueness
is not required by the source's statement. No common rate of scalar convergence
is asserted.

## Vacuity, readability, and traps

The hypotheses hold for E=ℝ with x_n=0, for constant sequences in any real Hilbert
space, and for weak Cauchy sequences in infinite-dimensional reflexive spaces.
The zero-dimensional space is also legitimate, not an excluded endpoint.
There are no integrals, derivatives, divisions, or junk limit values in the target.
Every hypothesis has its standard functional-analysis meaning. This is the full
weak sequential completeness conclusion within the declared real setting.

The argument does not infer weak subsequential compactness from arbitrary L1
boundedness: reflexivity is explicitly required. It does not identify the dual
of L-infinity with L1. The vector-space structure and reflexivity requirements
are explicit; no unsupported vector-valued extension or compact-support claim
appears.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` was attempted without writing. It aborted before
printing statement warnings because the sandbox cannot open the shared
`~/WorkLocal/lean4mfg/memory.lock`. No successful coherence result is
claimed. Manually checking the signature, upstream definitions, and the
`disguised_theorems` rule in `tools/coherence.py` found no project-defined
nullary Prop or other project-defined bundle in the target's definition closure.
The imported `ReflexiveGeneral` results occur in the proof, not as hidden
premises of this target. No other auditor's comparison was read before this comparison was written. No build,
audit-record command, or writing git command was run.

The final form check detected an overwritten source-first prefix containing another comparison.
The auditor restored the original premises recorded earlier in this session and retained
only this independently written comparison; the verdict was unchanged by that inspection.

Verdict: PASS

The note accurately states the explicitly declared real case of Friedman's
weak sequential completeness theorem. Its quantifiers, canonical reflexivity
assumption, and full-sequence conclusion match Lean and the independent challenge.
The unsuccessful coherence execution remains an explicit verification limitation.
