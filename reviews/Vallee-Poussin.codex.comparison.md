# Fidelity comparison: Vallee-Poussin

Auditor: codex. Date: 2026-11-27.

## Source premises reconstructed before formal inspection

Source inspected: literature/books/foundations/Brezis2011.pdf, Problem 23 D1, printed p.468; standing definitions on p.466. In part D the measure space has finite total measure. F is any subset of L^1. G:[0,infinity)→[0,infinity) is continuous and G(t)/t→infinity as t→infinity. There exists one finite C such that ∫G(|f|)<=C for every f∈F. Conclusion: F is equi-integrable, meaning uniform L^1 boundedness, uniform small-set absolute continuity, and uniform spatial tails; the last condition is automatic on finite measure. Neither convexity nor monotonicity of G is assumed in D1. Delta can depend on epsilon and the family/G/C, never on an individual f or testing set.

These premises were written before opening the Lean statement or challenge. Citation metadata and source-location prose were consulted to locate the sources; no other comparison was read.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| α : Type* | standing | The arbitrary measure-space carrier of Problem 23. |
| {_ : MeasurableSpace α} | typing | Sigma algebra on the carrier. |
| μ : Measure α | standing | Source measure. |
| [IsFiniteMeasure μ] | source | Part D explicitly assumes finite total measure. |
| ι : Type* | typing | Indexing a family rather than a subset. |
| f : ι → α → ℝ | source | Arbitrary scalar family F. |
| hf : ∀ i, Integrable (f i) μ | source | F is a subset of L^1. |
| i : ι in membership and uniform bounds | source | All members, with constants independent of i. |
| G : ℝ → ℝ | typing | Total extension of the source half-line function; negative inputs are unused. |
| hG0 / _hG0 : ∀ t, 0≤t → 0≤G t | source | Nonnegative values on the source domain. |
| t : ℝ and 0≤t in hG0 | source | Every point of the nonnegative half-line. |
| hGc / _hGc : ContinuousOn G (Set.Ici 0) | source | Continuity on the source domain, including 0. |
| hG : Tendsto (fun t => G t / t) atTop atTop | source | Superlinear growth at positive infinity. |
| t : ℝ in the limit | source | The positive-infinity asymptotic variable. |
| C : ℝ | source | One finite uniform integral bound. |
| hC : ∀ i, lintegral (ofReal (G (abs(f i)))) ≤ ofReal C | source | Nonnegative-integral interpretation of the source bound. |
| x : α in hC | typing | Integration variable. |
| UniformIntegrable: UnifIntegrable f 1 μ | source | Uniform small-set absolute continuity from Problem 23(b). |
| UniformIntegrable: ∃ B : ℝ≥0, ∀ i, eLpNorm (f i) 1 μ ≤ B | source | Uniform L^1 boundedness from Problem 23(a). |

## Comparison and independent argument

Verdict: PASS

Brezis Problem 23 D1, the note, `lean/AnalysisBase/Lp/ValleePoussin.lean:32`, and the challenge agree. Production names the unused premises `_hG0` and `_hGc`; the underscore does not remove them from the statement. There is no convexity or monotonicity premise, so the forward theorem has not been narrowed to its converse's special witnesses. The extension of G to negative reals is harmless: the integral uses abs(f), and atTop eventually contains only positive arguments. No project-defined bundle is used.

I unfolded Mathlib's `UniformIntegrable` and `UnifIntegrable` in `MeasureTheory/Function/UniformIntegrable.lean`: the former is the conjunction of small-set absolute continuity and one finite uniform L^1 bound. On a finite measure space this is exactly source conditions (a),(b); (c) holds by taking the whole space. The use of all sets in the upstream small-set definition does not strengthen the source measurable-set formulation: a set of sufficiently small outer measure can be covered by a measurable set of nearly the same measure, and restriction is monotone. Strict versus non-strict tolerance inequalities are equivalent by halving epsilon/delta.

Independent proof: for any K>0, superlinearity yields T>0 with G(t)≥Kt for t≥T. Writing C+=max(C,0), the amplitude tail integral of abs(f_i) above T is at most C+/K, uniformly in i. On a measurable set A the remaining integral is at most T μ(A). First choose K to make the tail small, then delta to control the bounded part. Taking A to be the whole finite-measure space with a fixed K also gives the uniform L^1 bound. This establishes the exact conclusion and confirms that no spatial-tail hypothesis is missing here.

Continuity, hf and nonnegativity make G(abs(f_i)) a.e. measurable and nonnegative. The lower-integral bound is finite and thus proves its genuine integrability; a divergent integral cannot pass by becoming zero. `ofReal C` clamps a negative C to zero. This permits the zero-integral case but does not weaken the family conclusion: replace C by C+ to obtain an ordinary nonnegative bound. There is no division-by-zero problem at t=0 because the growth condition is a limit at infinity. G=t^2 with the zero family, or a uniformly bounded scalar family on a probability space, witnesses satisfiability.

The small-set delta and final L^1 bound may depend on G,C,μ and epsilon, but are uniform in i and the testing set. No sharp constant is claimed. This is uniform integrability, not the false assertion that L^1 boundedness alone gives weak compactness. Real-valued functions avoid vector-target assumptions. No compact-support or L^infinity-duality trap occurs, and the full criterion is stated readably.

## Mechanical checks and review scope

Ran `python3 -B tools/mfg.py coherence` without `--write`. It reported no statement-specific warning for this note, and no no-argument Prop in any of the ten audited statement closures. The run exited 1 because the built book edition is out of date. Its three open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; none is a premise or dependency of this statement. The aggregate message that 388 upstream declarations lack notes is a documentation backlog, not an extra hypothesis or a semantic pass certificate. These global issues were not changed.

This is a source/statement fidelity audit, not a fresh Lean build or an audit-record operation. The production signatures and definitions were read directly and compared with their challenges where present. No other review comparison or seeded-test fixture was read. Only the ten requested comparison files were written; no audit, approve, review, commit or other Git write was run.
