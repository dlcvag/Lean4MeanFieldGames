# Codex fidelity comparison

## Source reconstruction and audit order

The citation lookup inadvertently displayed the note and its generated Lean signature before this source reconstruction. No solution or challenge file or other auditor comparison had been opened. Thus the requested blind premises-first protocol was not fully achieved; this limitation is disclosed rather than claiming a blind reconstruction. The premises below were checked directly against the source before opening the solution and challenge files.

Source background: `literature/books/foundations/EvansGariepy2015.pdf`, section 5.1, Definitions 5.1–5.2 and Theorem 5.1, printed pp. 194–195. U is open in R^n, f is locally integrable on U, and for every relatively compact open V in U the supremum of integral f div(phi) over C_c^1(V;R^n) fields of norm at most one is finite. For every such f there exist a Radon measure mu on U and a mu-measurable sigma:U to R^n of unit norm mu-a.e., with integral f div(phi)=-integral phi dot sigma dmu for every C_c^1(U;R^n) field. These witnesses depend on f. The source does not print the finite-vector-measure uniqueness lemma being audited. Its proof uses uniform approximation of continuous compactly supported tests by smooth tests with support remaining in a relatively compact open subset of U. The present lemma therefore needs an independent proof, not attribution as a transcription of Theorem 5.1.

## Verdict and comparison

Verdict: PASS

This is a correct, accurately disclosed project lemma, rather than an attributed transcription. The mathematical verdict is subject to the audit-order limitation disclosed above. The bibliography identifies the checked revised 2015 edition; the cited pp. 194–195 contain the background theorem as described.

Source against note: the source constructs the derivative measure and does not state this uniqueness lemma. The note says precisely that, carries the project-lemma tag, and gives an independent regularity argument. Thus no BV assumption has secretly disappeared from a claimed restatement. Plan.md section 7 permits this project lemma with the independent proof below.

Note against Lean: `lean/AnalysisBase/FunctionalAnalysis/VectorRieszOpen.lean:112` and `Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.lean:43` agree, including the finiteness instance, complement mass hypothesis and all three conditions on the scalar test. Smoothness means C-infinity, the support is compact in the ambient Euclidean space, and its closed support lies inside the open set. The conclusion is equality of the entire vector measure to zero, not merely vanishing of its total mass.

## Binder and hypothesis table

There are no project-defined bundles. Hypotheses specific to this unprinted lemma are classified under the explicit project-lemma ruling rather than pretending the source states them.

| Binder or hypothesis | Classification |
|---|---|
| d : natural number, Euclidean domain and target dimension | ruled (plan.md section 7, Project lemmas; section 14, concrete Euclidean setting) |
| Ω : subset of Euclidean space | ruled (plan.md section 7, Project lemmas) |
| hΩ : Ω is open | ruled (plan.md section 7, Project lemmas) |
| μ : Euclidean-valued Borel vector measure | ruled (plan.md section 7, Project lemmas) |
| μ's set function, empty-set zero and countable additivity | ruled (plan.md section 7, Project lemmas) |
| μ's zero value on nonmeasurable sets | typing |
| IsFiniteMeasure μ.variation, meaning finite total variation | ruled (plan.md section 7, Project lemmas) |
| hsupp : variation(Ω complement)=0 | ruled (plan.md section 7, Project lemmas) |
| htest : all specified scalar tests have zero vector integral | ruled (plan.md section 7, Project lemmas) |
| φ : Euclidean space to real numbers, universally quantified in htest | ruled (plan.md section 7, Project lemmas) |
| ContDiff real infinity φ | ruled (plan.md section 7, Project lemmas) |
| HasCompactSupport φ | ruled (plan.md section 7, Project lemmas) |
| tsupport φ ⊆ Ω | ruled (plan.md section 7, Project lemmas) |
| x : integration variable over Euclidean space | typing |

## Independent proof and dependence

Finite Borel variation on Euclidean space is regular. Fix a compact K in Ω. For every positive eta, outer regularity gives an open U containing K with variation(U minus K)<eta. Choose a smooth cutoff φ between zero and one, equal to one on K, with compact support in U intersect Ω. The zero-test assumption and the integral bound give ||μ(K)||≤variation(U minus K)<eta. Therefore μ(K)=0. Inner regularity then approximates every Borel A contained in Ω by such compact K, giving ||μ(A)||≤variation(A minus K) arbitrarily small. Finally split an arbitrary Borel A into A intersect Ω and A minus Ω. The second piece has zero variation by hsupp, so μ(A)=0. The conventional zero values on nonmeasurable sets give equality as Mathlib vector measures. This proves the full project statement, including the finite-dimensional vector target. There is no existential conclusion or hidden constant. The auxiliary cutoffs may depend on K,U,eta; htest quantifies over all of them before the conclusion is used.

## Definitions, traps, and nonvacuity

The upstream vector-measure body, Borel carrier, norm-based variation and scalar-multiplication integral have their standard meanings. Body verdict: correct. Carrier verdict: correct, with a complete finite-dimensional Euclidean target. Representative independence: the statement is about Borel measures, not arbitrary choices of densities. Characterization: equality on all Borel sets characterizes the zero measure. Choice dependence: none in the statement; cutoff choices are only proof witnesses. No project-defined structure hides a hypothesis.

Smooth compactly supported φ is bounded and measurable. Finiteness of the variation gives its integrability, and completeness of the target rules out the second vector-integral fallback. No junk derivative, division or nonintegrable integral is used. In particular, support in Ω is separately required: compact support alone relative to a restricted measure would not suffice. The complement condition cannot be dropped: in d=1, Ω=(0,1) and μ=delta_2 give zero on every specified test but μ is nonzero. Conversely μ=0 satisfies all assumptions for every open Ω; the hypotheses are not inconsistent. If Ω is empty, hsupp directly forces zero variation; if d=0, the target is the zero space. Both endpoints are meaningful. Requiring zero only for smooth tests is enough by the argument above, without presupposing vanishing on continuous tests. No weak L1 compactness or false duality assertion is involved. The statement is readable and proves the actual uniqueness ingredient it advertises.

## Mechanical checks

`mfg.py coherence` emitted no closure/argument-free-Prop warning for this target. It reported 12 generated-book mismatches in the repository and 448 upstream declarations without notes. None is an additional assumption of this statement; a related Vector-Riesz-Test-Fields book mismatch was among the output. Relevant implementation lines 65–142 explicitly prove integrability and use regularity as in the independent argument. No build or new kernel replay is claimed. `mfg.py audit-form` was used to check this comparison's form.
