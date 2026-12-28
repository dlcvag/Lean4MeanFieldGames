# Fidelity comparison: Lipschitz-Left-Inverse-Derivative

## Source premises reconstructed first

Source: `literature/books/foundations/EvansGariepy2015.pdf`, Theorem 3.3(ii), printed p. 107, proof p. 108. For each Euclidean dimension n and each pair of locally Lipschitz maps f,g:R^n->R^n, define Y={x:g(f(x))=x}. For Lebesgue-almost every x in Y, Dg(f(x)) Df(x)=I. The source proof establishes both derivatives exist on a full-measure subset of Y: Y minus their joint existence set is contained in the non-differentiability set of f union g of the non-differentiability set of g. Local Lipschitz maps preserve Lebesgue-null sets in equal dimensions. No global inverse, global Lipschitz bound, open Y, or positive measure of Y is assumed. The order of composition is Dg after Df.

These premises were recorded before opening the challenge or implementation. Citation metadata was used only to locate the source.


## Verdict and comparison

Verdict: PASS — Theorem 3.3(ii) is faithfully expressed, including genuine existence of both derivatives on the left-inverse set and the correct order of composition.

Reviewed `lean/AnalysisBase/GeometricMeasure/LipschitzInverseDerivative.lean:43` against `Challenges/AnalysisBase/GeometricMeasure/LipschitzInverseDerivative.lean:20`. Both conclude the two `DifferentiableAt` assertions and `(fderiv g (f x)).comp (fderiv f x) = id`, almost everywhere for volume restricted to Y={x:g(f(x))=x}. The note accurately distinguishes this from a global inverse-function theorem. It makes no openness, injectivity on all space, or nonsingularity premise.

## Binder inventory

| Binder or hypothesis | Classification | Meaning and source correspondence |
|---|---|---|
| `n : ℕ` | source | Common Euclidean dimension of the two maps. |
| `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` | source | First arbitrary map in Theorem 3.3(ii). |
| `g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` | source | Second arbitrary map. |
| `hf : LocallyLipschitz f` | source | Local Lipschitz regularity of f. |
| `hg : LocallyLipschitz g` | source | Local Lipschitz regularity of g. |
| `x` in the comprehension defining the restricted measure | source | Defines Y by g(f(x))=x; it is not a global inverse hypothesis. |
| `x` under the almost-everywhere quantifier | source | Lebesgue-almost every point of Y. |

No project structure, additional field, or local inverse witness is assumed. The continuous-linear-map identity is fixed, not an arbitrary operator.

## Definition comparison and independent proof

At `.lake/packages/mathlib/Mathlib/Topology/EMetricSpace/Lipschitz.lean:68`, `LocallyLipschitz` means that each point has some neighbourhood and some finite Lipschitz constant. Source Definition 3.1(iii), p. 102, asks for a Lipschitz bound on every compact subset. These notions agree for maps defined on all of R^n. In one direction use a compact closed ball about each point. In the other, finitely many local neighbourhoods cover a compact set, and a Lebesgue number gives a uniform bound for close pairs; continuity bounds the image on the compact set and hence controls pairs separated by at least that Lebesgue number. Thus no source regularity is dropped or strengthened. The local constants and neighbourhoods are existential inside the regularity predicates and can depend on the base point and the relevant map.

Definition checks: body PASS (local distance inequality, ordinary Fréchet derivatives and composition); carrier PASS (R^n to R^n with the Euclidean norm); representative independence PASS (pointwise maps, not quotient classes); characterization PASS (the actual equality set Y and actual derivative); choice independence PASS (unique derivatives at differentiability points, not selected matrices). Both maps are continuous, so Y is closed and the restriction has the intended Borel meaning.

My independent proof check follows the printed proof. Rademacher gives null exceptional sets N_f,N_g. A point of Y where g fails to be differentiable at f(x) belongs to g(N_g), because x=g(f(x)). Local Lipschitz maps in equal Euclidean dimensions preserve null sets by a countable neighbourhood cover. Hence both derivatives exist almost everywhere on Y. The locally Lipschitz function g composed with f minus the identity vanishes on Y and has derivative zero almost everywhere on that zero set by Theorem 3.3(i). The chain rule then gives Dg(f(x))Df(x)-I=0. This is not the invalid argument that the inverse image of any null set under a Lipschitz map must be null.

## Vacuity, junk values, and endpoints

The derivative-zero fallback of `fderiv` is excluded by the explicit differentiability conjuncts. They are conclusions, so the source's main differentiability work has not been assumed. In positive dimension the operator identity would itself exclude zero fallback, but the explicit conjuncts also make the zero-dimensional case honest. For n=0 all maps between singleton vector spaces are differentiable, and zero is also the identity continuous linear map; the result is true for a genuine dimensional reason. There is no integral or division in the target.

For f=g=id, Y is the whole space and the result is non-vacuous. For n=1, f(x)=|x| and g(x)=x, Y=[0,infinity), so the theorem applies on a proper set of positive measure without any global inverse. The exceptional boundary point zero does not invalidate the almost-everywhere statement. An empty or null Y is permitted by the source but does not force all instances to be empty or null.

There is no constant or witness in the conclusion whose permitted dependence could be lost. The exceptional null set depends on f,g and n. Every hypothesis has a familiar mathematical reading, and this is the whole of the claimed part (ii), not the chain rule under an additional assumed differentiability premise.

## Mechanical evidence and scope

The existing export was checked to be current before running `mfg.py coherence`; no rebuild was needed. The exported production statement agrees with its challenge statement, and the existing challenge-check record lists the target(s) as passed, with none unproved. This is existing compiled evidence, not a new kernel replay. Each target's exported local statement closure contains only that target theorem: no project-defined bundle, hidden structure field, or argument-free proposition occurs. `coherence.disguised_theorems` reports no warning for these targets.

The full coherence run reports an out-of-date ledger, two unrelated citation-relation errors, and the gradient-norm note's citation-locus error. It also reports the aggregate backlog of 388 upstream declarations without notes. These are not assertions that the present hypotheses include unproved theorems. No records or source files were changed. No other system's comparison was read.

Known traps checked: there is no compact-support/density claim, no identification of the dual of L-infinity, and no inference of weak compactness from an L1 bound. The ambient spaces are explicit finite-dimensional real Euclidean spaces; no missing infinite-dimensional or vector-valued integration hypothesis is hidden in the notation.

Form validation: `mfg.py audit-form` accepted all seven requested comparisons, including this one. A valid comparison form does not change its stated mathematical or metadata verdict.
