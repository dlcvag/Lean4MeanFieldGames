# Fidelity comparison: Convolution-Essential-Support-Subset

Auditor: codex (OpenAI), 2026-11-23. This is an independent fidelity comparison, not an audit record.

## Source premises, recorded before reading the note body or Lean

Only the note citation metadata was used to locate the source before this section was written. The checked source is `literature/books/foundations/Brezis2011.pdf`, H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), matching bibliography key `brezisFunctionalAnalysisSobolev2010` despite the key suffix.

Proposition 4.18, printed p.106 (PDF p.121, visually checked because text extraction loses the overbar): for every real-valued f in L1(R^N) and g in Lp(R^N), 1 <= p <= infinity, supp(f*g) is contained in the CLOSURE of supp(f)+supp(g). Definition 4.17 on pp.105-106 defines essential support as the complement of the union of open sets where the function is zero almost everywhere; it is invariant under changes on null sets. The sum is the Minkowski sum, and the closure is essential for arbitrary closed supports. There is no compact-support assumption and no extra assumption of pointwise existence of convolution. Theorem 4.15 supplies almost-everywhere integrability. No constant or witness occurs.

## Verdict and comparisons

Verdict: PASS

Source to note: the closure over the Minkowski sum, both endpoint exponents, and the essential (a.e.-invariant) support agree with Proposition 4.18. The overbar was verified in the rendered source page; replacing it by the sum alone would be unjustified. Note to Lean: `lean/AnalysisBase/Lp/ConvolutionSupport.lean:180` and `Challenges/AnalysisBase/Lp/ConvolutionSupport.lean:43` state the same inclusion with the same hypotheses. The proof does not use the Lp assumptions to obtain the bare inclusion, but retaining them faithfully gives Brezis's meaningful convolution, with a.e. convergence supplied by Young.

## Binder classification

| Binder or hypothesis | Classification | Source and meaning |
| --- | --- | --- |
| `d : ℕ` | standing | Euclidean dimension in section 4.4. |
| `p : ℝ≥0∞` | source | Exponent from Proposition 4.18, including infinity. |
| `_hp : 1 ≤ p` | source | The precise lower exponent bound. |
| `f : EuclideanSpace ℝ (Fin d) → ℝ` | source | Real-valued kernel. |
| `g : EuclideanSpace ℝ (Fin d) → ℝ` | source | Real-valued function to convolve. |
| `_hf : Integrable f volume` | source | f belongs to L1. |
| `_hg : MemLp g p volume` | source | g belongs to Lp. |
| Implicit point quantified by `⊆` | typing | An arbitrary point of essential support is asserted to lie in the closed sum. |

There are no project-defined structures, bundle fields, or additional variable measure/topology instances. All spaces and measures in the signature are canonical Euclidean ones.

## Definition assessments

- Body: PASS. For a measurable open U, `(volume.restrict (Function.support f)) U = 0` is equivalent to f=0 a.e. on U. Mathlib's `Measure.support` is the set where every open neighborhood has positive restricted measure. Its complement is therefore exactly the union of the source's open a.e.-zero sets. The local `essential_support` theorem also proves this equivalence, closedness and a.e. vanishing off the set.
- Carrier/type: PASS. This is a closed subset of the original Euclidean space, not the pointwise support of a selected Lp representative. The set sum uses ordinary addition of points.
- Independence of representatives: PASS. A.e.-equal functions have the same nonzero set up to a null set, hence the same restricted measure and support. A.e.-equal convolution inputs give the same convolution a.e. and the same essential support.
- Characterization: PASS. The measure-support expression characterizes the complement of the maximal open a.e.-zero set. For the indicator of the rationals in positive-dimensional space it is empty, whereas its ordinary topological support is all space; thus the expression distinguishes the key trap in Brezis's discussion.
- Choice/junk: PASS. No representative or witness is chosen by this definition. `MemLp` ensures measurability and finite extended norm. By Young, convolution exists a.e. under the hypotheses. Outside the sum of essential supports, the integrand is zero a.e., so its integral is a legitimate zero, not merely a totalized nonintegrable integral. Closing the sum then accounts for essential support.

Independent proof sketch: let Sf,Sg denote the essential supports. For fixed x outside Sf+Sg, almost every y has f(y)=0 when y is outside Sf and g(x-y)=0 when x-y is outside Sg; translation and reflection preserve the exceptional null sets. The product is zero a.e. Thus pointwise convolution vanishes there. The essential support of any function is contained in the closure of its pointwise support, giving the result. This argument requires no closedness of the unclosed sum.

The assumptions are satisfiable, e.g. with indicators of finite-measure balls; all p including 1 and infinity are retained. For d=0, supports are subsets of a singleton and the assertion holds directly. Nothing invokes compact support on a restricted domain, vector-valued duality, or weak sequential compactness. No constants/witnesses occur in the conclusion, and the displayed inclusion is the full source theorem.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` emitted no warning for this declaration, and no zero-argument `Prop` warning in its definition closure. The command exited 1 because the generated book edition is out of date; its three task-status warnings concern GPSM15/16, and its aggregate upstream-note backlog is unrelated to a mathematical hypothesis here. No generated file was refreshed. This comparison checks the source, note, production signature, independent challenge signature and the relevant definition bodies; it does not claim a new build, kernel replay or recorded approval. No other auditor's comparison or seeded expected verdict was read.
