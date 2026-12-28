# Fidelity comparison: Convolution-Adjoint-Identity

Auditor: codex (OpenAI), 2026-11-23. This is an independent fidelity comparison, not an audit record.

## Source premises, recorded before reading the note body or Lean

Only the note citation metadata was used to locate the source before this section was written. The checked source is `literature/books/foundations/Brezis2011.pdf`, H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), matching bibliography key `brezisFunctionalAnalysisSobolev2010` despite the key suffix.

Proposition 4.16, printed p.105 (PDF p.120), under the conventions in section 4.2, p.92 and section 4.4, p.104: fix the Euclidean dimension N and Lebesgue measure. For every exponent 1 <= p <= infinity, its conjugate p' satisfies 1/p+1/p'=1, including (1,infinity) and (infinity,1). For every real-valued f in L1, g in Lp and h in Lp', the integrals of (f*g)h and g(check(f)*h) exist and are equal; check(f)(x)=f(-x). Lp functions are taken modulo almost-everywhere equality. Convolution is the almost-everywhere defined integral of f(x-y)g(y). The proof explicitly establishes absolute integrability of f(x-y)g(y)h(x) on the product space before using Fubini. No compact support, pointwise boundedness, extra integrability hypothesis on the product, or restriction to strict interior exponents is assumed. There is no existential constant.

## Verdict and comparisons

Verdict: PASS

Source to note: the Statement preserves all three function spaces, conjugacy including both endpoints, the reflection, and the equality. Its explicit integrability conclusions make explicit what Brezis proves before interchanging the integrals. Note to Lean: the production declaration in `lean/AnalysisBase/Lp/ConvolutionSupport.lean:46` and the independent challenge at `Challenges/AnalysisBase/Lp/ConvolutionSupport.lean:20` have matching signatures. There is no stronger assumed Fubini condition: integrability of both outer products is concluded.

## Binder classification

| Binder or hypothesis | Classification | Source and meaning |
| --- | --- | --- |
| `d : ℕ` | standing | Euclidean dimension, section 4.4; the harmless zero-dimensional case is checked below. |
| `p : ℝ≥0∞` | source | The exponent of g, including 1 and infinity. |
| `q : ℝ≥0∞` | source | The conjugate exponent called p' in the book. |
| `hpq : ENNReal.HolderConjugate p q` | source | Exactly the standing conjugacy relation of p.92. |
| `hpq.inv_add_inv_eq_inv` | source | The sole inherited HolderTriple field is p⁻¹+q⁻¹=1; no hidden positivity or strict-interior restriction. |
| `f : EuclideanSpace ℝ (Fin d) → ℝ` | source | Arbitrary real scalar kernel. |
| `g : EuclideanSpace ℝ (Fin d) → ℝ` | source | Arbitrary real Lp function. |
| `h : EuclideanSpace ℝ (Fin d) → ℝ` | source | Arbitrary real Lq function. |
| `hf : Integrable f volume` | source | f in L1. |
| `hg : MemLp g p volume` | source | g in Lp, with a.e. measurability included. |
| `hh : MemLp h q volume` | source | h in Lq, with a.e. measurability included. |
| Bound `x` in each integral and product | typing | Integration/evaluation variable on the fixed Euclidean space. |
| Bound `y` in the reflection `f (-y)` | typing | Dummy variable defining the source's check(f). |

The scalar, norm, topology and measure instances are the canonical ones on Euclidean space and ℝ, not caller-supplied extra hypotheses. There are no project-defined bundles in the statement.

## Definitions and traps

- Body: PASS. Mathlib's `convolution` in `Mathlib/Analysis/Convolution.lean` is ∫t f(t)g(x-t); `convolution_lsmul_swap` makes it ∫t f(x-t)g(t), exactly Brezis's convention. `lsmul ℝ ℝ` is ordinary real multiplication, and reflection has the correct minus sign.
- Carrier/type: PASS. Real-valued functions with `MemLp` or `Integrable` represent the source's a.e. classes. In the pinned Mathlib, `MemLp` is finite `eLpNorm`, whose definition also enforces a.e. strong measurability; it is not just a possibly-junk finite real norm. `HolderConjugate` is `HolderTriple p q 1`, whose one field was inspected in `Mathlib/Basic/ENNReal/Holder.lean`.
- Independence of representatives: PASS. Null changes to either convolution input do not change the integral (translations/reflection preserve null sets); null changes to h do not change the outer integral or integrability.
- Characterization: PASS. Conjugacy forces p,q>=1 and excludes zero; it admits (1,infinity), (infinity,1) and interior conjugates. The two explicit integrability conjuncts and the actual convolution integral characterize the claimed identity.
- Choice/junk: PASS. Young gives a.e. existence of both convolutions; Hölder gives integrable products. The totalized convolution may be assigned zero at exceptional points where its integral does not exist, but these lie in a null set and neither conclusion can be produced merely by a junk outer integral. No chosen representative, derivative or arbitrary numerical witness is used.

Independent proof check: integrate the absolute value of f(x-y)g(y)h(x), bounded by ||f||₁||g||p||h||q using Young and Hölder; Fubini then gives the adjoint identity. This works at both endpoints. The hypotheses are inhabited by nonzero compactly supported bounded functions (and by zero); in dimension zero they reduce to products on a singleton, so the identity still holds. There is no vector-duality or L∞-dual claim and no weak compactness inference from L1 boundedness. The full source result, not a preliminary estimate, is stated readably.

## Witness dependence

There is no existential constant, subsequence or auxiliary choice in the conclusion. Integrability certificates carry no numerical data, and the equality holds for every admissible triple f,g,h. The integration variables have no effect on parameter dependence.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` emitted no warning for this declaration, and no zero-argument `Prop` warning in its definition closure. The command exited 1 because the generated book edition is out of date; its three task-status warnings concern GPSM15/16, and its aggregate upstream-note backlog is unrelated to a mathematical hypothesis here. No generated file was refreshed. This comparison checks the source, note, production signature, independent challenge signature and the relevant definition bodies; it does not claim a new build, kernel replay or recorded approval. No other auditor's comparison or seeded expected verdict was read.
