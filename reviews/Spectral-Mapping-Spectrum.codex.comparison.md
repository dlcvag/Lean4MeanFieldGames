# Fidelity comparison: Spectral-Mapping-Spectrum

Auditor: codex. Date: 2026-11-23.

## Source reconstruction, recorded before note and Lean inspection

Brezis (2011), §11.4, Proposition 11.32, printed p.367, equation (22): for every complex Banach space E, bounded complex-linear endomorphism T, and polynomial Q with complex coefficients, Q(σ(T))=σ(Q(T)). On p.366, σ(T) consists of λ for which T−λI is not bijective; on Banach spaces bijective bounded operators have bounded inverses. No compactness, self-adjointness, finite dimensionality, nonconstant-polynomial assumption or polynomial degree bound occurs in equation (22). The source's preceding nonempty-spectrum theorem implicitly uses a nonzero space; on the zero space both spectra here are empty, so this equality remains true. For constant polynomials on a nonzero space both sides are the same singleton. The set equality introduces no uniform constants; preimage spectral values may depend on T,Q and the chosen member of σ(Q(T)).

Source checked directly in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` resolves to the 2011 book. Only citation metadata was inspected before this reconstruction; no note body, project Lean, challenge, or other comparison was read.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| Universe `u_1` | typing | Size parameter only. |
| `E : Type u_1` | source | Arbitrary underlying space. |
| `[NormedAddCommGroup E]` | source | Complex Banach-space normed additive structure. |
| `[NormedSpace ℂ E]` | source | Complex scalar setting of Proposition 11.32. |
| `[CompleteSpace E]` | source | Banach completeness, needed to identify bijectivity with bounded invertibility. |
| `T : E →L[ℂ] E` | source | Bounded complex-linear endomorphism. |
| `Q : Polynomial ℂ` | source | Arbitrary complex polynomial, including constants. |
| Left set binder `μ : ℂ` | source | Candidate spectral value of Q(T). |
| Left condition `¬ Function.Bijective (aeval T Q - μ • 1)` | source | Source's spectrum defined by non-bijectivity of Q(T)−μI. |
| Image-function binder `t : ℂ` | source | Polynomial image of a scalar spectral value. |
| Right set binder `t : ℂ` | source | Candidate spectral value of T. |
| Right condition `¬ Function.Bijective (T - t • 1)` | source | Source's spectrum defined by non-bijectivity of T−tI. |

The upstream continuous-linear-map bundle contains function, linearity and continuity exactly as in the source. No project-defined structure or hidden field occurs, and no `Nontrivial E` or degree restriction has been added.

## Comparison and independent checks

Source against note: Proposition 11.32, equation (22), p.367 is correctly quoted in mathematical content. The source's complex Banach setting and arbitrary polynomial are retained. The note explicitly handles constant polynomials and the zero space. It carefully distinguishes spectrum from eigenvalues; it does not import the nonconstant condition needed for the neighboring point-spectrum assertion.

Note against Lean: `lean/AnalysisBase/FunctionalAnalysis/SpectrumBasics.lean:123` and `Challenges/AnalysisBase/FunctionalAnalysis/SpectrumBasics.lean:34` use the same signature and section binders. The two sets are literally defined by non-bijectivity, matching the note. The operator numeral `1` is the identity endomorphism; subtraction and complex scalar multiplication therefore form T−tI. `aeval T Q` is polynomial evaluation in the operator algebra, so powers mean iterated composition. `Function.Bijective` quantifies all vectors in the same space E; there is no surjectivity-only or dense-range substitute.

The Mathlib restatement claim was checked in `.lake/packages/mathlib/Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean:181`: `spectrum.map_polynomial_aeval` states the full polynomial image equality for a nontrivial complex Banach algebra, including constants. The implementation invokes it directly in the nontrivial branch. The local `mem_spectrum_iff_not_bijective` bridge applies `ContinuousLinearMap.isUnit_iff_bijective`; completeness guarantees a bounded inverse by the open mapping theorem. It also correctly accounts for the harmless sign change between μI−T and T−μI. In the subsingleton branch every endomorphism is bijective and both sets are empty, so the implementation covers all spaces in the Statement.

Independent proof check: for nonconstant Q, factoring Q−μ into linear factors over ℂ shows that Q(T)−μI is bijective exactly when every factor T−t_j I is bijective. For the reverse implication one uses commutation of these polynomial factors: if a product of commuting factors is invertible, each factor is invertible. Thus the spectra map as claimed. For constant Q=c and E nonzero, the complex Banach-space spectrum of T is nonempty, so its image is {c}; the spectrum of cI is also {c}. For E={0}, both are empty. This proves that retaining all polynomials and allowing the zero space introduces no missing boundary case.

Definition checks: the spectrum's carrier is ℂ, the non-bijectivity predicate is the source's exact characterization, and polynomial evaluation is a finite algebraic operation. There is no quotient representative, arbitrary choice, inverse junk value, or implicit point-spectrum replacement in the assertion. Using `¬Bijective` avoids defining a fallback inverse altogether. No derivative, integral or division occurs. A spectral preimage t may depend on μ,T,Q; there is no common root selection or uniform constant claimed.

Nonvacuity: E=ℂ, T=aI gives σ(T)={a} and σ(Q(T))={Q(a)} for every Q. Constants exercise the essential endpoint; Q=0 gives {0} on nonzero E, not an empty set caused by a polynomial-degree convention. Infinite-dimensional shift operators separate point spectrum from full spectrum and do not invalidate this conclusion. The theorem is the full complex polynomial spectral mapping theorem, not a compact-operator or finite-dimensional special case. All hypotheses are readable in standard functional-analysis language, and the Lp/support/weak-subsequence traps are not used.

Verdict: PASS

The note and both formal statements preserve the source's full polynomial range, Banach premise, and non-bijectivity notion of spectrum.

## Mechanical warnings and scope

The root auditor ran `python3 tools/mfg.py coherence` without `--write`. There was no warning for this statement and no zero-argument `Prop` warning in its closure. The command's failure was the unrelated built-book edition being out of date; its task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and it reported an aggregate 331 upstream declarations without notes. None supplies or hides a premise here. This is a source/statement audit, not a fresh compilation or kernel replay. No other comparison was read; no audit was recorded.
