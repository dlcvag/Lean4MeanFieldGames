# Fidelity comparison: Isometry-Spectrum-Closed-Disc

## Source premises reconstructed first

Source: `literature/books/foundations/Brezis2011.pdf`, Proposition 11.37, printed p. 370, and definitions on pp. 366 and 369. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies this book.

Before opening the target Lean and challenge, the source premises are: H is any complex Hilbert space; T is a bounded complex-linear operator on H; ∀u, ‖Tu‖=‖u‖; T is not unitary. The preceding definition says unitary means an isometry which is surjective, so the last premise is precisely non-surjectivity here. For every λ∈ℂ, λ is in the spectrum iff |λ|≤1. The spectrum is defined using failure of bijectivity of T−λI; on a Banach space a bounded bijection has bounded inverse. The result includes every boundary point and every interior point, not just a norm bound. No separability or finite-dimension assumption occurs and no witness or constant is produced.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| Universe level `u_1` | typing | Polymorphic carrier only. |
| `E : Type u_1` | ruled | `plan.md` section 14 permits the Banach-space generalization justified below. |
| `[NormedAddCommGroup E]` | ruled | `plan.md` section 14: normed additive part of the Banach setting. |
| `[NormedSpace ℂ E]` | ruled | `plan.md` section 14: no inner product is needed; the cited source supplies complex scalars. |
| `[CompleteSpace E]` | standing | Completeness of the source Hilbert space; retained for Banach resolvents and closed ranges. |
| `T : E →L[ℂ] E` | source | Arbitrary bounded complex-linear operator. |
| `hT : ∀ u, ‖T u‖ = ‖u‖` | source | The source's isometry condition. |
| `u : E` in `hT` | source | Every vector. |
| `hns : ¬ Function.Surjective T` | source | Not unitary, given the standing isometry premise. |
| `y : E` in expanded `Surjective T` | source | Surjectivity universally quantifies the target; the whole assertion is negated. |
| Existential preimage `x : E` in expanded `Surjective T` | source | Each target would have a preimage under T. |
| `μ : ℂ` in the left-hand set | source | Spectral parameter, universally compared by set equality. |
| `¬ Function.Bijective (T - μ • 1)` | source | Brezis's spectrum definition; not an additional theorem hypothesis. |
| `x₁ : E` in injectivity of `T - μ • 1` | source | First arbitrary source vector. |
| `x₂ : E` in injectivity of `T - μ • 1` | source | Second arbitrary source vector; equal images imply equality. |
| `y : E` in surjectivity of `T - μ • 1` | source | Arbitrary right-hand side. |
| Existential `x : E` in surjectivity of `T - μ • 1` | source | Preimage for that right-hand side. |
| `λ : ℂ` in the closed-disc membership condition | source | Every complex scalar with modulus at most one, including the boundary. |

No project-defined structure or predicate is used. `1 : E →L[ℂ] E` is the identity operator.

## Source, note, and Lean

The note faithfully identifies the source's third assertion, explains why non-unitary means non-surjective here, and openly generalizes the Hilbert setting to Banach spaces. Its stated spectrum is failure of bijectivity, exactly as Brezis defines it. The production target at `lean/AnalysisBase/FunctionalAnalysis/SpectrumBasics.lean:230` and its challenge agree binder for binder. Their conclusion is equality with the closed unit disc, not merely spectral containment, an eigenvalue claim, or an open-disc result.

Independent proof of the section 14 generalization: norm preservation gives ‖T‖≤1 and injectivity. For |λ|<1, the estimate ‖(T−λI)x‖≥(1−|λ|)‖x‖ makes T−λI bounded below. The resolvent's intersection with the open unit disc is relatively open. It is also relatively closed: if invertible T−λₙI approach an interior parameter λ, the above estimate gives a uniform bound on their inverses; the resolvent identity makes those inverses Cauchy in operator norm, and completeness produces an inverse at λ. The open disc is connected, and 0 is outside the resolvent because T is not surjective, so the entire open disc is spectral. Closedness adds the circle. Outside the closed disc the Neumann-series inverse exists since ‖T/λ‖<1. This proof uses only Banach-space completeness, no inner product, and proves precisely the generalized statement.

## Definitions, vacuity, and dependencies

Definition body: PASS; the explicit spectrum predicate is the source's nonbijectivity definition. Carrier: PASS; bounded endomorphisms of a complex Banach space and complex spectral parameters. Representative independence: PASS; no quotient representative. Characterization: PASS; bounded inverse theorem identifies algebraic bijectivity with invertibility in the continuous-operator algebra, so the explicit set is the standard spectrum. Choice: PASS; no default inverse appears in the target.

The conclusion produces no constants or witnesses. Every parameter λ is compared using the same T; no inverse is assumed in the theorem hypotheses. Hypotheses are non-vacuous: the unilateral right shift on complex ℓ² is a non-surjective linear isometry. They correctly exclude the zero space since every map on it is surjective. Non-surjectivity is necessary: on ℂ the identity's spectrum is {1}, not the full disc. The spectral endpoints |λ|=1 and λ=0 are explicitly included. No junk derivative, integral, `finrank`, or division appears. The known compact-support and Lp-duality/weak-L¹ traps are absent. Completeness of the vector space is present where the generalization requires it.

## Mechanical warnings and review scope

`python3 tools/mfg.py coherence` was run read-only for this batch. It emitted no warning for this statement and no nullary-`Prop` warning for its definition closure. Its exit status 1 was due to an out-of-date built book edition; the other reported warnings concerned unrelated paper tasks and uncovered upstream declarations. None is a hidden premise of this theorem. The production declaration and its independent challenge were inspected; no compilation or audit-recording command was run. No other system's comparison was read.

Verdict: PASS

The source clause, note and Lean target agree, with all setting changes explicitly justified above and no excess hypothesis.
