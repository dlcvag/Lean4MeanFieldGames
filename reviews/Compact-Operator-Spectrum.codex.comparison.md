# Independent fidelity comparison: Compact-Operator-Spectrum

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises recorded before opening the note or formalization

Source: `literature/books/foundations/Brezis2011.pdf`, `Theorem 6.8, printed pp. 164–165 (PDF pp. 179–180), definitions printed pp. 162–163 and chapter convention printed p. 157`, bibliography key `brezisFunctionalAnalysisSobolev2010`. Read directly from the local source, before reading any note body, Fidelity section, Lean, challenge, or previous comparison.

E is a real Banach space (chapter standing assumption), T:E->E is a compact bounded linear operator, and dim E is infinite. The real resolvent consists of lambda for which T-lambda I is bijective; the real spectrum is its complement. Eigenvalues have nonzero eigenvectors. The theorem concludes (a) zero belongs to the spectrum; (b) every nonzero spectral point is an eigenvalue and conversely; (c) the nonzero spectrum is either empty (spectrum={0}), finite, or can be enumerated as a sequence tending to zero. The proof shows that for every positive epsilon there are only finitely many spectral points with absolute value >= epsilon. No self-adjointness, normality, Hilbert structure, reflexivity, or separability is assumed. Zero may or may not itself be an eigenvalue. Constants or enumeration choices depend on T, never restrict T.

Verdict: PASS

The source's real-spectrum theorem is preserved completely. Combining its separate zero-only case with the finite nonzero-spectrum case is logically equivalent, since the empty set is finite.

## Binder and hypothesis inventory

No project-defined structure or predicate occurs in the headline. Relevant upstream bundle fields and the spectral witnesses are included separately.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `E` | typing | Arbitrary carrier universe. |
| `E : Type*` | source | The universally quantified ambient space. |
| `[NormedAddCommGroup E]` | standing | Chapter 6 assumes Banach spaces throughout. |
| `[NormedSpace ℝ E]` | standing | The book's real-scalar convention; the source defines the spectrum as a subset of ℝ here. |
| `[CompleteSpace E]` | standing | Completeness from the chapter's Banach-space convention. |
| `hE : ¬ FiniteDimensional ℝ E` | source | Theorem 6.8 explicitly assumes infinite dimension. |
| `T : E →L[ℝ] E` | source | Arbitrary bounded real-linear endomorphism. |
| `T.toFun` | source | Its actual function E → E. |
| `T.map_add'` | source | The source operator is additive. |
| `T.map_smul'` | source | The source operator is real linear. |
| `T.cont` | source | Boundedness/continuity in the definition of K(E). |
| `hT : IsCompactOperator T` | source | The specified operator is compact. |
| Compactness witness `K : Set E` | source | Equivalent compact-neighborhood-image definition. |
| `IsCompact K` inside hT | source | Compactness of a containing set. |
| `T ⁻¹′ K ∈ nhds 0` inside hT | source | Contains a full neighborhood, equivalent by scaling to the unit-ball criterion. |
| `0 ∈ spectrum ℝ T` | source | Part (a). |
| Eigenvalue-set binder `μ : ℝ` | source | Real spectral/eigenvalue parameter in part (b). |
| `HasEigenvalue` witness vector in E | source | Expands to a nonzero vector v with T v = μ v. |
| Nonzero condition on the eigenvector | source | The source's eigenspace must be nontrivial. |
| Removal of `{0}` from both sets | source | The source equality is explicitly restricted to nonzero values. |
| Finite nonzero-spectrum alternative | source | Combines the source's zero-only and finite alternatives, without losing either. |
| `∃ u : ℕ → ℝ` | source | Enumeration of the infinite nonzero spectrum. |
| Sequence argument `n : ℕ` | source | The natural-number index; shifting from n ≥ 1 changes no content. |
| `Function.Injective u` | source | The source proof enumerates distinct spectral points. |
| `Set.range u = spectrum ℝ T \ {0}` | source | Enumerates every nonzero spectral point, not just a subsequence. |
| `Tendsto u atTop (nhds 0)` | source | Convergence to zero as n tends to infinity. |

No `excess` row occurs; there is no scalar or space generalization requiring a section 14 ruling.

## Source against note; note against formalization

The note retains infinite-dimensional real Banach E, an arbitrary compact bounded linear T, zero in the spectrum, equality with eigenvalues off zero, and the finite/infinite enumeration alternative. In particular it does not silently replace a general compact operator by a self-adjoint or normal one. The real rather than complex spectrum agrees with the definitions on printed pp. 162–163. Nonemptiness is justified here by infinite dimension and compactness, not by a false assertion that every real operator has nonempty spectrum.

Inspected `lean/AnalysisBase/FunctionalAnalysis/CompactOperators.lean:583` and `Challenges/AnalysisBase/FunctionalAnalysis/CompactOperators.lean:48`. Their signatures agree in all conjunctions, set differences, injectivity, range equality, and convergence. The challenge imports only Mathlib. The implementation establishes zero spectral membership, uses the nonzero Fredholm characterization, and constructs an enumeration from finite sets away from zero. The source proof on printed p. 165 supplies exactly the finite-away-from-zero property needed to enumerate the entire infinite set. A bijective enumeration of that set tends to zero: for any epsilon > 0, only finitely many points lie outside (-epsilon,epsilon), and injectivity lets each occur only once.

## Definition closure and semantic checks

`IsCompactOperator` is the actual compact-neighborhood-image predicate in pinned Mathlib `Analysis/Normed/Operator/Compact/Basic.lean:69`. For a linear map its equivalence with compact closure of the unit-ball image is proved at lines 184–195 and follows directly by homogeneity. With `T : E →L[ℝ] E` this is exactly the source's K(E), with no hidden Hilbert-space assumption.

In `Algebra/Algebra/Spectrum/Basic.lean:64–73`, the resolvent set is `{μ | IsUnit (algebraMap μ - T)}` and spectrum is its complement. In the algebra of continuous endomorphisms, algebraMap μ is μI and a unit is a continuous linear two-sided inverse. In a Banach space this is equivalent to bijectivity by the open mapping theorem (`ContinuousLinearMap.isUnit_iff_bijective`, `Analysis/Normed/Operator/Banach.lean:460`). The sign difference between μI-T and Brezis's T-μI preserves bijectivity, since multiplication by -1 is invertible. Thus the body and carrier characterize the source's real spectrum. The totalized `resolvent` function appearing nearby upstream is not used in this target, so its fallback zero cannot fake spectral invertibility.

`Module.End.HasEigenvalue` unfolds through `HasUnifEigenvalue` at exponent 1 to `eigenspace μ ≠ ⊥`; `eigenspace_def` identifies that space with ker(T-μI). It therefore demands a nonzero eigenvector, not merely the universally available zero vector. Coercing T to `Module.End` forgets topology without changing its action or scalar linearity. `FiniteDimensional` is the actual finite-generation proposition, not numeric `finrank`; its negation is the stated infinite dimension and cannot be satisfied merely because a numeric dimension defaults to zero.

These are choice-free predicates on genuine operators and scalar sets, with no quotient-representative ambiguity. Choosing an enumeration is allowed existentially. The spectrum and eigenvalue set do not depend on that choice. The natural-number sequence type and `atTop` quantify all sufficiently large indices; neither a finite filter nor a selected subsequence replaces the conclusion.

Vacuity is ruled out concretely by T=0 on real ℓ²(ℕ): zero lies in its spectrum and the nonzero spectrum is empty, which satisfies the finite branch. The diagonal T(e_n)=1/(n+1)e_n is compact, has the required infinite nonzero spectrum, and demonstrates why zero is not required to be an eigenvalue. A finite-rank projection gives the nonempty finite branch. Infinite dimension explicitly excludes E={0} and finite-dimensional rotation counterexamples to blanket real-spectrum nonemptiness. The statement excludes no valid endpoint and imposes no normality, separability, or reflexivity premise.

No integral, derivative, or division appears in the headline; the diagonal example has nonzero denominators. There is no scalar L∞ duality or L¹ subsequence assertion. All three source conclusions are present with their strongest relevant quantifiers. The target is the full real compact-spectrum theorem, not a weakened assertion about a single spectral point.

## Independence, mechanical evidence, and limits

The notes identify `antigravity` as author; this is an independent OpenAI-family comparison. No previous comparison, other-family report, or audit fixture was read. The original source premises above were written to this file before the note, its Fidelity text, the challenge, or implementation was opened. The source was extracted directly from the local PDF; selected pages were also rendered to verify mathematical typography.

The root auditor reports that the current read-only coherence check produced no target-specific warning and no zero-argument `Prop` warning for this target. Its global exit status was 1 because of stale generated book output. It additionally reported three unrelated GPSM task-status warnings and an aggregate of 331 missing upstream-definition notes. That is not a clean global coherence result. I expanded the definitions used here directly in the pinned Mathlib source rather than treating the absence of a target warning as semantic evidence.

This is a source-and-statement fidelity review, with textual inspection of definitions and relevant proof portions. No Lean build or kernel replay was run, and no new compilation result is claimed. No `audit`, `approve`, `review`, `object`, recording API, or Git write was performed. Only this assigned comparison file was changed for this target; existing formal-status text is not independent build evidence.
