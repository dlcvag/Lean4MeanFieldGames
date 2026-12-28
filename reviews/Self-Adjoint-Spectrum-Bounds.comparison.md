# Fidelity comparison: Self-Adjoint-Spectrum-Bounds

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Brezis2011.pdf, §6.4, pp. 165–167, Proposition 6.9.

For every bounded self-adjoint T on a real Hilbert H, define m=inf_{||u||=1}(Tu,u), M=sup_{||u||=1}(Tu,u). Then spectrum(T)⊆[m,M], both endpoints belong to it, and ||T||=max(|m|,|M|). Nonzero H is implicit in the use of unit vectors; the zero space is an exception. Corollary 6.10 is the separate consequence spectrum(T)={0} implies T=0.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels on the carrier types | typing | Universe polymorphism adds no mathematical hypothesis. |
| H : Type* | standing | Ambient space, universally quantified. |
| [NormedAddCommGroup H] | standing | Normed additive vector-space structure. |
| [InnerProductSpace ℝ H] | standing | Real/complex scalar structure and, where stated, Hilbert inner product. |
| [CompleteSpace H] | standing | Completeness in the source’s Banach/Hilbert convention. |
| [Nontrivial H] | standing | Nonempty unit sphere is implicit in source extrema and its proof; the note makes the zero-space exception explicit. |
| T : H →L[ℝ] H | source | Explicit source data or assumption. |
| hT : IsSelfAdjoint T | source | Explicit source data or assumption. |
| u : Metric.sphere (0:H) 1, universally indexed in infimum and supremum | source | Explicit source data or assumption. |
| m := inf of the quadratic form on the unit sphere | source | Defined quantity, not an additional assumption. |
| M := sup of the quadratic form on the unit sphere | source | Defined quantity, not an additional assumption. |

## Comparison and adversarial checks

Source → note: Proposition 6.9 alone already contains all four asserted conclusions. The Fidelity reference to combining it with Corollary 6.10, and locating both on p.165, is bibliographically imprecise: Corollary 6.10 is on p.167 and says spectrum(T)={0} implies T=0. This does not change the statement, whose exact source is Proposition 6.9, pp.165–167. The real scalar convention is retained.

Note → Lean: implementation line 211 and challenge line 22 coincide. The binders hidden in the generated display are explicitly `u : Metric.sphere (0:H) 1` in the actual files. They are not all vectors, an empty subtype, or a bounded ball. `IsSelfAdjoint` uses the usual continuous-linear-map adjoint on a real Hilbert space, and `spectrum ℝ T` is the real resolvent complement of this bounded operator.

Junk extrema check: nontriviality supplies a nonempty sphere; Cauchy–Schwarz gives |⟨Tu,u⟩|≤||T|| on it, so both infimum and supremum are genuine finite real bounds. No default empty or unbounded real iInf/iSup is being used. On the zero space the source’s literal endpoint assertion would fail because the operator algebra is trivial and its spectrum empty; the note explicitly excludes it.

Independent check: for λ>M or λ<m, coercivity of λI−T or T−λI yields invertibility. Unit vectors approaching either quadratic extremum are approximate eigenvectors, so each endpoint is spectral. Polarization bounds the operator norm by max(|m|,|M|), and the reverse bound follows from the quadratic estimate. m,M depend only on T and the given inner product; there are no existential constants with concealed dependencies. T=I on ℝ gives m=M=1 and spectrum={1}. No compactness or separability assumption was inserted. The target is the full bounded self-adjoint theorem; the listed unrelated traps are absent.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.

