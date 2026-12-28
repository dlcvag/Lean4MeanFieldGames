# Codex fidelity comparison

## Source reconstruction and audit order

The citation lookup inadvertently displayed the note and its generated Lean signature before this source reconstruction. No solution or challenge file or other auditor comparison had been opened. Thus the requested blind premises-first protocol was not fully achieved; this limitation is disclosed rather than claiming a blind reconstruction. The premises below were checked directly against the source before opening the solution and challenge files.

Source: `literature/books/foundations/EvansGariepy2015.pdf`, section 1.8, Theorem 1.38 and Definition 1.30. The theorem starts on printed p. 59 (the note's pp. 60–63 omit the statement page). Independently fixed finite dimensions n,m; a real linear functional L on continuous compactly supported maps from R^n to R^m; for every compact K, the supremum of L(f) over fields with support in K and Euclidean norm at most one is finite. The bound may depend on K. There exist a Radon measure mu and a mu-measurable vector field sigma, depending on L, with |sigma|=1 mu-almost everywhere, such that for every compactly supported continuous f, L(f)=integral f dot sigma dmu. Definition 1.30 specifies variation by the supremum over tests supported in each open set. No global mass bound or equality n=m is assumed in the source.

## Verdict and comparison

Verdict: PASS

The mathematical statement faithfully states the disclosed globally bounded, finite-mass restriction. This verdict concerns mathematical fidelity; the audit-order limitation above remains. The citation's first page should be 59, a locator error rather than a mathematical mismatch. The bibliography key identifies the checked revised 2015 edition.

Source against note: the Statement explicitly uses C_b, a single global C, and equal domain and target dimensions. The Fidelity section explicitly distinguishes the local source theorem and its potentially infinite mass. These restrictions are permitted by plan.md section 7, “Restricted statements and project lemmas”; this is not full coverage of Theorem 1.38. Coordinate tests suffice to recover representation on every compactly supported vector field by its finite coordinate decomposition. No representation on arbitrary noncompactly supported C_b fields is claimed. The source's polar presentation is replaced by the vector measure D=sigma mu; its variation is the Euclidean variation.

Note against Lean: `lean/AnalysisBase/FunctionalAnalysis/VectorRiesz.lean:277` and `Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.lean:33` have the same signature. Their local notation is exactly `EuclideanSpace ℝ (Fin d)`. The bound is on the operator norm on bounded continuous fields. The integral uses scalar multiplication against a vector measure, followed by its ith coordinate, not integration against a coordinate-sum norm.

## Binder and hypothesis table

Rows for restrictions cite the section 7 ruling; no project-defined bundle occurs in the statement. Mathlib bundle contents are unpacked below as well.

| Binder or hypothesis | Classification |
|---|---|
| d : natural number; equal domain and target dimension | ruled (plan.md section 7, Restricted statements and project lemmas; section 14, concrete Euclidean setting) |
| L : real linear functional on C_b, rather than C_c | ruled (plan.md section 7, Restricted statements and project lemmas) |
| L's additivity and real homogeneity | source |
| L's continuity for the global supremum norm | ruled (plan.md section 7, Restricted statements and project lemmas) |
| C : real global bound | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hC : 0 ≤ C | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hL : operator norm of L ≤ C | ruled (plan.md section 7, Restricted statements and project lemmas) |
| D : existential Euclidean-valued Borel vector measure | source |
| D's set function, empty-set zero and countable additivity | source |
| D's zero value on nonmeasurable sets | typing |
| D.variation(univ) ≤ ofReal C | ruled (plan.md section 7, Restricted statements and project lemmas) |
| φ : bounded continuous real function; underlying function and continuity | source |
| φ's bundled boundedness | typing |
| f : bounded continuous Euclidean field; underlying function and continuity | source |
| f's bundled boundedness | typing |
| i : Fin d | typing |
| HasCompactSupport f | source |
| x : Euclidean point, universally quantified in the coordinate identity | source |
| f(x)=φ(x)e_i for every x | ruled (plan.md section 7, Restricted statements and project lemmas; coordinate formulation) |

For φ, an available index i and the displayed coordinate identity imply that φ and f have the same support, so boundedness loses no test. Boundedness of compactly supported continuous f is automatic.

## Independent proof and witness dependence

Restrict L to C_c and apply Theorem 1.38 with m=n=d. Definition 1.30 bounds its variation on every open set by C, hence bounds its total mass by C. Form D(A)=integral_A sigma dmu. Its Euclidean variation is mu, and the polar representation gives the coordinate identities. This proves the restricted statement independently of the implementation. For d=0 the vector space is zero, L=0 and D=0, so allowing the zero dimension is harmless (plan.md section 14). The witness D can depend on d and L and the selected bound C; it precedes all φ,f,i and cannot depend on a test. In fact the compact-test restriction determines D uniquely, though this theorem does not assert uniqueness. No dimension-dependent loss in the mass bound is inserted.

## Definitions, traps, and nonvacuity

Mathlib's `VectorMeasure` is a countably additive vector-valued set function, with zero assigned to nonmeasurable sets. Its `variation` is constructed from the Euclidean norm, not the sum of coordinate variations. Its integral notation pairs scalars and vectors by scalar multiplication. Body: correct; carrier: finite-dimensional complete real Euclidean space; representative independence: no function quotient in the tests, and vector measures agree on Borel sets; characterization: the standard vector measure and total variation; arbitrary choice: no mathematical dependence on a selected representative. These verdicts also exclude a hidden project-defined proposition or structure assumption.

The bound by `ENNReal.ofReal C` gives finite variation; hC makes the conversion agree with C. Every bounded continuous φ is measurable and integrable against this finite variation. Thus neither the nonintegrable-integral fallback nor the incomplete-target fallback of the vector integral is used. No derivative or division occurs in the target. For a substantive nonzero example in d=1, L(f)=a f(0), C=|a|, D=a delta_0 satisfy the hypotheses and conclusion. C=0 forces L=0, and D=0 works. The empty index type at d=0 is legitimate zero-dimensional mathematics, not a vacuous assertion in positive dimensions. The finite-dimensional target supplies the required vector geometry. There is no L-infinity duality claim or L1 weak compactness claim. Readability and the BV application are adequate.

## Mechanical checks

`mfg.py coherence` printed no closure/argument-free-Prop warning for this statement. It exited with 12 generated-book mismatches elsewhere, including the related Vector-Riesz-Test-Fields note, and a general count of 448 upstream declarations without notes. Those are not extra hypotheses of this target. The reviewed signature uses only Mathlib objects; private proof constructions do not enter it. This audit read the statements, relevant proof and upstream definition bodies; it does not claim a new kernel replay. `mfg.py audit-form` was used to validate the comparison form.
