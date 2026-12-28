# Fidelity comparison: Bounded-Inverse-Iff-Adjoint-Bounded-Inverse

Auditor: codex. Date: 2026-11-24.

## Source premises, recorded before reading the note body or Lean

Friedman, local image-only `literature/books/foundations/Friedman1982.pdf`, Theorem 4.13.4, printed p. 173 (PDF page 90), visually inspected along with Definition 4.13.1 on p. 172. Universally quantify a Banach space X, a normed linear space Y over the book's scalar field, and a bounded everywhere-defined linear map T:X→Y. A bounded inverse means an everywhere-defined bounded linear S:Y→X satisfying ST=id_X and TS=id_Y. The theorem says T has such an inverse iff its continuous-dual adjoint T*:Y*→X* does, and then (T*)^{-1}=(T^{-1})*. Completeness is required of X, not Y. The adjoint is (T*y*)(x)=y*(Tx). No closed-range, injectivity, surjectivity, reflexivity or finite dimension is separately assumed.

The citation metadata alone was used to locate these sources. This source reconstruction was written before opening the note body, solution, or challenge.

## Binder and field inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe levels | typing | Universe polymorphism. |
| 𝕜 : Type* | standing | The scalar field in Friedman chapter 4. |
| X : Type* | source | Domain space. |
| Y : Type* | source | Codomain space. |
| [RCLike 𝕜] | standing | Real or complex scalar convention, verified in Definition 4.1.1, printed p. 123 (PDF page 65). |
| [NormedAddCommGroup X] | source | Normed vector space X. |
| [NormedSpace 𝕜 X] | source | The scalar structure of X. |
| [NormedAddCommGroup Y] | source | Normed vector space Y. |
| [NormedSpace 𝕜 Y] | source | The scalar structure of Y. |
| T : X →L[𝕜] Y | source | Every bounded, everywhere-defined linear operator T. |
| [CompleteSpace X] | source | X is Banach; the source imposes no completeness on Y. |
| S : Y →L[𝕜] X (existential clause) | source | Candidate bounded inverse on all Y. |
| S.comp T = id_X (existential clause) | source | Left inverse identity. |
| T.comp S = id_Y (existential clause) | source | Right inverse identity. |
| R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y (existential clause) | source | Candidate bounded inverse of T* on all X*. |
| R.comp T* = id_Y* (existential clause) | source | Left inverse identity for T*. |
| T*.comp R = id_X* (existential clause) | source | Right inverse identity for T*. |
| S : Y →L[𝕜] X (universal identity clause) | source | Every inverse candidate, before assuming its two identities. |
| R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y (universal identity clause) | source | Every candidate for the adjoint inverse. |
| S.comp T = id_X (universal identity clause) | source | Premise identifying S as a left inverse. |
| T.comp S = id_Y (universal identity clause) | source | Premise identifying S as a right inverse. |
| R.comp T* = id_Y* (inside concluding iff) | source | One part of being the inverse of T*. |
| T*.comp R = id_X* (inside concluding iff) | source | Other part of being the inverse of T*. |

## Source → note → Lean

The entire signature at `lean/AnalysisBase/FunctionalAnalysis/AdjointComplements.lean:151` agrees with the challenge at `Challenges/AnalysisBase/FunctionalAnalysis/AdjointComplements.lean:42`. Both include the equivalence of existence and the identity of inverses, precisely as the note says. The composition order is correct: T*:Y*→X*, R:X*→Y*, so R∘T*=id_Y* and T*∘R=id_X*. No reflexivity, completeness of Y, closed-range assumption or invertibility assumption is silently added. Friedman explicitly requires the inverses to have domain the whole target; the formal two-sided equations capture that point.

The proposed bibliography key cited in Fidelity corresponds to the checked local Friedman volume. Leaving the `sources` list empty is a bibliographic registration matter, not a change of mathematical attribution. The note's RCLike field covers the source's real and complex choices.

Independent proof check: if S is an inverse, composition of dual maps reverses order and makes S* an inverse of T*. Conversely, an inverse R of T* yields ‖x‖≤‖R*‖‖Tx‖ by the natural bidual embeddings. Thus T is bounded below and has closed range since X is complete. Injectivity of T* says the range of T has zero annihilator; Hahn–Banach gives dense range. Hence T is onto and its inverse is bounded. Inverse uniqueness gives R=S*. The proof does not assume reflexivity or that arbitrary elements of X** lie in X.

## Definitions, dependencies and traps

No project-specific bundle or definition occurs in the statement. **Body/type: PASS:** `ContinuousLinearMap.precomp 𝕜 T` is the full Banach transpose φ↦φ∘T, with type Y*→X*. This is complex linear on the complex continuous dual; it is not the conjugate-linear Riesz identification with a Hilbert space. **Representative independence: PASS:** maps are ordinary continuous linear maps with extensional equality. **Characterization: PASS:** the two identities are exactly a bounded everywhere-defined two-sided inverse. **Choice/junk: PASS:** no totalized inverse operation is used. Existence is explicitly quantified, so there is no default inverse at nonunits. The standard `ContinuousLinearMap` packages its function, additive/scalar laws and continuity, all already contained in the source phrase “bounded linear”; there are no custom hidden fields.

S and R may depend on X,Y,𝕜,T but are unique when they exist. No estimate with an uncontrolled constant is asserted. The second clause quantifies every S,R rather than choosing a favorable pair.

For satisfiability choose X=Y=ℝ, T=id, S=R=id. For the noninvertible boundary take T=0 on ℝ: both existence assertions are false, and the iff is true for the correct reason. The theorem includes the zero vector space without an unnecessary nontriviality premise. There are no integrals, derivatives, divisions, support conditions or L¹ compactness arguments, and no identification of (L∞)* with L¹. The statement is the complete two-sided invertibility theorem, not merely a one-sided implication.

Verdict: PASS

Both the equivalence and the inverse identity match Friedman, the note and the independent challenge.

## Mechanical warnings and audit scope

The parent ran `python3 tools/mfg.py coherence` without `--write`. It printed no warning specific to this statement and no zero-argument `Prop` warning for it. Its exit status was 1 because generated book/status editions were stale; it also reported three unrelated GPSM task warnings and a global count of 388 undocumented upstream declarations. This is not a claim that the whole coherence gate passed. No build or audit-recording command was run. No other system's comparison or seeded-test answer was read.
