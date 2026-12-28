# Fidelity comparison: Euclidean-Spatial-Gradient

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

GPV, local `literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 1 pp. 9-10, equations (1.1),(1.9), and Chapter 3 p. 19, equation (3.1): x is in Euclidean R^d (or a periodic model), t is in [0,T], and u is real valued. Dx u differentiates in x at fixed t; the classical solution setting supplies differentiability (C1 in the verification theorem). The gradient is the vector representing the differential under the standard Euclidean inner product. It must not include a time derivative. A total derivative operator outside the differentiability domain requires an explicit caveat.

Verdict: PASS — the Euclidean gradient is correctly encoded, with a disclosed zero extension outside differentiability.

## Binder table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| d : Nat | standing | Finite Euclidean dimension. |
| u : EuclideanSpace real (Fin d) → real | source | Scalar spatial function, or time slice. |
| x : EuclideanSpace real (Fin d) | source | Evaluation point. |
| i : Fin d in the component lambda | source | Coordinate of the spatial gradient. |
| d in partialDeriv | typing | Same ambient dimension, not a second independent parameter. |
| i in partialDeriv | source | The selected standard coordinate direction. |
| f in partialDeriv | typing | Instantiated by u. |
| x in partialDeriv | typing | Instantiated by the same evaluation point. |

No project-defined bundle carries a regularity hypothesis. `EuclideanSpace`, its inner product, the basis and `WithLp` are upstream types and constructions, not project assumptions.

## Comparisons and definition verdicts

The definition in `lean/MFG/Spec/Uniqueness/Basic.lean` is `WithLp.toLp 2 (fun i => partialDeriv i u x)`. In `AnalysisBase.Spec.Domains.Torus`, `partialDeriv i u x` means `fderiv real u x (EuclideanSpace.single i 1)`. Thus on the source's differentiability domain, these are exactly the components of the Riesz vector for the differential in the orthonormal standard basis. The type is EuclideanSpace with the 2-norm, not the raw function space with its supremum norm. Nothing differentiates in time.

The note acknowledges totalization and limits the classical interpretation to differentiable u. The Statement should be read with that explicit Fidelity convention; it is not a claim that all arbitrary u have a classical gradient. The GPV definition used in smooth/classical PDEs is recovered on its entire intended domain. No periodicity restriction is added: a time slice or a periodic lift can be supplied as an ordinary Euclidean function.

- Body: PASS on the stated totalized convention and the classical differentiability domain.
- Carrier/type: PASS. Correct dimension, real scalars and Euclidean vector target.
- Representative independence: PASS for actual functions. This is not an operator on Lp classes, and arbitrary a.e. modification is not asserted to preserve a pointwise derivative.
- Characterization: PASS. When u is differentiable, the vector has exactly the differential's values on the orthonormal basis, determining it uniquely.
- Arbitrary choice: PASS as a specified totalization. Outside differentiability, `fderiv` selects the zero continuous linear map; no hidden choice of a subgradient is claimed.

The affine function u(x)=sum_i a_i x_i has gradient a; constants have zero gradient. For u(x)=|x_0| at the origin in positive dimension, the totalized gradient is zero although no classical gradient exists; the note's caveat excludes interpreting that value as one. The d=0 target is the unique empty vector, consistent with zero-dimensional differentiation. There are no integrals or divisions. This is an actual differential operator definition rather than a weak uniqueness theorem; no support, duality, reflexivity or weak-L1 conclusion is involved.

The note's prose location is stale: the declaration has moved to Spec. The current definition is not blocked from challenges for that reason. The source pinpoint §1.1.1 starts on printed p. 10, whereas p. 9 already displays the MFG gradient; Chapter 3 p. 19 is relevant. These citation/location corrections do not alter the operator.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
