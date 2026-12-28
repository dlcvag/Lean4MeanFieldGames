# Fidelity comparison: Cylinder-Test-Spatial-Gradient

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

Gomes–Pimentel–Voskanyan, Regularity Theory for Mean-Field Game Systems (local PDF), Chapter 1, specifies the standard torus R^d/Z^d and the time-space cylinder, with spatial gradient Du and Laplacian Δu in (1.1). For every C¹ periodic scalar test φ, every time t and torus point x, D_xφ is the vector of spatial partials of its periodic lift; time is held fixed. Translating the lift by an integer leaves those partials unchanged. No PDE, positivity or compact support is needed to define this operation.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| d : ℕ | standing | Finite spatial dimension; zero-dimensional coordinates give the empty gradient. |
| φ : C1PeriodicTest d | source | Periodic C¹ scalar test. |
| φ.toFun | source | Lift ℝ×ℝᵈ→ℝ. |
| φ.contDiff : ContDiff ℝ 1 φ.toFun | source | Genuine global C¹ regularity of the supplied lift. |
| φ.periodic | source | Spatial integer-translation invariance at every time. |
| t in φ.periodic | source | Every real time. |
| k : Fin d → ℤ in IsPeriodic | standing | Every integer spatial translation. |
| x in IsPeriodic | source | Every Euclidean spatial point. |
| z : ℝ × UnitAddTorus (Fin d) | source | Time and quotient spatial point of evaluation. |
| i : Fin d in output coordinates | typing | Index enumerating the spatial partial derivatives. |
| Cell.val : Fin d → ℝ | typing | Coordinate representative used by torusSection. |
| Cell.property : ∀ i, 0 < val i ∧ val i ≤ 1 | ruled | plan.md section 14 adopted torus model; fixes the half-open coordinate section, not an extra test assumption. |

## Comparison and checks

The operation in `MFG/Spec/Potential/Basic.lean` unfolds through `C1PeriodicTest.spaceDeriv` in `AnalysisBase/Spec/Sobolev/Cylinder.lean` to `Dφ(t,torusSection x)(0,eᵢ)`, with `WithLp.toLp 2` assembling the Euclidean vector. It does not include the time derivative as a spatial coordinate. All three fields of the test bundle have been inspected; no compact support, PDE or unexplained identity is hidden there.

Source → note: this is the ordinary spatial gradient in GPV's periodic setting. The local GPV PDF has Chapter 1 equations (1.1) and the torus Rᵈ/Zᵈ; the precise §1.2.4 locator in the note could not be matched to this local version. The mathematical convention is directly supported by that introduction. Note → Lean: the displayed representative and derivatives are exactly the body.

- Body: PASS, spatial coordinate derivatives with time held fixed.
- Carrier/type: PASS, Euclidean vector output; C¹ is sufficient and no unnecessary completeness/finite-dimensional target assumption is hidden beyond the stated ℝᵈ.
- Representatives: PASS. Differentiate φ(t,x+k)=φ(t,x) with respect to (t,x); translation has identity derivative, giving equal derivative maps at the two points. Therefore the gradient is independent of the cell section. This also justifies the adopted representation ruling.
- Characterization: PASS, evaluating a linear derivative on every spatial basis vector gives exactly the spatial differential's gradient in the standard Euclidean metric.
- Arbitrary choice/junk: PASS, φ.contDiff guarantees differentiability at every representative, and periodicity removes section dependence. Neither a derivative-zero fallback nor a discontinuous section's derivative is taken.

A constant test gives zero gradient; φ(t,x)=t+sin(2πx₁) in positive dimension gives the expected nonzero first spatial component. The zero-dimensional output is the unique empty vector. The section is used for evaluation, never differentiated. No density, duality or weak-compactness claim is involved.

Verdict: PASS

## Mechanical checks

`mfg.py coherence` printed no warning for this statement or its definition closure. The command reported stale generated book editions and unrelated open tasks; neither was changed. No build, audit recording, or new kernel verification was performed.
