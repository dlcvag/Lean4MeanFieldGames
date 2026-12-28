# Fidelity comparison: Smooth-Torus-Test-Gradient-And-Laplacian

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

GPV Chapter 1 (1.1), on Tᵈ=Rᵈ/Zᵈ, and its smooth periodic test functions: every smooth periodic scalar φ, every torus x, gradient is (∂ᵢφ)ᵢ and Laplacian is Σᵢ∂ᵢ²φ. These are computed on a smooth periodic lift. Integer translations preserve all derivatives, so descent is independent of representatives. No arbitrary chosen lift may change the answer. Smoothness prevents totalized derivatives from becoming junk.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| d : ℕ in both definitions | standing | Finite spatial dimension. |
| φ : SmoothPeriodic d in both definitions | source | Smooth periodic scalar test. |
| φ.toFun | source | Scalar Euclidean lift. |
| φ.smooth : ContDiff ℝ ∞ φ.toFun | source | All derivatives exist; the ContDiff-scoped infinity means smoothness. |
| φ.periodic | source | Integer periodicity of the lift. |
| k : Fin d → ℤ in IsPeriodic | standing | Every integer translation. |
| y in IsPeriodic | source | Every lift point. |
| x : UnitAddTorus (Fin d) | source | Torus evaluation point. |
| i : Fin d in gradient and sum | source | All spatial coordinate directions, each once. |
| Cell.val | typing | Coordinates of the selected representative. |
| Cell.property : ∀ i, 0 < val i ∧ val i ≤ 1 | ruled | plan.md section 14 torus model fixes a representative in (0,1]ᵈ. |

## Comparison and checks

Read `MFG/Spec/Potential/Basic.lean` with `AnalysisBase/Spec/Domains/Torus.lean`: `partialDeriv i f y = fderiv ℝ f y (EuclideanSpace.single i 1)`; `derivToTorus` evaluates it at torusSection. The Laplacian sums `partialDeriv i (partialDeriv i φ)` at that section. There is no missing second derivative, mixed derivative, sign reversal, or dimension multiplier.

Source → note: GPV's local PDF uses D and Δ on Rᵈ/Zᵈ in Chapter 1, equation (1.1). The subsection locators §1.2.4/§4.3.2 in the note do not match headings found in this local copy; the derivative convention itself does. Note → Lean: both formulas and their representative agree, including d=0.

- Body: PASS for both gradient and Laplacian.
- Carrier/type: PASS, Euclidean vector gradient and real Laplacian of a smooth real test.
- Representatives: PASS. Differentiate φ(y+k)=φ(y) once and twice. Translation has identity derivative and zero second derivative, so each first and second partial is periodic. The section can be replaced by any representative without changing either output; this is the proof for the representation ruling.
- Characterization: PASS, the Euclidean gradient consists of basis derivatives, and the Laplacian is the trace of the Hessian. No normalization by d is present.
- Arbitrary choice/junk: PASS, smoothness implies differentiability of φ and of each first partial. There is no fallback derivative in either expression and no dependence on an arbitrary representative.

The test sin(2πy₁) has gradient 2πcos(2πy₁)e₁ and Laplacian −4π²sin(2πy₁). Constants give both zero; d=0 gives the empty gradient and empty sum 0. No measure, Bochner integral or support condition is used. The declarations are explicit calculus operations, not weak substitutes for an MFG theorem.

Verdict: PASS

## Mechanical checks

`mfg.py coherence` printed no warning for this statement or its definition closure. The command reported stale generated book editions and unrelated open tasks; neither was changed. No build, audit recording, or new kernel verification was performed.
