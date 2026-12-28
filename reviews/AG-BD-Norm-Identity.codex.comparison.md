# AG-BD-Norm-Identity — fidelity audit

## Source premises and quantifiers

Equation (4.12), `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, lines 908–924, refers to §2 (362–375, 394–414) and the operator at 698–710. Work in a bounded simply connected Lipschitz domain in the plane by convention. For **every** ψ in W¹,¹ whose distribution Tψ = (2ψₓᵧ,ψₓₓ−ψᵧᵧ) is a finite vector Radon measure, the field w = (ψᵧ,−ψₓ) belongs to BD and
‖w‖BD = ‖Dψ‖₁ + |Tψ|(Ω)/√2.
Here Ew is the distributional half-sum of Dw and its transpose, its matrix norm is Frobenius, and BD uses the sum of the L¹ norm and the mass of Ew. Vector lengths are Euclidean. No trace, flux, lifting, absolute continuity or uniform bound is imposed on ψ. The compact embedding in the next sentence is a separate assertion.

I also checked the authors’ 21 December revision of `main_lipschitz_final.tex` (SHA-256 `70a5d998a3a075ee0555b01636b68217e134234b85bba8393d90619044926156`). It retains the Frobenius convention at 410–418 and the hypothesis, membership and equation at 921–929.

Verdict: PASS

Both the symmetric-gradient mass and the full BD norm have the right factor. For the paper’s inputs the two equalities imply BD membership. They continue to hold for infinite variation without subtracting infinities.

## Source against note

The TeX label `eq:dense_BD_norm` resolves to the display at 915–920 in the registered copy. The note’s range 919–928 starts at its last term. The assumptions and membership are just above, at 912–914. The source requires no boundary compatibility for this identity. The note drops the geometric conditions beyond openness and allows the variation to be infinite. It also isolates the variation equality, so that the claimed BD membership is justified before interpreting the finite norm.

This is a concrete extension useful for testing derivatives locally and then applying the finite case in compactness. No boundary extension, finite volume or compact embedding is needed for either identity. The note’s short summary should be read with the Statement’s extended-value convention.

## Binders and hypotheses

In the two suprema, each field and each constraint ranges independently. No project structure packages additional hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| Ω, arbitrary planar set subject only to openness | ruled (plan.md section 14, concrete Euclidean setting) |
| hΩ, Ω open | standing |
| ψ, scalar Sobolev function | source |
| g₁, representative of ψₓ | standing |
| g₂, representative of ψᵧ | standing |
| hψ, ψ integrable | source |
| hg₁, g₁ integrable | source |
| hg₂, g₂ integrable | source |
| hg, HasWeakGrad Ω ψ g₁ g₂ | source |
| HasWeakGrad, each scalar test φ | standing |
| φ satisfies IsTestFn | standing |
| x integration-by-parts identity | standing |
| Integration point for u ∂ₓφ | typing |
| Integration point for the first weak derivative times φ | typing |
| y integration-by-parts identity | standing |
| Integration point for u ∂ᵧφ | typing |
| Integration point for the second weak derivative times φ | typing |
| IsTestFn, smooth on the plane | standing |
| IsTestFn, compact support | standing |
| IsTestFn, topological support contained in Ω | standing |
| p in the variation argument −g₁ | typing |
| p in the BD norm argument −g₁ | typing |
| p in the gradient-length integral | typing |
| Point in the L¹ part of bdNorm | typing |
| σ₁₁, arbitrary first diagonal test entry | standing |
| σ₁₂, arbitrary common off-diagonal test entry | standing |
| σ₂₂, arbitrary second diagonal test entry | standing |
| IsTestFn for σ₁₁ | standing |
| IsTestFn for σ₁₂ | standing |
| IsTestFn for σ₂₂ | standing |
| Every point in the matrix norm constraint | standing |
| Squared Frobenius norm σ₁₁² + 2σ₁₂² + σ₂₂² at most one | source |
| Integration point of symGradPairing | typing |
| TD2Variation, first scalar test component | standing |
| TD2Variation, second scalar test component | standing |
| First component satisfies IsTestFn | standing |
| Second component satisfies IsTestFn | standing |
| Every point in the norm constraint | standing |
| Sum of the two squared components at most one | standing |
| Integration point in the distributional pairing | typing |

## Note against Lean

`CrowdCollision.bdNorm_perpGrad` quantifies over every admissible pair of weak derivatives. Its four hypotheses together unfold the W¹,¹ condition with explicit witnesses. The field in **both** conclusions is (g₂,−g₁), and the right-hand integral uses √(g₁²+g₂²). The first equality controls variation separately. The second adds the L¹ term once. Both live in ENNReal. Neither includes the collision-energy factor π⁻¹. There is no variable constant or existential output. The same positive coefficient 1/√2 works for all sets and gradients.

I compared `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:477–483` with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/BDNorm.lean:119`. The signatures match verbatim. The relevant definition bodies agree with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`. The current export records the requested target from `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.json` as passing. `mfg.py coherence` reported no warnings, including no argument-free proposition in the statement dependencies.

## Independent calculation

For a smooth symmetric test matrix with entries (a,b,b,d), integrate −w·div Σ by parts using the weak derivatives of ψ. Commutation of the mixed derivatives on the tests gives the pairing of Tψ with F = ((a−d)/2,−b). Indeed the expression multiplying ψ is ∂ₓᵧ(a−d) − (∂ₓₓ−∂ᵧᵧ)b. Then

2‖F‖² = (a−d)²/2 + 2b² ≤ a² + d² + 2b².

Consequently √2 F is an allowed vector test for every allowed matrix. Conversely, for a unit-bounded vector test (u,v), take (a,b,d) = (u,−v,−u)/√2. Its squared Frobenius norm is u²+v² and F = (u,v)/√2. Both operations preserve smoothness and compact support in Ω. This proves both inequalities for the suprema on **every** open set. The quarter-turn preserves pointwise length, giving the second equality. If Tψ is a measure, Ew is explicitly the symmetric matrix measure with entries (T₁/2,−T₂/2,−T₂/2,−T₁/2). This also verifies the source’s membership assertion directly.

## Definitions and stress tests

- **Body.** Lines 111–118, 161–162, 183–185 and 207–220 use the two negative signs for weak first derivatives, the positive second-order pairing and the negative row-divergence pairing. The off-diagonal entry occurs twice in the matrix length. These are precisely the two unit balls used above.
- **Carrier.** The field has two real coordinates and the symmetric test space has three. Euclidean and Frobenius lengths are explicit. Product sup norms never replace them. The real L¹ integral is finite by domination by |g₁|+|g₂|.
- **Representatives.** Equal a.e. inputs have identical actions. On an open set the two weak identities determine each gradient component a.e., so all permitted representatives give the same answer.
- **Characterization.** Smooth compactly supported tests are dense in the corresponding finite-dimensional C₀ spaces. Finite supremum gives an order-zero distribution and hence a finite Radon measure by Riesz, with that variation. Negation of tests removes any effect of the positive-part conversion `ENNReal.ofReal`. The zero test is always present.
- **Choice and junk values.** No gradient is chosen inside the theorem. `IsTestFn` includes `tsupport ⊆ Ω` as well as compact support. Only its smooth functions and their smooth derivatives are differentiated. The test factors are bounded, so the integrability hypotheses protect all pairings. √2 is nonzero and the converted multiplier is finite and strictly positive, even when it multiplies ⊤.

On the unit square ψ = xy, Dψ = (y,x), Tψ = (2,0) and Ew = diag(1,−1). The masses are 2 and √2. On (−1,1)² the function |x| gives a singular second derivative on x = 0, also covered. For an infinite example take ψ = √x on (0,1)². Its first derivative is integrable, while the pure x second derivative has infinite absolute integral at zero. Tests supported progressively nearer zero detect this, so neither supremum collapses to zero. The empty open set gives two zero identities. The result uses no L∞ dual assertion or L¹ subsequence principle. It is the full norm identity, expressed with standard weak derivatives.
