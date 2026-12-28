---
type: "definition"
title: "Gradient of a test function"
summary: "The classical gradient of a test function, and the type of gradient fields."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Periodic.SmoothPeriodic.gradient", "StationaryMFGChallenge.Gradient"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

A **gradient field** is a function $\mathbb{R}^d \to \mathbb{R}^d$ on the [[FGU-Unit-Cube|coordinate space]]. If $G$ is a gradient field, its $i$-th component is the function $x \mapsto G(x)_i$.

For a [[FGU-Smooth-Periodic-Test-Function|test function]] $\varphi$, the **gradient** $D\varphi$ is the gradient field whose $i$-th component at $x$ is $\partial_i \varphi(x)$, the Fréchet derivative of $\varphi$ at $x$ applied to the $i$-th standard basis vector.

## Why it matters

It gives $D\varphi$ in the transport equation and $\partial_i \varphi$ in the definition of a weak derivative. Gradient fields are also the type of the returned gradient $Du$ and of the test gradient $D\upsilon$.

## Fidelity

- **Form.** The previous version here was a function `partialDeriv i φ x` of any real function $\varphi$, and gradients such as $Du$ were families of $d$ scalar functions. Now the gradient is defined only for test functions and is vector-valued, and every gradient has type `Point d → Point d`, so `Du x` is the gradient vector at $x$ and `Du x i` its $i$-th component. The values agree: `Pi.basisFun ℝ (Fin d) i` is the vector `Pi.single i 1` that the previous version used. This is argued here, not proved in Lean.
- **Junk value.** Lean's `fderiv` is $0$ where a function isn't differentiable. A test function is smooth, so this never arises.
- **Not a test function.** $\partial_i \varphi$ is a plain function here. That it is again smooth and periodic isn't stated, and a proof of the theorems will need it as a lemma.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Periodic.SmoothPeriodic.gradient`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Periodic.SmoothPeriodic.gradient {d : ℕ}
  (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) : StationaryMFGChallenge.Gradient d
```

## Lean dependencies

- [[FGU-Smooth-Periodic-Test-Function]]
<!-- generated:end -->
