# Fidelity comparison: Torus-First-Order-Quadratic-Gibbs-Exists

Auditor: codex (OpenAI). Independent statement audit, 2026-11-29.

## Source premises recorded before reading the note and Lean

Source inspected first: `literature/books/GomesPimentelVoskanyan2016.pdf`, §2.1, printed/PDF p. 15, (2.1)–(2.3), with Chapter 1 standing smooth periodic setting. The printed first-order example has H(x,p)=|p|²/2+V(x)+b(x)p on the circle, logarithmic coupling, ∫m=1 and ∫u=0. With zero-mean b=ψ_x, u=-ψ, m=e^(V-|ψ_x|²/2)/∫e^(V-|ψ_x|²/2), H̄=log∫e^(V-|ψ_x|²/2). Taking b=0 yields u=0, m=e^V/∫e^V, H̄=log∫e^V. For arbitrary smooth V on a compact unit torus the denominator is finite and strictly positive. The no-drift case in any dimension follows by substitution; arbitrary measurable V would need explicit exponential integrability. Existential witnesses depend only on V and the fixed torus.

## Binder audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | ruled | plan.md section 14, concrete periodic setting; dimensional formula checked below, including d=0. |
| V | source | Smooth periodic spatial potential in GPV §2.1. |
| ψ | source | Conservative drift potential introduced on p. 15. |
| hV_smooth | standing | Smooth data convention. |
| hV_per | standing | Torus data lifted to Rᵈ. |
| hψ_smooth | source | Smooth ψ on p. 15. |
| hψ_per | standing | Torus data. |
| u (let) | source | Negative drift potential, shifted to mean zero. |
| Z (let) | source | Gibbs normalizing integral. |
| m (let) | source | Normalized Gibbs density. |
| Hbar (let) | source | Logarithm of Z. |
| k in each IsPeriodic | standing | Every integer lattice translation. |
| x in each IsPeriodic | standing | Every point in Rᵈ. |
| x in positivity | source | Pointwise positivity. |
| x in HJ conclusion | source | Pointwise first equation. |
| x in FP conclusion | source | Pointwise second equation. |
| y in normalizing integrals | typing | Dummy cell integration variable. |
| y in differentiated flux | typing | Argument of the flux before differentiation. |

## Comparison and checks

Verdict: PASS

The source gives exactly this conservative-drift construction. Its first display is one-dimensional but its ensuing ψ formulation explicitly introduces Tᵈ. The note clearly specifies the d-dimensional gradient version; removing the mean-zero constraint on the input ψ only adds the displayed compensating constant to u and does not change the drift or m. Both normalizations and both pointwise PDEs are present in the Lean conclusion. The challenge signature matches the implementation exactly.

Independent dimensional check (plan.md section 14): write E=V-‖∇ψ‖²/2. Compactness of a closed unit cell and continuity imply 0<Z=∫exp(E)<∞. Set u=-ψ+∫ψ and m=exp(E)/Z. Then ∇u=-∇ψ, the FP flux vanishes identically, and the HJ left side is E=log m+log Z. Integrating gives the two stated normalizations. All witnesses are explicit functions of V,ψ and d; the scalar Z and Hbar are global, not point-dependent. For d=0, the cell is a point of mass one, u=0, m=1, Z=exp(V), Hbar=V, and both equations still hold.

`IsPeriodic f` unfolds to ∀k:Fin d→Z, ∀x, f(x+k)=f(x); `euclideanCell d` is exactly (0,1]^d. These are definitions, not bundles with hidden regularity. Their bodies, carriers and interpretation pass; the lattice k and evaluation point x are universally quantified. The Euclidean gradient is Mathlib's gradient; trace of its derivative is the classical Laplacian and trace of the vector-field derivative is divergence, under the displayed smoothness. No arbitrary quotient representative or `Classical.choose` affects these pointwise statements. Cell faces have measure zero and cell volume is one, including the zero-dimensional singleton.

Junk/vacuity: take V=ψ=0, giving Z=m=1 and u=Hbar=0 in every dimension. The conclusion proves Z>0 before any interpretation of its inverse or logarithm is used, and proves m>0. Smoothness guarantees genuine derivatives of all scalar and flux fields; continuity on the compact cell closure guarantees genuine integrals. This is an explicit existence family, not existence for arbitrary vector drifts. No weak-target loss or endpoint omission was found. None of the compact-support, scalar duality, vector-space or L¹ weak-compactness traps arises. The note's downstream claim about using the separate uniqueness theorem for variable conservative drift requires a change of potential/value function, but does not change this statement.

## Mechanical evidence and limits

`python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concern FGU/GPSM paper notes, not this statement. It reported no zero-argument Prop warning for this statement. The aggregate 388 undocumented upstream declarations is not a statement-specific warning. I inspected the local definitions used below; a clean coherence result is not a mathematical proof. No build, audit-recording command, approval, or writing git command was run. No other comparison was read.

Implementation: `lean/MFG/LinearQuadratic/TorusQuadratic.lean`. Challenge: `Challenges/MFG/LinearQuadratic/TorusQuadratic.lean`; the signatures were compared directly.

## Inspected Lean signature

```lean
theorem torus_first_order_quadratic_gibbs_exists {d : ℕ}
    {V ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_smooth : ContDiff ℝ ∞ V) (hV_per : AnalysisBase.Domains.IsPeriodic V)
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => -ψ x + ∫ y in AnalysisBase.Domains.euclideanCell d, ψ y
    let Z : ℝ :=
      ∫ y in AnalysisBase.Domains.euclideanCell d,
        Real.exp (V y - (1 / 2 : ℝ) * ‖gradient ψ y‖ ^ 2)
    let m : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => Z⁻¹ * Real.exp (V x - (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2)
    let Hbar : ℝ := Real.log Z
    0 < Z ∧
      ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      AnalysisBase.Domains.IsPeriodic u ∧
      AnalysisBase.Domains.IsPeriodic m ∧
      (∀ x, 0 < m x) ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, u x) = 0 ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, m x) = 1 ∧
      (∀ x,
        (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + ⟪gradient ψ x, gradient u x⟫ + V x =
          Real.log (m x) + Hbar) ∧
      (∀ x,
        -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y => m y • (gradient u y + gradient ψ y)) x).toLinearMap = 0)
```
