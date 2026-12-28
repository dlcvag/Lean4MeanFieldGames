# Classical-Solution-Is-Viscosity-Solution: Claude fidelity audit

Verdict: PASS. The Lean proves Evans's consistency remark in §10.1.2 ("any classical solution is also a viscosity solution") for the project's interior viscosity predicates, which take globally C¹ test functions. It needs only pointwise differentiability of u on I × ℝᵈ, and it allows a time-dependent H and a general time set I. Both generalizations are true by Evans's own one-line argument, which is Fermat's rule. Nothing is excess and no derivative is junk.

Auditor: Claude (Anthropic seat). Declarations: `PDEBase.HamiltonJacobi.isViscositySubsolution_of_classical` (assigned, `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean:141`). I also checked `isViscositySupersolution_of_classical` (line 167) and `isViscositySolution_of_classical` (line 195), which are in the note's `lean:` list. No challenge.

## Premises from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §10.1.1–10.1.2, printed pp. 582–584 (text extraction).

- Equation (1): u_t + H(Du, x) = 0 in ℝⁿ × (0, ∞), with u = g at t = 0. H is autonomous in t.
- Definition (pp. 582–583): u is bounded and uniformly continuous, (i) u = g at t = 0, and (ii) for each v ∈ C^∞(ℝⁿ × (0, ∞)), (16) if u − v has a local maximum at (x₀, t₀) ∈ ℝⁿ × (0, ∞), then v_t + H(Dv, x₀) ≤ 0, and (17) at a local minimum the inequality is ≥ 0.
- §10.1.2 (p. 583): "if u ∈ C¹(ℝⁿ × [0, ∞)) solves (1) and if Du is bounded and uniformly continuous, then u is a viscosity solution." Proof: at a local extremum of u − v, Du = Dv and u_t = v_t, so substituting into the equation gives the inequality. The hypotheses that u is C¹ and that Du is BUC serve Evans's whole definition (u BUC, the initial condition). The interior inequalities need only the first-order equality of derivatives.

## Source against note

The project's `IsViscositySubsolution I H u` (Spec, `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`) is the interior condition (16) only, with C¹ test functions on all of ℝ × ℝᵈ. Its note is audited separately, and BUC and initial conditions are kept outside the predicate on purpose. Relative to that predicate, the note's three items are Evans's remark split into its sub and super halves, with fewer hypotheses: pointwise differentiability instead of C¹ with BUC gradient. My proof sketch for the generalization: if u − φ has a local maximum at (t₀, x₀) with t₀ ∈ I, both u and φ are differentiable there (u by hypothesis, φ because it is C¹), so D(u − φ)(t₀, x₀) = 0. Then φ_t = u_t and D_xφ = D_xu there, and hpde at (t₀, x₀) gives the inequality. Nothing about H (continuity, autonomy) or I (openness) is used, so the generalization is true. The local extremum is taken in the full space ℝ × ℝᵈ and u is differentiable on the whole space at points of I, so Fermat's rule applies even at boundary points of a non-open I.

## Note against Lean

```lean
theorem isViscositySubsolution_of_classical {d : ℕ} {I : Set ℝ} {H} {u}
    (hdu : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ u (t, x))
    (hpde : ∀ t ∈ I, ∀ x, deriv (fun s => u (s, x)) t + H t x (fderiv ℝ (fun y => u (t, y)) x) ≤ 0) :
    IsViscositySubsolution I H u
```

The supersolution version has `0 ≤ …` and the solution version has `= 0` with conclusion `IsViscositySolution`. These match items 1–3 of the note.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | source | the space dimension n |
| `I : Set ℝ` | ruled | Evans has I = (0, ∞). Generalizing to any time set is allowed by section 14 of `plan.md` and covers the (0, T) of §10.2. It is true by the sketch above |
| `H : ℝ → ℝᵈ → (ℝᵈ →L[ℝ] ℝ) → ℝ` | ruled | Evans's H(p, x). The time dependence and the use of a dual vector for p are generalizations fixed by the Spec predicate's type (section 14 of `plan.md`), and are true by the sketch above. The autonomous case is `fun _ x p => H₀ p x` |
| `u : ℝ × ℝᵈ → ℝ` | source | the function, with coordinates ordered (t, x) |
| `hdu` (differentiable at every point of I × ℝᵈ) | source | weaker than Evans's "u ∈ C¹", and it is all the proof uses |
| `hpde` (≤ 0, ≥ 0, = 0 on I × ℝᵈ) | source | "u solves (1)", split into its two inequalities |

## Junk values

`deriv (fun s => u (s, x)) t` and `fderiv ℝ (fun y => u (t, y)) x` are taken only at points where u is jointly differentiable, so they are the genuine partial derivatives, never the default 0. In the predicate, φ is C¹, so `fderiv ℝ φ` is genuine.

## Constants and witnesses

None.

## Vacuity

The hypotheses are satisfiable (u = 0, H = 0, any I). The conclusion is non-trivial because it quantifies over all C¹ test functions.
