# Claude audit of Cube-Torus-Weak-Derivative-Equivalence

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Audited on `main` at 46e0035d.

## Premises (source first)

No printed source: the note is tagged `project-lemma` and its Fidelity section says plainly that no source prints it and that Brezis is background only. So the premises are the note's own, read as mathematics: d ∈ N, i a coordinate, f, g : R^d → R with f ∈ L^1 of the half-open unit cube; T^d = (R/Z)^d with normalized Haar measure; the transfer reads a function on R^d at the cell representative of each torus point; weak derivative on the torus is tested against smooth Z^d-periodic functions on R^d. Claim: the transfer of g is the i-th torus weak derivative of the transfer of f iff g ∈ L^1 of the cube and ∫_cube g φ = -∫_cube f ∂_i φ for every smooth periodic φ.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, `i : Fin d` | source (the note's Statement) |
| `f g : (Fin d → ℝ) → ℝ` | source |
| `hf`: f integrable on `[0, 1)^d` | source (needed: without it the right side could hold through Bochner's zero convention while the left side, which includes integrability of the transfer of f, fails) |
| left side: `HasWeakDeriv i (cubeToTorus f) (cubeToTorus g)` | source |
| right side: `MemLp g 1` on the cube, and the identity for every `ContDiff ℝ ⊤` φ with φ(x + k) = φ(x) for k ∈ Z^d | source |

## Proof sketch (project lemma)

`cubeToTorus h = h ∘ torusSection`, where the section picks the representative in (0, 1]^d; the measurable cell equivalence carries normalized Haar measure to Lebesgue measure on (0, 1]^d, which differs from [0, 1)^d by a null set. Hence the transfer of g is torus-integrable iff g ∈ L^1 of [0, 1)^d. In `HasWeakDeriv`, the integrand at x ∈ (0, 1]^d is `cubeToTorus g (torusQuotient x) = g x`, since the section inverts the quotient on the cell; so the defining integrals are ∫_{(0,1]^d} g φ and -∫_{(0,1]^d} f ∂_i φ, equal to the cube integrals. Smooth periodic tests on `Fin d → ℝ` and on `EuclideanSpace ℝ (Fin d)` are the same functions, and `fderiv ℝ φ x (e_i)` is the same partial derivative in both norms (equivalent norms, same derivative). Both sides are therefore the same condition. True.

## Definitions

`cubeToTorus` (`Spec/Domains/CubeTorus.lean`) and `HasWeakDeriv` (`Spec/Domains/Torus.lean`) read as their docstrings say; `HasWeakDeriv` requires both functions integrable, so its integrals are genuine. The (0, 1]^d choice of the section is an arbitrary representative but only matters on a null set, which no conclusion here sees.

## Vacuity, junk values, traps

Satisfiable: f = g = 0. Every integral is of an integrable function (bounded smooth φ times L^1 functions on a finite-measure cube); `fderiv` is of a C^∞ function. No zero-argument `Prop` in the closure.

Verdict: PASS
