# Report: TRAN-HBAR-LARGE-TIME

## Summary

Theorem 4.12 of Tran's book (`chapter-periodic.tex`, statement lines 804–819, first proof lines
821–845), by the book's first proof, in
`lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean`. Everything compiles with no
`sorry`; `#print axioms` of all four theorems gives `propext`, `Classical.choice`, `Quot.sound`.
Compiled with `lean` against the main checkout's build, as instructed; `lake build`,
`check_axioms` and `mfg.py check` were not run (the landing runs the gates).

## What is proved

1. `viscosity_comparison_of_static_lipschitz_supersolution`: for `G` uniformly continuous on
   `ℝⁿ × B(0, R)`, a bounded continuous subsolution `u` on `(0, T)`, and a bounded Lipschitz
   static supersolution `ψ` of `G(y, Dψ) = c`, with `u(0, ·) ≤ ψ + C`: `u ≤ ψ(y) - c t + C` on
   `[0, T)`.
2. `viscosity_comparison_of_static_lipschitz_subsolution`: the mirror image, by negation
   (`-u`, `-ψ`, `G̃(y, q) = -G(y, -q)`).
3. `IsPeriodicCoerciveHamiltonian.abs_add_effectiveHamiltonian_mul_le`: `|w + H̄(p) t| ≤ 2M`.
4. `IsPeriodicCoerciveHamiltonian.tendstoUniformly_effectiveHamiltonian`: `w(t, y)/t → -H̄(p)`
   uniformly.

Proposed notes and exact signatures: `docs/proposals/TRAN-HBAR-LARGE-TIME.md`.

## The comparison principle (the key question)

The library has no time-dependent comparison for a merely continuous `H`: `viscosity_comparison`
needs Lipschitz `H`. I proved the one the book's proof needs, but **not in the fully general form
asked** (any two functions, one Lipschitz in `x`, both bounded and uniformly continuous on
`[0, T] × ℝⁿ`). The comparison function is restricted to the separated form `ψ(y) - c t + C`.
Then only the space variable is doubled (as in `staticViscosity_comparison_of_lipschitz_right`),
since the time derivative of the comparison function is the constant `-c`; the boundary `t = T`
is handled by a penalization `κ e^{λ(t-T)} + η t` (the `η t` term gives the strict margin), and
`t = 0` by the initial condition. The general time-doubling version is a separate, longer
theorem and is not proved here; the statements 1 and 2 are the useful special case and are stated
for general `G`. The hypotheses are slightly weaker than the book's: only continuity and
boundedness of `w`, not uniform continuity.

## Deviations from the book / TASK.md

- Comparison restricted to separated comparison functions (above).
- `‖v‖∞` replaced by any bound `M` of `|v|`; `w` need not be uniformly continuous.
- Gradient: the library's functional form, converted to a vector by `InnerProductSpace.toDual`.
- Conclusion of the comparison on `[0, T)`; the theorem takes `T = t + 1`.
- Not done: `lake build`, `lake exe check_axioms`, `mfg.py check`, preflight (not run by instruction
  or not needed).

## Library reuse

Restated privately from `StaticComparisonLipschitz` / `StaticComparison`: the Fréchet-subdifferential
test lemma and the two doubling derivative lemmas (primed names). The shift uniform continuity
follows the proof of `IsPeriodicCoerciveHamiltonian.comparison`. No file other than the allowed
ones was changed.

## New definitions

None (a private abbreviation `Eu n` only).

## Misprints

None found in the part read (statement and first proof).

## Doubts

- The statement of Theorem 4.12 in the book includes uniform continuity of `w`; I dropped it as
  unneeded. The `hw_cont` hypothesis is continuity on `[0, T] × ℝⁿ` for every `T`.
- The files compile in about the time of `StaticComparisonLipschitz`; the main theorem is 330
  lines and might later be split.
