# Fidelity audit (claude, claude-audit-2): Measure-Theoretic-Exterior

## Premises (from the source, before the Lean)

Evans and Gariepy 2015, Section 5.8, Definition 5.13 (printed p. 250, text read): for E in R^n an L^n-measurable set, I := {x : lim as r to 0 of L^n(B(x,r) minus E) / r^n = 0} is the measure theoretic interior and O := {x : lim as r to 0 of L^n(B(x,r) cap E) / r^n = 0} the measure theoretic exterior; the Remark says the reduced boundary complement is R^n minus (I union O). In the book B(x,r) is the closed ball, and the ratio is normalized by r^n, not by the volume of the ball (they differ by the constant alpha(n), which does not affect a limit equal to 0). r tends to 0 through positive values. Lemma 5.9 asserts I, O are Borel.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| n natural number, space EuclideanSpace Real (Fin n) | source | R^n |
| s subset of R^n, no measurability assumed | ruled | Source assumes E is L^n-measurable; the definition is used with Lebesgue outer measure, so it makes sense for arbitrary sets. Section 14 (general setting where it costs nothing); sketch below |
| x point, radius r positive tending to 0 | source | Limit r to 0 of the density ratio |

## Definition verdicts

- Body: x belongs to the set iff volume(closedBall x r cap s) / volume(closedBall x r) tends to 0 along r to 0 from the right. This is the source's formula with the denominator alpha(n) r^n, the volume of the closed ball (the same set because the ratio differs by the fixed positive finite constant; the note proves this as mem_measureTheoreticExterior_iff_div_rpow).
- Carrier: Set of R^n, as in the source. Division in the extended nonnegative reals is never degenerate: for r positive the volume of a closed ball is positive and finite, including n = 0 where it is 1.
- Representatives: no a.e. issue; for measurable sets the definition coincides with the source's; for an arbitrary s it uses outer measure, and the set equals the exterior of a measurable hull H of s with volume(H cap T) = volume outer(s cap T) for all measurable T (balls are measurable), so it is Borel, consistent with the note's measurability claim.
- Characterizes: yes, exactly the density-zero set of Definition 5.13, extended conservatively to arbitrary sets.
- Arbitrary choices: none.

## Sketch for the ruled row

For an arbitrary set the formula uses the outer measure. Take a measurable hull H of s: H contains s and has volume(H cap T) = outer volume of (s cap T) for every measurable T (exists since Lebesgue measure is sigma-finite). Every closed ball is measurable, so the density ratios of s and H are equal for all x and r, hence the sets of density-zero points coincide; for measurable s this is the source's set.

## Vacuity, junk values

No hypotheses; no fderiv, integral or division by zero (denominators positive finite). No argument-free Prop.

Verdict: PASS
