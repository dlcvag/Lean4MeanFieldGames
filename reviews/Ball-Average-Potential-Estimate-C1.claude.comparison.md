# Fidelity comparison: Ball-Average-Potential-Estimate-C1

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Lean

Source read: Evans, *Partial Differential Equations*, 2nd ed., §5.6.2, Theorem 4 (Morrey's inequality, printed p. 280) and Step 1 of its proof, inequality (21), printed p. 281 (local `Evans2010.pdf`, PDF pp. 295-297). The PDF has an OCR text layer, but it is garbled (fullwidth characters, lost fractions), so I read the page images. Printed page = PDF page - 15, confirmed at p. 281 = PDF 296, p. 282 = PDF 297, p. 290 = PDF 305, p. 291 = PDF 306, and p. 269 = PDF 284.

What the source says. Theorem 4 assumes n < p <= infinity and takes u in C^1(R^n). Its proof begins by claiming that there is a constant C depending only on n such that, for each ball B(x,r) in R^n, the average over B(x,r) of abs(u(y) - u(x)) is at most C times the integral over B(x,r) of abs(Du(y)) divided by abs(y-x)^(n-1) (the left side is the dashed, i.e. averaged, integral). The proof is the segment argument: u(x+sw) - u(x) is the integral of Du(x+tw).w over t in (0,s), polar coordinates, then integration in s from 0 to r. It produces the unnormalised bound with factor r^n/n, which is the averaged statement with C = 1/(n omega_n). The exponent p plays no role in (21). The dimension n is implicitly at least 1. The point x is arbitrary and the ball radius r is arbitrary and positive. The constant is quantified before x, r and u.

## Note statement against the source

The note states exactly (21): for every n there is C(n) > 0 such that for all x, r > 0 and all u that are C^1 near the closed ball, the average of abs(u(y) - u(x)) over B(x,r) is at most C times the integral of the operator norm of Du(y) times abs(y-x)^(1-n). Differences from the source: (i) u is only assumed C^1 near each point of the closed ball, not C^1 on all of R^n (a weaker hypothesis, so a stronger theorem); (ii) n = 0 is allowed; (iii) the kernel at y = x is stated to be 1 if n = 1 and 0 otherwise, a null set. The note's Statement is readable alone: every symbol (ball, volume, operator norm, kernel convention) is defined in it. It is true as mathematics, with no Lean convention hidden. In dimension 0 the ball is the single point, the left side is 0 and the right side is a nonnegative integral. For n >= 2 the kernel is infinite at y = x, which is a single null point, and the note states the value assigned there. In Lean, `0 ^ (1 - n)` with a real exponent that is nonzero is 0, and for n = 1 the exponent is 0 so the power is 1. Both are exactly what the note says.

## Lean (Challenges.AnalysisBase.Sobolev.MorreyC1, `ball_average_potential_estimate_c1`)

`(n : ℕ) : ∃ C, 0 < C ∧ ∀ x {r}, 0 < r → ∀ {u}, (∀ y ∈ closedBall x r, ContDiffAt ℝ 1 u y) → ⨍ y in ball x r, abs (u y - u x) ≤ C * ∫ y in ball x r, ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (n:ℝ))`. The space is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure and the Euclidean norm, so `‖fderiv ℝ u y‖` is the operator norm, which equals the Euclidean norm of the gradient. The note's Lean block matches the challenge text.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | typing | Dimension. The source has n >= 1; n = 0 is an extra trivial case that is true (both sides are well defined and the left side is 0). |
| existence of C before x, r, u | source | Evans: C depends only on n (p. 281, Step 1). |
| 0 < C | typing | A positive constant is harmless: any bound can be enlarged. |
| x : EuclideanSpace ℝ (Fin n) | source | Evans: each ball B(x,r). |
| r > 0 | source | Radius of a ball. |
| u : EuclideanSpace ℝ (Fin n) → ℝ | typing | Total real-valued function carrier. |
| hu : for every y in the closed ball, ContDiffAt ℝ 1 u y | ruled | Weaker than the source's u in C^1(R^n). Allowed by plan.md section 14, "Several sources" (the weakest hypotheses and strongest conclusion). Own sketch below. |
| y in the average, y in the integral | source | Integration variable over the open ball B(x,r). |

Own sketch for the weaker regularity. If u is C^1 in a neighbourhood of every point of the closed ball, then u is C^1 on an open set containing the closed ball. For each unit vector w and 0 < s < r, the segment from x to x + s w lies in the ball, so t -> u(x+tw) is C^1 on [0,s] and abs(u(x+sw) - u(x)) is at most the integral of ‖Du(x+tw)‖ over (0,s). Integrating over the sphere and then in s reproduces Evans's computation verbatim, because it only evaluates u and Du on B(x,r). Du is continuous on the compact closed ball, hence bounded, and the kernel abs(y-x)^(1-n) is locally integrable (its integral over B(x,r) is n omega_n r), so every integral in the statement is finite and no Bochner junk value is used. The constant 1/(n omega_n) depends on n only.

## Constants and witnesses

The conclusion is an existential over C, quantified after n and before x, r, u. This matches the source ("depending only on n"). Nothing else is existential.

## Traps of step 4

- Junk values: `fderiv` is genuine on the closed ball by the hypothesis. The integrals are finite as shown above, so the Bochner integral is not 0 for non-integrability. The average is over a ball of positive finite volume, so no zero-measure junk. The power at y = x is the stated null-set convention, which does not change the integral for n >= 1. For n = 0 the space has a single point and the statement is trivially true. No `sSup`, no truncated subtraction (the exponent is in ℝ).
- Vacuity: the hypothesis is satisfiable (any C^1 function, e.g. u = 0 or a linear map). The conclusion is not trivially true.
- Class restriction: none. Lean covers a larger class than the source.
- Extra hypotheses: none beyond the ruled regularity weakening.
- Statement stands alone: yes. All mathematics is in LaTeX.
- Mathlib restatement: no. The proof is Riesz-potential work in the project's `MorreyC1Riesz` and `MorreyC1Average` modules, not one or two Mathlib lemmas.
- Fidelity section: accurate. Its claim that Evans's (21) is on p. 281 and is stated for globally C^1 functions is right. I did not check the Evans-Gariepy page claim in detail (EG's printed page = PDF page - 16, and Lemma 4.1 is on p. 164 of the printed book as cited, which matches the text layer I looked at).

Verdict: PASS

The Lean statement is Evans's inequality (21), with a weaker local regularity hypothesis that I justified, an extra trivial dimension, and the constant correctly quantified. I found no mismatch.
