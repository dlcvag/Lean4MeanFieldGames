# Fidelity comparison: Box-C1-Poincare-Face

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Lean

Source read: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Chapter 8, Proposition 8.13 (Poincaré's inequality) and its proof, printed p. 218 (PDF p. 233, opened with `pdftotext`). Chapter 8 standing assumptions: I is an interval, exponent 1 ≤ p ≤ ∞, W^{1,p}(I) is defined by weak derivatives. Proposition 8.13: for a bounded interval I there is a constant C = C(|I|) with ‖u‖_{W^{1,p}(I)} ≤ C‖u'‖_{L^p(I)} for every u ∈ W_0^{1,p}(I). The proof uses only u(a) = 0 at one endpoint, gets |u(x)| ≤ ‖u'‖_{L^1}, hence ‖u‖_{L^∞} ≤ ‖u'‖_{L^1}, and concludes with Hölder. No box, no C^1 class and no explicit constant appears; the statement is about W_0^{1,p}, not about C^1 functions vanishing on one face.

So the note's statement (an L^p estimate over a closed box with explicit constant b_i − a_i, for C^1 functions vanishing on one lower face) is NOT printed in Brezis. The note's Fidelity section says so plainly ("it is not itself a theorem stated there"). I therefore classify by the mathematics: this is a project lemma with no printed source, derived from the one-endpoint argument of the proof of Proposition 8.13.

## Statement against Lean

Note Statement: Q = ∏[a_j, b_j] ⊂ ℝ^{n+1}, a ≤ b, 1 ≤ p < ∞, u of class C^1 on an open neighbourhood of Q, u = 0 on {x ∈ Q : x_i = a_i}; then ‖u‖_{L^p(Q)} ≤ (b_i − a_i)‖∂_i u‖_{L^p(Q)}, with ∂_i u = Du e_i and Lebesgue measure restricted to Q.

Lean (`Challenges.AnalysisBase.Sobolev.BoxPoincare`, `box_c1_poincare_face`): `hle : a ≤ b`, `hp : 1 ≤ p`, `hp_top : p ≠ ⊤`, `hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x`, `hu_face : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) = 0`, conclusion `eLpNorm u p (volume.restrict (Icc a b)) ≤ ENNReal.ofReal (b i - a i) * eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p (volume.restrict (Icc a b))`.

- "C^1 on an open neighbourhood of Q" is equivalent to "ContDiffAt ℝ 1 u x at every x ∈ Q": C^1 at a point means C^1 on a neighbourhood of it, and a union of neighbourhoods of the points of Q is an open neighbourhood of Q. Conversely C^1 on an open neighbourhood gives ContDiffAt at each point.
- The face {x ∈ Q : x_i = a_i} is exactly the image of the closed face box ∏_{k≠i}[a_k, b_k] under `i.insertNth (a i)`; `a ∘ i.succAbove` and `b ∘ i.succAbove` are the other coordinates. This matches.
- Because ContDiffAt holds at every point of Q (faces included), `fderiv ℝ u x (Pi.single i 1)` is the genuine coordinate derivative there, so the `fderiv` junk value 0 never occurs on Q (the only set where it is evaluated, as the measure is restricted to Q).

## Definition used

No project definition occurs: only Mathlib's `ContDiffAt`, `fderiv`, `eLpNorm`, `volume.restrict`, `Fin.insertNth`, `Fin.succAbove`. The space in play is not a Sobolev space at all: it is classical C^1 functions on a closed box of ℝ^{n+1} with ambient Lebesgue measure, i.e. the Euclidean setting, which is the setting of Brezis. No change of setting (no torus, no cylinder) is involved.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ (dimension is n + 1) | typing | Index of the Euclidean dimension; `Fin (n+1)` guarantees at least one coordinate, so that `i` exists. |
| a b : Fin (n+1) → ℝ | source | The box Q = ∏[a_j, b_j] of the note's Statement (a project lemma; the printed 1D statement is on a bounded interval). |
| hle : a ≤ b | source | Box nonempty in each coordinate; degenerate sides allowed, then both norms are 0 because Q is Lebesgue-null. Matches the note. |
| p : ℝ≥0∞ | typing | Exponent variable. |
| hp : 1 ≤ p | standing | Chapter 8 and 9 standing range 1 ≤ p ≤ ∞ (Brezis p. 218 and p. 263). |
| hp_top : p ≠ ⊤ | source | The note's own range is 1 ≤ p < ∞; this is its stated scope. The printed Proposition 8.13 allows p = ∞, and the estimate is also true for p = ∞, but the lemma is not Proposition 8.13 (see traps). |
| u : (Fin (n+1) → ℝ) → ℝ | typing | Total function; only values on Q matter. |
| hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x | source | "u is C^1 on an open neighbourhood of Q", equivalent as argued above. |
| i : Fin (n+1) | source | The fixed coordinate i of the Statement. |
| hu_face : ∀ x in the closed face box, u (i.insertNth (a i) x) = 0 | source | u = 0 on {x ∈ Q : x_i = a_i}, the one-endpoint hypothesis of the proof of Prop. 8.13 (u(a) = 0). |
| conclusion: eLpNorm u p ≤ ofReal (b i − a i) * eLpNorm (∂_i u) p | source | The Statement's inequality; the constant b_i − a_i is the length of the i-th side. |

## Constants and witnesses

No constant is existentially quantified: the constant is the explicit b_i − a_i. This differs from Proposition 8.13 (existence of C = C(|I|)), but the lemma is not Proposition 8.13.

## Truth of the printed Statement (own proof sketch)

For x ∈ Q the line s ↦ u(x with i-th coordinate s) is C^1 on [a_i, b_i] and vanishes at s = a_i (hypothesis on the face), so u(x) = ∫_{a_i}^{x_i} ∂_i u(x', s) ds. By Hölder, |u(x)|^p ≤ (x_i − a_i)^{p−1} ∫_{a_i}^{b_i} |∂_i u(x', s)|^p ds ≤ L^{p−1} ∫ |∂_i u|^p ds, with L = b_i − a_i. Integrating over x_i ∈ [a_i, b_i] contributes a factor L and then over x' by Tonelli: ∫_Q |u|^p ≤ L^p ∫_Q |∂_i u|^p. Taking p-th roots gives the claim. For p = 1 it is Fubini directly. If any side has length 0, Q is Lebesgue-null and both sides are 0. The Statement is true as written, in the ordinary meaning, with no Lean convention needed.

## Traps of step 4

- Junk values: `fderiv` is only evaluated on Q where u is C^1 (no junk). `eLpNorm` is finite on both sides: u and ∂_i u are continuous on the compact Q, so there is no hidden ∞ and the inequality is not vacuously true. No integral, no division, no `sSup`, no `finrank`, no subtraction in ℕ or ℝ≥0∞ (b i − a i is real subtraction, with `ENNReal.ofReal` and b i ≥ a i from `hle`).
- Vacuity: hypotheses are satisfiable (u = x_i − a_i, any p) and the conclusion is not trivial.
- Restriction of the source's class: the lemma has no printed counterpart, so there is no source class to restrict. The one point I weighed: Brezis' chapter range includes p = ∞ and the lemma omits it. I do not count this as `excess`, because the statement being audited is a different (derived) statement with its own scope, which the note states openly, and nothing printed in Brezis is weakened. It is a missed endpoint (the p = ∞ inequality ‖u‖_∞ ≤ L‖∂_i u‖_∞ is true by the same line argument).
- Extra hypotheses: none beyond the Statement.
- Statement stands alone: yes. All symbols (Q, ∂_i u = Du e_i, norms with restricted Lebesgue measure) are defined in the Statement, and all mathematics is in LaTeX.
- Mathlib restatement: no. The proof in `lean/AnalysisBase/Sobolev/BoxPoincare.lean` is about 500 lines (line-wise Hölder, `Fin.insertNth` Fubini); it is not one or two Mathlib lemmas, so no `restates_mathlib`.
- Fidelity-section accuracy: Brezis Proposition 8.13 is on printed p. 218 (PDF p. 233): confirmed. It is described correctly (W_0^{1,p}(I), bounded interval, controls the full norm).

Verdict: PASS

Reasons: the printed Statement is true as mathematics (own sketch above), the Lean matches it binder by binder, no junk value is used, no hypothesis is excess, and the note plainly says that the result is not printed in Brezis (it is a project lemma built on the one-endpoint argument of Proposition 8.13). Finding, not a failure: the endpoint p = ∞ is omitted although true.
