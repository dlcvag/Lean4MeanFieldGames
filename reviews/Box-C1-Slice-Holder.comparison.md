# Fidelity comparison: Box-C1-Slice-Holder

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Lean

Sources read. (1) Brezis, *Functional Analysis, Sobolev Spaces and PDE*, Theorem 8.2 and Remark 5, printed p. 204 (`Brezis2011.pdf`, PDF p. 219, clean text layer; printed = PDF - 15, confirmed at pp. 69, 204, 213, 263, 285, 312, 313, 315). A function u in W^{1,p}(I), 1 <= p <= infinity, has a continuous representative with u(x) - u(y) equal to the integral of u' from y to x. (2) Brezis, Theorem 8.8 on printed p. 213 (PDF 228), proof of (6): for 1 < p <= infinity, a function in the unit ball of W^{1,p}(I) satisfies abs(u(x) - u(y)) <= ‖u'‖_p abs(x-y)^(1/p') (the printed exponent is garbled in the text layer but it is the conjugate exponent, i.e. 1 - 1/p). (3) Evans, *Partial Differential Equations*, 2nd ed., §5.5 (printed pp. 271-274; PDF 286-289, page images): Theorem 1 Step 1 (p. 272) and Theorem 2 Step 2 (p. 274), eq. (9), a bound of the form: the integral over R^(n-1) of abs(u(x',x_n))^p dx' is at most C x_n^(p-1) times the integral from 0 to x_n of the integral over R^(n-1) of abs(Du)^p, valid for almost every x_n for a zero-trace W^{1,p} function in the half-space. §5.5 fixes 1 <= p < infinity (p. 271). None of these prints the inequality in the note: a slice-increment bound between two arbitrary heights, with constant exactly 1, on a coordinate box, in terms of only the i-th partial derivative.

## Status of the statement: a project lemma without a printed source

The note says so in plain words in its Fidelity section: "The displayed box estimate with constant one is proved locally; it is not a verbatim theorem from either source." I accept that as the required disclosure and classify the statement by its mathematics.

## Mathematics (my own proof sketch)

Let u be C^1 near each point of the box Q, s, t in [a_i,b_i], 1 <= p < infinity. For y in Q_i, u(s,y) - u(t,y) equals the integral from t to s of d_i u(r,y) dr. Hölder on the interval between s and t gives abs(u(s,y) - u(t,y)) <= abs(s-t)^(1-1/p) (the integral over that interval of abs(d_i u(r,y))^p dr)^(1/p). Raising to the p-th power and integrating over Q_i, Tonelli gives at most abs(s-t)^(p-1) times the integral over the box Q of abs(d_i u)^p, since the interval between s and t lies in [a_i,b_i]. Taking p-th roots, the L^p(Q_i) norm of the increment is at most abs(s-t)^(1-1/p) times the L^p(Q) norm of d_i u. True as stated. For p = 1 the factor is abs(s-t)^0 = 1, also when s = t, with 0^0 = 1, which the note states. For a zero-width transverse side Q_i is null and the left side is 0; for n = 0, Q_i is the one-point space of measure 1. No side needs positive length: if a_i = b_i then s = t and the left side is 0. The printed Statement is readable alone and true.

## Lean (Challenges.AnalysisBase.Sobolev.BoxTrace, `box_c1_slice_holder`)

`{n} {a b : Fin (n+1) → ℝ} (hab : a ≤ b) (i : Fin (n+1)) {p : ENNReal} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {u} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) {s t : ℝ} (hs : s ∈ Icc (a i) (b i)) (ht : t ∈ Icc (a i) (b i)) : eLpNorm (fun y => u (i.insertNth s y) - u (i.insertNth t y)) p (volume.restrict (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤ ENNReal.ofReal abs (s - t) ^ (1 - p.toReal⁻¹) * eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p (volume.restrict (Icc a b))`. The note's Lean block matches the challenge. The exponent `1 - p.toReal⁻¹` is a real subtraction (no truncation); for p = 1 it is 0 and `x ^ 0 = 1` in `ℝ≥0∞`, even for x = 0, as the note states.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ, a b : Fin (n+1) → ℝ | typing | Coordinates of the box. |
| hab : a ≤ b | standing | Convention that Q is a box, explicit in the note's Statement. The inequality is also true without it (an empty box gives a null measure), so this is a definitional convention, not a restriction. |
| i : Fin (n+1) | typing | The selected coordinate; no positive width is needed. |
| p : ENNReal, hp : 1 ≤ p | source | Brezis and Evans both take p >= 1 in the cited statements. |
| hp_top : p ≠ ⊤ | standing | Evans §5.5 fixes p < infinity (p. 271), and the neighbouring Evans trace statements and Brezis Lemma 9.9 are for p < infinity. The estimate is also true at p = infinity (abs of the increment <= abs(s-t) times the sup of d_i u), which plan.md section 14 ("Endpoints") would prefer to see covered; see findings. |
| u : (Fin (n+1) → ℝ) → ℝ | typing | Total real-valued function carrier. |
| hu : ContDiffAt ℝ 1 u x for every x in Icc a b | source | The classical C^1-up-to-the-boundary hypothesis of Evans Step 1 (u in C^1 of the closure); the ambient neighbourhood version makes the partial derivative genuine on Q. |
| s t : ℝ with hs, ht : each in Icc (a i) (b i) | source | Two heights inside the box, unordered, including the faces. |

## Constants and witnesses

None existential. The constant is exactly 1 times abs(s-t)^(1-1/p), explicit, as the note says. No dependence on the box or on u beyond the stated norm.

## Traps of step 4

- Junk values: the partial derivative is genuine on Q; both sides are `eLpNorm` of continuous functions on compact sets, hence finite; no integral, `sSup` or division. The convention 0^0 = 1 at p = 1 is stated in the note and is the usual reading of "abs(s-t) to the power 0".
- Vacuity: no.
- Restriction of class: no printed statement exists; the finite-exponent hypothesis follows Evans §5.5.
- Statement stands alone: yes; the insertion map, Q_i and the measures are defined in it.
- Mathlib restatement: no.
- Fidelity section: accurate and candid. I confirm Brezis Theorem 8.2 and Remark 5 on printed p. 204 and Theorem 8.8 (6) on p. 213; Evans's Theorem 2, Step 2 (9) is on printed p. 274. One imprecision: it says Brezis's Theorem 8.8 proof of (6) gives the Hölder bound "for 1 < p <= infinity", which is what the page shows, and then restricts Lean to finite p without saying why.

## Findings, not failures

The note covers p = 1 but not p = infinity, where the statement is true and is exactly Brezis's Theorem 8.8 (6) form. Plan.md section 14 ("Endpoints") asks for p = infinity unless the result fails there; the note does not say why it is omitted. Because the result is a project lemma and not a printed result, I do not treat this as a restriction of a printed class, but I recommend adding the endpoint or recording the reason.

Verdict: PASS

A true, explicit, junk-free project lemma, honestly described as not printed in either source, whose hypotheses are the box convention and the source's finite-exponent convention (no side needs positive length).
