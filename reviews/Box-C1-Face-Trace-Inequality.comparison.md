# Fidelity comparison: Box-C1-Face-Trace-Inequality

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Lean

Sources read. (1) Evans, *Partial Differential Equations*, 2nd ed., §5.5 (Traces), opening paragraph on printed p. 271 and Theorem 1 with Step 1 of its proof, printed p. 272 (`Evans2010.pdf`, PDF pp. 286-287, read as page images; the text layer is garbled OCR; printed = PDF - 15, confirmed at pp. 267-274, 280-282, 286-291). (2) Brezis, *Functional Analysis, Sobolev Spaces and PDE*, Comments on Chapter 9, item 7, Lemma 9.9, printed p. 315 (`Brezis2011.pdf`, PDF p. 330, which has a clean text layer; printed = PDF - 15, confirmed at pp. 69, 204, 213, 263, 285, 312, 313, 315).

What they say. Evans fixes, for the whole of §5.5, 1 <= p < infinity (p. 271). Step 1 of Theorem 1 assumes u in C^1 of the closure, flattens the boundary near a point to the plane x_n = 0, takes a cutoff zeta in C_c^infinity(B) that is 1 on the half-radius ball, and obtains, by integrating (zeta abs(u)^p) in x_n, that the integral over the flat piece Gamma of abs(u)^p dx' is at most a constant C times the integral over the half-ball B^+ of abs(u)^p + abs(Du)^p. The constant is unspecified. Brezis's Lemma 9.9 says, for 1 <= p < infinity, that the L^p norm on R^(N-1) of u(x',0) is at most C times the W^{1,p}(R^N_+) norm for u in C_c^1(R^N), proved by the same fundamental-theorem argument with G(t) = abs(t)^(p-1) t. Neither source prints a box estimate with explicit side-length constants, and neither prints a statement for interior slices.

## Status of the statement: a project lemma without a printed source

The inequality in the note (slice L^p norm at height c over Q_i is at most l^(-1/p) times the box L^p norm of u plus l^(1-1/p) times the box L^p norm of the i-th partial derivative, where l = b_i - a_i) is not printed in either source. The note's Fidelity section calls it "a local coordinate-box estimate", says it "does not state Evans's trace-operator theorem", and contrasts its explicit constants with Evans's unspecified one, and calls Evans's Step 1 and Brezis's Lemma 9.9 "the source argument" and "a related estimate". It never says in so many words that no printed source states this exact inequality, which would be better. It does not claim to be a printed result. I therefore classify it by its mathematics, and flag this as a wording finding.

## Mathematics (my own proof sketch, independent of the Lean proof)

Let u be C^1 near each point of Q, a_i < b_i, 1 <= p < infinity, c in [a_i, b_i]. For y in Q_i and r in [a_i,b_i], u(c,y) = u(r,y) + the integral from r to c of d_i u(t,y) dt, so abs(u(c,y)) <= abs(u(r,y)) + the integral over [a_i,b_i] of abs(d_i u(t,y)) dt. Averaging over r gives abs(u(c,y)) <= l^(-1) times the integral of abs(u(r,y)) dr plus the integral of abs(d_i u(t,y)) dt. Take the L^p(Q_i) norm and apply Minkowski. By Hölder, the integral of abs(u(r,y)) dr is at most l^(1-1/p) times the L^p(dr) norm, so the first term has norm at most l^(-1) l^(1-1/p) = l^(-1/p) times the L^p(Q) norm of u (Tonelli), and similarly the second has norm at most l^(1-1/p) times the L^p(Q) norm of d_i u. The inequality is true as stated, for p = 1 as well. When another side has zero length, Q_i has measure zero and the left side is 0. When n = 0, Q_i is the one-point space of measure 1 (`Fin 0 → ℝ`) and the statement is the one-dimensional estimate. The mathematical statement uses a_i < b_i: if a_i = b_i the factor l^(-1/p) is undefined (in Lean it would be 0 and the statement false, e.g. u = 1, c = a_i, n >= 1 with a positive transverse volume). So a_i < b_i is necessary, not excess.

## Lean (Challenges.AnalysisBase.Sobolev.BoxTrace, `box_c1_face_trace_le`)

The note's Lean block matches the challenge. In the conclusion `ENNReal.ofReal (b i - a i)⁻¹ ^ p.toReal⁻¹` parses as `(ENNReal.ofReal ((b i - a i)⁻¹)) ^ (p.toReal⁻¹)` with real exponent, and the second constant as `(ENNReal.ofReal (b i - a i)) ^ (1 - p.toReal⁻¹)`, which are l^(-1/p) and l^(1-1/p). Slices are `fun y => u (i.insertNth c y)` on `Icc (a ∘ i.succAbove) (b ∘ i.succAbove)`, which is Q_i with coordinates in the original order. The derivative is `fderiv ℝ u x (Pi.single i 1)`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ, a b : Fin (n+1) → ℝ | typing | Coordinates of the box Q = product of [a_j, b_j]. |
| hab : a ≤ b | standing | The convention that Q is a box (nonempty coordinate intervals), explicit in the note's Statement. The statement is also true without it (if some a_j > b_j then Q_i or Q is empty and the left side is 0, or Q empty gives i-th interval empty), so this is a definitional convention, not a restriction; no source prints a box statement to compare. |
| i : Fin (n+1) | typing | The selected coordinate. |
| hi : a i < b i | standing | Necessary: l^(-1/p) must be defined (counterexample above). |
| p : ENNReal, hp : 1 ≤ p | source | Evans p. 271 and Brezis Lemma 9.9 both take p >= 1. |
| hp_top : p ≠ ⊤ | standing | Evans §5.5 fixes 1 <= p < infinity on p. 271, and Brezis Lemma 9.9 is stated for 1 <= p < infinity (p. 315). The estimate is also true at p = infinity (sup of the slice <= sup of u + l times sup of d_i u), which plan.md section 14 ("Endpoints") would prefer to see covered; see findings. |
| u : (Fin (n+1) → ℝ) → ℝ | typing | Total real-valued function carrier. |
| hu : ContDiffAt ℝ 1 u x for every x in Icc a b | source | Evans Step 1 assumes u in C^1 of the closure; the ambient neighbourhood version makes the derivative genuine on Q (it is the usual C^1 up to the boundary for a box). |
| c : ℝ, hc : c ∈ Icc (a i) (b i) | source | The slice height lies in the closed interval, including both faces. |

## Constants and witnesses

None are existential. The constants are explicit functions of l and p, as the note states. Evans's constant is unspecified and depends on the domain; replacing it by an explicit one is a stronger conclusion, valid by the sketch above.

## Traps of step 4

- Junk values: `fderiv` is genuine on Q by hu. The functions u and the derivative are continuous on the compact box, so all `eLpNorm` values are finite and the slice is measurable (continuous). No Bochner integral, `sSup`, truncated subtraction or division by zero appears (ℓ⁻¹ is guarded by hi). The note's Statement is true as mathematics without any hidden convention (the n = 0 and zero-width conventions are stated).
- Vacuity: no; any C^1 function on a box with a_i < b_i satisfies the hypotheses.
- Restriction: this is not a restriction of a printed class, since no printed statement of this inequality exists. p < infinity follows Evans §5.5 and Brezis Lemma 9.9.
- Statement stands alone: yes; Q_i, l, d_i, the insertion map and the measure are defined in the Statement.
- Mathlib restatement: no. The proof is a Tonelli and fundamental-theorem argument, not one or two Mathlib lemmas.

## Findings, not failures

(a) The Fidelity section should say in one plain sentence that no printed source states this inequality. (b) p = infinity is true here and could be added as a case. (c) The Fidelity section says the Evans argument is on "p. 272"; I confirm Theorem 1, Step 1 and inequality (1) on printed p. 272. Brezis Lemma 9.9 is on p. 315 as cited.

Verdict: PASS

The Lean statement is a correct, explicit-constant box version of the flat-boundary trace estimate of Evans §5.5 Step 1 and Brezis Lemma 9.9, with every hypothesis either printed, a source standing assumption (p < infinity) or necessary for the statement to be defined (a_i < b_i), and my own proof sketch confirms it.
