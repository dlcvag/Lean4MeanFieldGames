# Fidelity comparison: Box-Odd-Reflection-C1

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Lean

Source read: Brezis (2011), §9.2, Lemma 9.2 with its proof, printed pp. 272-274 (PDF pp. 287-289, opened with `pdftotext`). It concerns the EVEN reflection ũ(x', x_N) = u(x', −x_N) of u ∈ W^{1,p}(Q_+), 1 ≤ p ≤ ∞, shows ũ ∈ W^{1,p}(Q) with factor-2 norm bounds, and proves it through weak identities (7), (8): the tangential derivatives reflect evenly and the normal derivative reflects oddly (the sign change in the f^# of the proof). Nothing on p. 273-274 states an odd reflection of a function vanishing on the face, nor classical C^1 regularity of a reflected function. The note itself says so plainly ("it does not state this odd-reflection C^1 theorem"), so I classify by the mathematics: this is a project lemma with no printed source, inspired by the reflection argument.

## Statement against Lean

Note Statement: n ∈ ℕ, i ∈ {1..n}, a ≤ b in ℝ^n, Q = ∏[a_k, b_k], a' with a'_i = 2a_i − b_i, Q' = ∏[a'_k, b_k]; u : ℝ^n → ℝ is C^1 near each point of Q and u(x) = 0 for every x ∈ Q with x_i = a_i; w(x) = −u(R x) for x_i < a_i and u(x) for x_i ≥ a_i. Then w is C^1 on the open set int(Q'). Degenerate boxes allowed (then the open set is empty).

Lean (`Challenges.AnalysisBase.Sobolev.BoxReflection`, `box_odd_reflection_c1`): `hle : a ≤ b`, `i`, `hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x`, `hface : ∀ x ∈ Icc a b, x i = a i → u x = 0`, conclusion `ContDiffOn ℝ 1 (fun x => if x i < a i then -u (update x i (2 * a i - x i)) else u x) (interior (Icc (update a i (2 * a i - b i)) b))`. Binder by binder this is the Statement; `ContDiffOn ℝ 1 … s` with s open is "C^1 on s" in the usual sense (and `ContDiffOn` is not a junk predicate: no `fderiv` value is used).

## Truth of the Statement (own proof sketch)

Let x ∈ int(Q'). If x_i > a_i, w = u near x, C^1 by hypothesis (x ∈ Q, and the neighbourhood lies in Q's interior or in the C^1 neighbourhood). If x_i < a_i, then w = −u ∘ R near x with R an affine isometry, and R x ∈ Q (R maps [2a_i − b_i, a_i) into (a_i, b_i]), so w is C^1 there. If x_i = a_i, then x ∈ Q, the other coordinates are interior to the box, and u is C^1 on a neighbourhood N of x. The face set {y : y_i = a_i} ∩ N lies in Q's face (other coordinates stay interior), so u = 0 on it and all tangential derivatives ∂_k u (k ≠ i) vanish there. On N ∩ {y_i ≥ a_i}, w = u. On N ∩ {y_i < a_i}, w = −u∘R, whose derivatives are −∂_k u(R y) for k ≠ i (→ 0 at the face, matching ∂_k u = 0) and +∂_i u(R y) (→ ∂_i u at the face, matching). Values match since u = 0 on the face. A continuous function that is C^1 on both closed half-neighbourhoods with equal values and equal derivatives on the interface is C^1 across it (mean value theorem along segments crossing the interface). Hence w is C^1 on int(Q'). If some side is degenerate, int(Q') = ∅ and the claim is vacuous but true (the note says so). The Statement is true in ordinary mathematics; it needs no Lean convention.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ, a b : Fin n → ℝ | source | The box of the Statement (project lemma; no printed counterpart). |
| hle : a ≤ b | source | The note's box assumption; degenerate sides allowed. |
| i : Fin n | source | Reflecting coordinate. |
| u, hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x | source | "C^1 in an ambient neighbourhood of each point of Q" of the Statement. |
| hface : ∀ x ∈ Icc a b, x i = a i → u x = 0 | source | The note's vanishing hypothesis on the reflecting face; it is necessary for the conclusion (if u ≠ 0 on the face the odd reflection jumps and is not even continuous). |
| conclusion: ContDiffOn ℝ 1 w (interior (Icc a' b)) | source | w is C^1 on the open doubled box, as stated. |

## Traps of step 4

- Junk values: none. `ContDiffOn` involves no totalized quantity, the `if` branches evaluate u only at points of Q (for x ∈ int Q', x or R x lies in Q) so u's behaviour outside Q is irrelevant, and `interior` is the topological interior in the sup-norm topology on `Fin n → ℝ`, which equals the product of the open intervals.
- Vacuity: hypotheses satisfiable (u = x_i − a_i). In the degenerate case the conclusion is trivially true, as the note declares; the nondegenerate case is substantive.
- Restriction of the source's class: no printed statement exists, so nothing is restricted; the note does not claim a printed statement (it says Lemma 9.2 is about the even reflection of W^{1,p} and does not state this theorem).
- Extra hypotheses: `hface` is a genuine necessary hypothesis of the lemma's own statement, not an excess over a source.
- Statement stands alone: yes (R, w, Q, Q' defined; LaTeX throughout).
- Mathlib restatement: no (several hundred lines in `BoxReflection.lean`; no single Mathlib theorem does this).
- Fidelity-section accuracy: Lemma 9.2 is at printed p. 273, proof pp. 273-275: confirmed (the proof I read begins on p. 273 and continues on p. 274; I did not open p. 275). The description of Lemma 9.2 as the even reflection of W^{1,p} on a half-cylinder is accurate. The claim "it does not state this odd-reflection C^1 theorem" is accurate on the pages I read.

Verdict: PASS

Reasons: a derived project lemma, plainly declared as not printed in the cited source; the Statement is true as ordinary mathematics (sketch above) and agrees with the Lean binder by binder; no junk value, no vacuity and no excess hypothesis.
