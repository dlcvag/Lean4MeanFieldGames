# Fidelity comparison: Box-C1-Face-Trace-Inequality-Top

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

Evans, Partial Differential Equations (local Evans2010.pdf), §5.5 pp. 271–273: bounded C¹ domain U, 1≤p<∞, every u∈W¹,p(U), trace agrees with boundary restriction for continuous u, and norm bound with C depending only on p,U. The flat-boundary proof starts with a C¹ function. This does not itself state an infinity endpoint on boxes. Independently, for a nondegenerate closed rectangular box and every continuous u, every coordinate slice has supremum bounded by the essential supremum in the box: every relative neighborhood of every box point has positive box volume. Thus the desired endpoint can be a project corollary, with constant 1 and no dependence on u or slice. Any additional normal-derivative term must be nonnegative. Brezis §9 comments on traces is corroborating background, not an exact endpoint citation.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| n : ℕ | standing | Dimension n+1 of the ambient coordinate box. |
| a : Fin (n+1) → ℝ | ruled | docs/SPEC_CHANGES.md, 28 November 2026: explicit box endpoint target. |
| b : Fin (n+1) → ℝ | ruled | docs/SPEC_CHANGES.md, 28 November 2026: explicit box endpoint target. |
| hab : a ≤ b | ruled | docs/SPEC_CHANGES.md, 28 November 2026: coordinate-box setting; permits degenerate transverse sides. |
| i : Fin (n+1) | source | Chosen normal coordinate in the flat-face argument. |
| hi : a i < b i | ruled | docs/SPEC_CHANGES.md, 28 November 2026: positive normal side length for the endpoint specialization. |
| u : (Fin (n+1) → ℝ) → ℝ | source | Real scalar function on ambient coordinates. |
| hu : ∀ x∈Icc a b, ContDiffAt ℝ 1 u x | source | Ambient C¹ regularity used in Evans’s flat-face step. |
| x in hu | source | Every point of the closed box. |
| x∈Icc a b in hu | source | Regularity includes all faces and corners. |
| c : ℝ | ruled | docs/SPEC_CHANGES.md, 28 November 2026: every coordinate slice in the interval. |
| hc : c∈Icc (a i) (b i) | ruled | docs/SPEC_CHANGES.md, 28 November 2026: includes both endpoint faces. |
| y in the trace norm | typing | Coordinates on the transverse n-dimensional box. |
| x in the derivative norm | typing | Ambient integration variable. |

## Comparison and checks

Source → note: this is openly a project endpoint estimate, not a claim that Evans's finite-p density proof proves W¹,∞ density. The 28 November 2026 `docs/SPEC_CHANGES.md` entry explicitly adds this endpoint. It also justifies the box/slice formulation rather than pretending that a box has C¹ boundary at its corners. The degeneracies not covered by the initial nondegenerate proof sketch are handled below.

Note → Lean: the full signature is present in `Challenges/AnalysisBase/Sobolev/BoxTrace.lean:69`. The note correctly labels it queued/stated; no production declaration with this name was found under `lean/AnalysisBase`. The insertion is `i.insertNth c`, with transverse endpoints `a ∘ i.succAbove` and `b ∘ i.succAbove`. All norms use exponent `⊤` and restricted unnormalized volume. The derivative is `fderiv ℝ u x (Pi.single i 1)`, not the full gradient norm. Its coefficient is exactly `ENNReal.ofReal (b i-a i)`; the function norm has coefficient 1.

Independent proof of the ruled endpoint: if a transverse side has length zero, its product measure is zero and the left eLpNorm is 0. If no transverse side degenerates, all ambient sides are positive because hi supplies the normal side. Every relative neighborhood of every closed-box point contains a positive-volume piece of the box. For continuous u, a point value strictly exceeding its essential supremum would therefore violate the essential bound on a positive-measure neighborhood. Thus every slice point value is bounded by the bulk essential supremum. Take the slice essential supremum and add the nonnegative normal-derivative term. The same proof covers the normal endpoints. When n=0 the transverse space is a singleton of mass 1, and the one-dimensional pointwise bound applies. No unjustified restriction of an a.e. bulk statement to a null face occurs.

Constants/witnesses: there is no existential constant. The coefficients 1 and ℓᵢ depend only on the selected side length and not on u or c. The stated estimate is weaker than the valid bound without the derivative term, deliberately retaining the finite-p endpoint constants; this is the actual declared endpoint target, not a substitute for construction of a full Sobolev trace operator.

Vacuity/junk: u=1 on a unit box gives both trace and bulk norm 1 and normal derivative zero. Ambient C¹ ensures genuine derivatives on Q, including boundaries; off-Q fallback values have no mass. Transverse degeneracy is explicitly disclosed and legitimately makes the left norm zero. No reciprocal length or nonintegrable Bochner integral occurs. Hypotheses are ordinary geometric/regularity conditions, with no project structures. This statement makes no L∞ duality, compact-support density or weak-compactness assertion.

Verdict: PASS

## Mechanical checks

`python3 tools/mfg.py coherence` printed no warning for this target, including no argument-free `Prop` warning. Its two errors are stale generated book editions; its task warnings are unrelated. No book, note, declaration or record was changed. This audit does not claim a fresh build or kernel replay.
