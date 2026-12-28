# Fidelity comparison: Beppo-Levi-Monotone-Convergence

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Theorem 4.1 (monotone convergence, Beppo Levi), printed p. 90 (PDF p. 105, page image inspected), with the chapter's standing assumptions on printed p. 89 (PDF p. 104).

Standing: (Omega, M, mu) is a measure space; the book also assumes mu sigma-finite "even though this is not essential". Functions are real-valued and measurable; L^1 is the space of integrable real functions.

Theorem 4.1: let (f_n) be a sequence in L^1 with (a) f_1 <= f_2 <= ... a.e. on Omega, (b) sup_n of the integral of f_n is finite. Then f_n(x) converges a.e. to a finite limit f(x), f is in L^1, and ||f_n - f||_1 -> 0. The limit is determined up to a null set.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| alpha, MeasurableSpace alpha, mu : Measure alpha (arbitrary measure space, no sigma-finiteness) | ruled | plan.md section 14, "Measure theory and L^p estimates: general measures". Brezis itself calls sigma-finiteness inessential (p. 89). Own sketch: put g_n = f_n - f_1 >= 0 a.e., increasing, with integral at most C - int f_1; the monotone convergence theorem for [0,infty]-valued functions holds on every measure space, so sup g_n is integrable, hence finite a.e.; f = f_1 + sup g_n is integrable, f_n -> f a.e., and |f_n - f| <= |f_1| + |f| gives L^1 convergence by dominated convergence, also valid on every measure space. Sigma-finiteness is never used. |
| f : N -> alpha -> R | typing | The sequence, indexed from 0 instead of 1; functions rather than classes. |
| hf : forall n, Integrable (f n) mu | source | "(f_n) in L^1". `Integrable` includes a.e. strong measurability, the book's measurability. |
| hmono : forall^m x, Monotone (fun n => f n x) | source | Hypothesis (a). One null set for all n instead of countably many; equivalent (countable union of null sets). |
| hbdd : exists C : R, forall n, int f n <= C | source | Hypothesis (b), sup_n int f_n < infinity. The integrals are real numbers (each f n integrable), so a finite supremum is the same as a real upper bound. |
| Conclusion: exists f0, Integrable f0 mu | source | "f belongs to L^1". |
| Conclusion: forall^m x, Tendsto (f n x) atTop (nhds (f0 x)) | source | Convergence a.e. to a finite limit (the target is R, so the limit is finite). |
| Conclusion: Tendsto (n => eLpNorm (f n - f0) 1 mu) atTop (nhds 0) | source | ||f_n - f||_1 -> 0. |

## Constants and witnesses

The conclusion's witness f0 may depend on the sequence, mu and C; it is unique up to a null set. The book's f is the same object. No constants appear.

## Traps

- Integrals: `int f n` is assumed integrable (hf), so it is a genuine Bochner integral, never the junk 0. C only bounds these genuine values. Not vacuous.
- eLpNorm: f0 is concluded integrable, hence a.e. strongly measurable, so `eLpNorm (f n - f0) 1 mu` is the genuine L^1 norm, finite, and its convergence to 0 in ENNReal is meaningful (not the junk infinity).
- Vacuity: constant sequences of an integrable function satisfy all hypotheses; the conclusion is not trivial.
- Restriction: none. The Lean is more general than the book (no sigma-finiteness), by the ruling above. Nothing from the source is dropped: a.e. convergence, integrability and L^1 convergence are all present.
- Extra hypotheses: none.
- Mathlib restatement: no. The proof (`lintegral_iSup'`, then dominated convergence) is a real argument of several steps; no `restates_mathlib` needed.
- Standalone Statement: every symbol is defined in the Statement; mathematics is in LaTeX. The "monotone increasing" wording means non-decreasing, as in the book. Fine.
- Fidelity section: accurate (Theorem 4.1, p. 90; sigma-finiteness dropped).

Verdict: PASS

Every printed hypothesis and conclusion is present with the same quantifiers; the only change is dropping sigma-finiteness, which the book calls inessential and plan.md section 14 allows, and which I proved above is not needed.
