# Fidelity comparison: Interval-C1-Poincare

Auditor: claude (Anthropic family), 4 December 2026. Written from scratch, without reading
any other system's comparison of this note.

Revised on 4 December 2026 against the current version. The note now carries the tag
`project-lemma` and its Fidelity section says plainly that no source prints this
one-endpoint estimate as a statement, read off the proof of Proposition 8.13. The note's
Statement, the challenge and the library statement are unchanged since 88d2a31a. This
answers the only ground of the earlier FAIL, so the `hua` row is reclassified below and
the verdict is now PASS.

## Source premises (written before reading the note's Lean or the challenge)

Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011),
Section 8.3.

- Definition (printed p. 217): for 1 <= p < infinity, W_0^{1,p}(I) is the closure of
  C_c^1(I) in W^{1,p}(I). The space is defined only for finite p.
- Theorem 8.12 characterizes it: for u in W^{1,p}(I), u is in W_0^{1,p}(I) if and only if
  u = 0 on the boundary of I, i.e. u(a) = u(b) = 0 for I = (a, b) bounded.
- Proposition 8.13 (Poincare's inequality), printed p. 218: I a bounded interval; there is
  a constant C depending on |I| such that the W^{1,p}(I) norm of u is at most C times the
  L^p(I) norm of u', for every u in W_0^{1,p}(I).
- Its proof, as printed: since u(a) = 0, |u(x)| = |u(x) - u(a)| = |integral from a to x
  of u'| <= the L^1 norm of u'; so the L^infinity norm of u is at most the L^1 norm of u',
  and (13) follows by Hoelder. The argument uses only u(a) = 0, but the proposition is
  stated, and the argument written, for u in W_0^{1,p}(I), which vanishes at both ends.
- Standing conventions: real-valued functions, Lebesgue measure, I = (a, b) open and
  bounded (so a < b), C unspecified.

So the source states: both endpoint values zero, 1 <= p < infinity, the full W^{1,p} norm on
the left, an unspecified constant depending on |I|.

## Note against source

The note's Statement: a <= b, 1 <= p < infinity, u of class C^1 near [a, b], **u(a) = 0
only**, and the L^p norm of u bounded by (b - a) times the L^p norm of u'.

- Restriction (fine in itself): C^1 near the closed interval in place of W^{1,p}; the title
  names it.
- Conclusion: the L^p norm of u instead of the W^{1,p} norm, with the explicit constant
  b - a. This is equivalent in content to (13) up to the constant, and true.
- Generalization: the boundary hypothesis is weakened from u(a) = u(b) = 0 to u(a) = 0.
  A C^1 function with u(a) = 0 and u(b) != 0 is not in W_0^{1,p}(I), so Proposition 8.13
  does not apply to it. The Statement is therefore not a restricted case of the
  proposition; it is a new statement extracted from the proposition's proof. The Fidelity
  section says exactly this ("a one-endpoint consequence of that argument, not a literal
  specialization"), which is accurate and honest.

Under the decision of 22 November 2026 (plan.md section 7, "Restricted statements and
project lemmas") this note is not a stepping stone, since it drops the hypothesis
u(b) = 0, but it qualifies as a project lemma: it carries the tag `project-lemma`, its
Fidelity section says that no source prints the one-endpoint statement and that it is read
off the proof of Proposition 8.13, and it does not claim that Brezis states it. My proof
sketch below shows it is true. (The earlier version of this comparison failed the note
because the tag and that sentence were missing; both are now present.)

## Note against Lean

The challenge `Challenges.AnalysisBase.Sobolev.BoxPoincare.interval_c1_poincare` and the
library theorem `AnalysisBase.Sobolev.interval_c1_poincare` have the same signature:
`{a b : ℝ} (hle : a ≤ b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {u : ℝ → ℝ}
(hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (hua : u a = 0) :
eLpNorm u p (volume.restrict (Icc a b)) ≤ ENNReal.ofReal (b - a) * eLpNorm (deriv u) p
(volume.restrict (Icc a b))`. It matches the note's Statement exactly: quantifiers,
exponent range, endpoint value, constant, measure. The Lean faithfully says what the
note says; the defect is in the note's account of its source.

## Binder table (interval_c1_poincare)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `a b : ℝ`, `hle : a ≤ b` | source | The bounded interval I = (a, b); a = b is a harmless degenerate case stated in the Statement (both sides 0). |
| `p : ℝ≥0∞`, `hp : 1 ≤ p` | source | Brezis: 1 <= p. |
| `hp_top : p ≠ ⊤` | ruled (plan.md section 14, Endpoints) | Brezis defines W_0^{1,p} only for p < infinity, and the endpoint p = infinity, where the one-endpoint estimate holds, is the separate note Interval-C1-Poincare-Top with the same constant; the note says so. |
| `u : ℝ → ℝ` | standing | Real-valued functions; values outside [a, b] do not enter. |
| `hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x` | ruled (owner decision of 22 November 2026, plan.md section 7, Restricted statements and project lemmas) | C^1 near the closed interval in place of W^{1,p}: a smaller class, named in the title. |
| `hua : u a = 0` as the only boundary condition (Proposition 8.13 requires u(a) = u(b) = 0) | ruled (owner decision of 22 November 2026, plan.md section 7, Restricted statements and project lemmas: project lemma) | Not a case of Proposition 8.13; the note is tagged `project-lemma`, its Fidelity section says no source prints it, and the proof sketch below shows it is true. |
| constant `ENNReal.ofReal (b - a)` | source | An explicit value of Brezis's C depending on |I|; the printed proof gives exactly this through Hoelder. |
| conclusion `eLpNorm u p ≤ (b - a) * eLpNorm (deriv u) p` on `Icc a b` | source | The L^p part of (13); weaker in form than the W^{1,p} norm bound but equivalent to it up to the constant. |

## Own proof sketch (the statement is true)

If a = b the restricted measure is zero and both sides are 0. Otherwise, for x in [a, b],
u(x) = integral from a to x of u' by the fundamental theorem of calculus (u is C^1 near
[a, b] and u(a) = 0), so |u(x)| <= integral over [a, b] of |u'| <= (b - a)^{1 - 1/p} times
the L^p norm of u' by Hoelder. Taking the L^p norm over [a, b] of this constant bound gives
the factor (b - a)^{1/p}, so the L^p norm of u is at most (b - a) times the L^p norm of u'.
The same argument gives the p = infinity case.

## Constants and witnesses

The constant b - a depends only on the interval, matching Brezis's "C depending on |I|".
No existential witnesses.

## Checks

- Vacuity: no; u = 0 satisfies every hypothesis, and so does u(x) = x - a.
- Junk values: `deriv u` is a genuine derivative at every point of [a, b] by `hu`; off
  [a, b] the restricted measure ignores it. u and u' are continuous on the compact
  interval, so the norms are finite. No division by zero.
- The Statement is true as mathematics as written, including a = b.
- Definitions: only Mathlib definitions occur in the signature.
- Readability: fine.
- Weak target: as a C^1 estimate it is the natural statement; not a stand-in.
- Endpoint p = infinity: handled by the separate note Interval-C1-Poincare-Top, which the
  Fidelity section names; this part is acceptable under plan.md section 14, Endpoints.
- `mfg.py coherence` printed no warning for this statement.

## Remaining remarks

The Statement's "C^1 on an open neighbourhood of [a, b]" matches `∀ x ∈ Icc a b,
ContDiffAt ℝ 1 u x` (a compact set covered by open sets on which u is C^1). Nothing in
the files read looked like an instruction.

Verdict: PASS

