# Fidelity comparison: Box-C1-Face-Trace-Inequality

Auditor: codex.

## Source premises reconstructed before reading the note or Lean

Evans, literature/books/foundations/Evans2010.pdf, §5.5, printed pp. 271–273 (PDF 286–288): fix 1 ≤ p < ∞ and a bounded open Euclidean domain U with C¹ boundary. There exists a bounded linear T: W¹ᵖ(U) → Lᵖ(∂U), agreeing with boundary restriction for continuous representatives, with norm bound C(p,U) uniform over all u. The proof first treats C¹ functions and a flat boundary patch, then charts and density. Brezis, literature/books/foundations/Brezis2011.pdf, Comment 7, Lemma 9.9, printed p. 315 (PDF 330): for 1 ≤ p < ∞ on the half-space Rⁿ₊, there exists C independent of u such that every globally compactly supported C¹ real u satisfies the boundary Lᵖ bound by its W¹ᵖ norm. Lebesgue volume and induced boundary measure, positive integer dimension, and scalar real functions are the conventions. Neither passage prints a finite-box constant or an infinity-endpoint formula.

This reconstruction was written before opening the note body, target Lean, or challenge; only citation locators were consulted beforehand.

Verdict: PASS — the stated project lemma is a valid smooth-box trace estimate, including both endpoints, and matches its Lean contract.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| `n : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Ambient dimension is n+1; n=0 is the one-dimensional case. |
| `a : Fin (n+1) → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Lower corner of the closed coordinate box. |
| `b : Fin (n+1) → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Upper corner; the source does not print this box formula. |
| `hab : a ≤ b` (called `hle` in Poincaré) | ruled (plan.md, section 7, Restricted statements and project lemmas) | Every coordinate interval is ordered; zero transverse widths are admitted. |
| `i : Fin (n+1)` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Chosen normal coordinate; positive ambient dimension is built in. |
| `p : ℝ≥0∞` | typing | Extended exponent represents finite p and infinity. |
| `hp : 1 ≤ p` | ruled (pending_decisions.md, R12; docs/SPEC_CHANGES.md, 7 December 2026) | Finite range from source, infinity included under the recorded endpoint ruling. |
| `u : (Fin (n+1) → ℝ) → ℝ` | standing | Scalar real function, represented in finite coordinate space. |
| `hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Explicit ambient C¹ restriction, disclosed in title and Statement. |
| `x` in `hu` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Every box point, including boundary points. |
| `x ∈ Icc a b` in `hu` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Only the box is required to have neighborhood C¹ regularity. |
| `hi : a i < b i` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Strictly positive thickness in the traced direction. |
| `c : ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Arbitrary face or interior slice height. |
| `hc : c ∈ Icc (a i) (b i)` | ruled (plan.md, section 7, Restricted statements and project lemmas) | The slice lies in the box. |
| `y : Fin n → ℝ` in the trace integrand | typing | Transverse integration variable. |
| `x : Fin (n+1) → ℝ` in the derivative norm | typing | Volume integration variable. |

## Source against note; note against Lean

The note carries `project-lemma` and explicitly disclaims the general Sobolev trace operator, arbitrary C¹ domains, and whole-boundary integration. Its coordinate-box, C¹, selected-derivative and interior-slice changes are therefore disclosed, admissible under plan.md section 7. It accurately identifies the finite-exponent source and gives the infinity extension separately. It does not claim to complete Evans's trace theorem.

Read `lean/AnalysisBase/Sobolev/BoxTrace.lean:680` and `Challenges/AnalysisBase/Sobolev/BoxTrace.lean:44`. The order is: all box data, selected coordinate and its positive width, exponent, function and regularity, then arbitrary allowed height. The left measure is n-dimensional Lebesgue measure on the omitted-coordinate box, not ambient measure of a face (which would be zero). `i.succAbove` keeps the other coordinates in order, and `insertNth` inserts the height. Both sides use unnormalized measures. The inverse is the inverse of the positive real width, embedded in ENNReal, followed by real exponentiation. This is exactly ℓ^(-1/p). At infinity `p.toReal=0` and its inverse is 0, giving coefficients 1 and ℓ as expressly stated.

## Independent proof and constant dependence

Put ℓ=bᵢ−aᵢ>0. FTC gives, for each transverse y and r in the interval,
|u(c,y)| ≤ |u(r,y)| + ∫ₐᵇ |∂ᵢu(q,y)|dq.
Average over r. Minkowski in transverse Lᵖ, followed by Hölder in r and Fubini, bounds the averaged first term by ℓ^(-1/p)‖u‖ₚ and the second by ℓ^(1−1/p)‖∂ᵢu‖ₚ. This also works at p=1. At infinity, when the transverse box has positive volume, continuity on the full box makes every pointwise value bounded by the essential supremum; hence the stronger estimate ‖u(c,·)‖∞≤‖u‖∞ suffices. If a transverse side vanishes, both relevant restricted measures are zero. Thus the displayed constants depend only on selected thickness and exponent, uniformly over height, u, other side lengths and dimension. There is no existential constant that can secretly depend on u.

## Definitions, nonvacuity, endpoints and junk values

No project structure occurs. `ContDiffAt` is ambient regularity, so the Fréchet derivative is genuine at every point used, including faces. Continuity of u and its derivative on compact Q makes all norms finite, and the transverse restrictions continuous. The positive-width hypothesis removes division by zero and ensures the infinity proof uses a full-dimensional box whenever the transverse box is non-null. ENNReal's totalization is not producing the estimate.

On the unit box, u=1 supplies a nonzero admissible witness and equality for the first term; u(x)=xᵢ supplies a nonzero normal derivative. These work for every allowed p. For n=0 the transverse measure is the mass-one measure on the singleton R⁰, so this is an ordinary point-evaluation estimate. The note states that convention. The result is readable as a smooth trace bound and is useful without claiming a general trace construction.

## Mechanical checks and scope of review

The current export was checked against the source tree. The production and challenge exported signatures are identical. `mfg.py coherence` reported no warning or problem for this note; in particular its statement closure contains no argument-free project `Prop`. Its two global failures concern only stale built book editions. The global upstream-note backlog is not a hypothesis of this theorem. No comparison by another system was opened, and no audit record or build was made.

Known traps checked: the target is scalar real, so no missing Banach/Radon–Nikodym assumption; it asserts neither dual representation at infinity nor weak subsequence compactness at one. The whole-space test/support issues are addressed above. `mfg.py audit-form` is the final syntax/form check, not mathematical evidence.
