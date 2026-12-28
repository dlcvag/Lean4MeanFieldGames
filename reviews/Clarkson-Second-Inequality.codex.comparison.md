# Clarkson-Second-Inequality — codex fidelity comparison

Date: 2026-11-27.

Source reconstruction (recorded before opening the production Lean or challenge)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Remark 3 after Theorem 4.10, p. 97; Problem 20; checked in `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` points to this 2011 book; the key suffix is not its publication year. PDF page numbers are printed page numbers + 15.

Standing setting: (Ω, M, μ) is a sigma-finite measure space (Chapter 4 opening, printed p. 89); functions are real valued, and functions equal almost everywhere are identified (p. 90). For every real p with 1<p≤2 and every f,g∈L^p, putting q=p/(p−1), ||(f+g)/2||_p^q+||(f−g)/2||_p^q≤((||f||_p^p+||g||_p^p)/2)^(1/(p−1)). The conjugate exponent is determined by p, not a free independent exponent; p=2 is included.

Order disclosure: citation metadata/Fidelity citation lines were used to locate the source before this reconstruction; the complete note, production Lean, and challenge were not opened until afterward.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| universe level | typing | Universe of the measure-space carrier. |
| `α : Type*` | source | Arbitrary underlying set Ω. |
| `MeasurableSpace α` | standing | The sigma algebra M of the source measure space. |
| `μ : Measure α` | ruled | Arbitrary measure instead of the chapter’s sigma-finite measure: plan.md section 14; independent justification below. |
| `p : ℝ≥0∞` | source | Exponent in the source range. |
| `Fact (1 ≤ p)` | typing | Lp normed-space instance; already follows from hp. |
| `hp : 1 < p` | source | Strict lower endpoint in Clarkson’s second formula. |
| `hp2 : p ≤ 2` | source | Upper bound including p=2; also excludes ∞. |
| `F : Lp ℝ p μ` | source | Arbitrary real Lp equivalence class. |
| `G : Lp ℝ p μ` | source | Second arbitrary real Lp class. |

Verdict: PASS

Source against note and Lean. The displayed formula on printed p. 97 was also checked visually: the two left exponents are p′, and the exponent outside the right parenthesis is 1/(p−1). The note and Lean reproduce precisely these exponents and the two factors 1/2. `p.toReal/(p.toReal−1)` is p′, not an independent exponent. This is the actual second Clarkson inequality, not the weaker constant-2 inequalities mentioned in the note.

Independent proof for arbitrary measures. Choose a.e.-equal measurable representatives of F,G. For finite p their supports lie, modulo a null set, in S=⋃_(m≥1)({|F|≥1/m}∪{|G|≥1/m}). Each level set has finite measure by Markov's inequality and finite p-th moment. Thus μ restricted to S is sigma finite. Apply the source inequality there; outside S both representatives vanish, so every norm appearing is unchanged. This proves the arbitrary-measure extension under plan.md section 14. It avoids any unsupported Lp-duality theorem on general measures. Equivalently the scalar inequality plus integration/Minkowski yields the same result. The general measure setting serves the library's shared Lp estimates.

Endpoints and totalization. From 1<p≤2 in ENNReal one gets p≠∞ and 1<p.toReal≤2. Both denominators p.toReal−1 are strictly positive; the conjugate exponent is finite and correct. There is no division by zero or ∞-to-zero shortcut. p=2 gives the parallelogram identity, with p′=2 and right exponent 1. p=1 is not a value of this finite-conjugate power formula: replacing it literally would set both exponents to zero and produce 2≤1. Its limiting triangle-type inequality is a different formula, so there is no valid omitted endpoint specialization here. p=∞ lies outside this inequality's defining range, which the first Clarkson result complements.

Dependencies, vacuity, and definitions. All coefficients and exponents depend only on p. No chosen constants or witnesses occur. F=G=1 on a one-point probability space gives equality 1≤1 for every allowed p; zero cases also behave correctly because all relevant exponents are positive. The use of Lp classes makes norm, addition, subtraction and scalar multiplication independent of representatives. Norms are finite by the subtype, not by a fallback convention.

Readability, strength, and traps. The formula is standard scalar Clarkson, with the full conjugate-exponent conclusion. There is no unjustified vector-valued extension, no identification of (L∞)′ with L¹, and no unsupported weak-compactness claim. Support conditions are not part of this estimate.

Definitions and closure. At this pin, `MemLp f p μ` is defined as `eLpNorm f p μ < ∞`. Crucially, `eLpNorm` itself is ∞ when f is not almost everywhere strongly measurable; thus `MemLp` includes measurability, not just a numeric bound. For 0<p<∞ the norm is the p-th root of the nonnegative integral of |f|^p; at ∞ it is the essential supremum. `Integrable` explicitly includes almost-everywhere strong measurability and finiteness of the integral of the norm. `Lp` consists of a.e.-equivalence classes with finite norm. These are upstream definitions, not project-defined bundles. The exported local statement closure contains only the theorem, so there are no project structure fields or argument-free assumptions to expand. All assertions involving representatives are a.e.-invariant (a countable intersection handles a sequence). These theorem notes do not require separate definition verdicts; body, carrier, representative independence and choice dependence of the used definitions were nevertheless checked.

Mechanical checks. `python3 -B tools/mfg.py coherence` emitted no warning or failure naming this note, and no argument-free-Prop warning for its closure. Its global exit 1 was caused by “the built book edition is out of date”; three unrelated paper-task warnings and the aggregate notice of 388 undocumented upstream declarations were also printed. This is not a passing global coherence check. Production and challenge exported statement expressions are identical; source signatures and the note’s displayed signature also agree. No new build or kernel replay is claimed.

