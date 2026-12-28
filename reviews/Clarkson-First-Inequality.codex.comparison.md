# Clarkson-First-Inequality — codex fidelity comparison

Date: 2026-11-27.

Source reconstruction (recorded before opening the production Lean or challenge)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 4.10 proof Step 1, (8), p. 95; checked in `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` points to this 2011 book; the key suffix is not its publication year. PDF page numbers are printed page numbers + 15.

Standing setting: (Ω, M, μ) is a sigma-finite measure space (Chapter 4 opening, printed p. 89); functions are real valued, and functions equal almost everywhere are identified (p. 90). For every finite real p with 2≤p<∞ and every f,g∈L^p, ||(f+g)/2||_p^p+||(f−g)/2||_p^p≤(||f||_p^p+||g||_p^p)/2. Equivalently the unnormalized right coefficient is 2^(p−1). This coefficient depends only on p. No support, sign, or normalization hypothesis is imposed.

Order disclosure: citation metadata/Fidelity citation lines were used to locate the source before this reconstruction; the complete note, production Lean, and challenge were not opened until afterward.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| universe level | typing | Universe of the measure-space carrier. |
| `α : Type*` | source | Arbitrary underlying set Ω. |
| `MeasurableSpace α` | standing | The sigma algebra M of the source measure space. |
| `μ : Measure α` | ruled | Arbitrary measure instead of the chapter’s sigma-finite measure: plan.md section 14; independent justification below. |
| `p : ℝ≥0∞` | source | Exponent in the stated finite range. |
| `Fact (1 ≤ p)` | typing | Supplies the normed-space instance for Lp; follows from hp2 and adds no restriction. |
| `hp2 : 2 ≤ p` | source | Clarkson first range. |
| `hp_top : p ≠ ∞` | source | The printed exponent is finite. |
| `F : Lp ℝ p μ` | source | Arbitrary real Lp equivalence class, with finite norm. |
| `G : Lp ℝ p μ` | source | Second arbitrary real Lp class, independent of F. |

Verdict: PASS

Source against note. The source's normalized inequality (8), printed p. 95, becomes the note's inequality after multiplication by 2^p. This gives exactly the coefficient 2^(p−1), with the correct direction and p-th powers. The real-valued setting matches the source. The measure generalization is valid under plan.md section 14.

Independent proof for arbitrary measures. For real a,b, put A=|a+b|², B=|a−b|² and r=p/2≥1. Then A^r+B^r≤(A+B)^r=2^r(a²+b²)^r≤2^(2r−1)(|a|^(2r)+|b|^(2r)). Integrate this pointwise inequality for representatives of F,G. All p-th powers are integrable, and their integrals are the respective Lp norms raised to p. This works on any measure space and retains the coefficient exactly; it is useful for the project's general Lp estimates.

Note against Lean. `[Fact (1≤p)]` is redundant mathematically and only supplies the normed-space structure. The hypotheses give finite `p.toReal≥2`, so no ∞-to-zero conversion is exploited. `Lp ℝ p μ` builds membership into the carrier; it does not quantify over arbitrary nonintegrable functions. Sum and difference are operations on a.e. classes and their norms are representative-independent.

Constants, endpoints, and junk. The coefficient depends only on p, never on μ, F or G. At p=2 the inequality is equality. At p=∞ the formula is not a meaningful p-th-power estimate; literally `toReal ∞=0` would make the displayed Lean expression 2≤1, so `hp_top` blocks a genuine junk-exponent problem. The note explains that exclusion. Its secondary citation to Theorem 4.10 for failure of uniform convexity at ∞ is imprecise: that theorem asserts reflexivity for finite p, rather than that negative claim. The negative claim itself is correct, as (1,1) and (1,−1) in ℓ∞² have norm 1 and a midpoint of norm 1. This does not affect the correctly located source inequality.

Vacuity, readability and strength. On a one-point probability space take F=G=1: both sides equal 2^p, showing nonvacuity and sharpness. Zero functions are also handled (positive exponents give zero powers). No derivatives or unguarded reciprocal occur. The formula is a full Clarkson inequality, not only a scalar helper or an arbitrary triangle-inequality bound. It does not generalize to arbitrary Banach-valued functions without geometry; real values are explicitly enforced. No support or duality trap arises.

Definitions and closure. At this pin, `MemLp f p μ` is defined as `eLpNorm f p μ < ∞`. Crucially, `eLpNorm` itself is ∞ when f is not almost everywhere strongly measurable; thus `MemLp` includes measurability, not just a numeric bound. For 0<p<∞ the norm is the p-th root of the nonnegative integral of |f|^p; at ∞ it is the essential supremum. `Integrable` explicitly includes almost-everywhere strong measurability and finiteness of the integral of the norm. `Lp` consists of a.e.-equivalence classes with finite norm. These are upstream definitions, not project-defined bundles. The exported local statement closure contains only the theorem, so there are no project structure fields or argument-free assumptions to expand. All assertions involving representatives are a.e.-invariant (a countable intersection handles a sequence). These theorem notes do not require separate definition verdicts; body, carrier, representative independence and choice dependence of the used definitions were nevertheless checked.

Mechanical checks. `python3 -B tools/mfg.py coherence` emitted no warning or failure naming this note, and no argument-free-Prop warning for its closure. Its global exit 1 was caused by “the built book edition is out of date”; three unrelated paper-task warnings and the aggregate notice of 388 undocumented upstream declarations were also printed. This is not a passing global coherence check. Production and challenge exported statement expressions are identical; source signatures and the note’s displayed signature also agree. No new build or kernel replay is claimed.

