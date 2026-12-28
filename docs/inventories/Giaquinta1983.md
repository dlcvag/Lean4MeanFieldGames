# Inventory of Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic Systems*

**Date:** 11 December 2026. **Record:** `paper_registry/Giaquinta1983.toml`. **Data:** `paper_registry/inventory/Giaquinta1983.csv`, one row per item, in the book's order.

## What this is

Every definition, theorem, proposition, lemma, example and remark of the source, in its order, with its page, a description in our own words, what its proof uses, and a first verdict on where a formal counterpart is or would live. No statement is copied: read the source for the statement itself.

- **Source.** `literature/books/Giaquinta1983/Giaquinta-Multiple-Integrals-annotated-2026.pdf`, a 74-page annotated and retypeset edition dated 2026 of Giaquinta's Bonn and Florence lecture notes. It is not the printed 1983 book, so its numbering is its own.
- **Pages.** The `page` column is the PDF page. The printed page number is the PDF page minus 6 (printed page 1 is PDF page 7).
- **Labels.** The source numbers only some items: 55 of the 87 have a number such as "Theorem 3.2", and 32 are unnumbered, such as "Theorem (Gårding's Inequality)" or a plain "Remark". So the CSV labels items `<chapter>-<position>` (for example `3-07` is the seventh item of Chapter 3, Theorem 3.2), and `source_label` gives the printed name.
- **Not inventoried.** One exercise (PDF page 10), the "Remarks on the proof" after Theorem 6.5, and statements made in running text, such as the existence argument after the semicontinuity theorem and the properties of difference quotients before Nirenberg's lemma.
- **How it was read.** The text was extracted with `pdftotext -layout`, and every statement and proof was read. Page images were read where the extraction was unclear: PDF pages 12–13, 37, 54, 57 and 63–64.
- **Dependencies** are the items each proof uses, as the proof shows them. Standard tools the book only cites (Hölder, Young, Egorov, Lusin, Sobolev embedding, Lebesgue differentiation) are not listed.

## Verdicts

| Verdict | Meaning |
|---|---|
| `mathlib` | Mathlib has it. The declaration is named |
| `library-partial` | Something close is in the library, or in TauCeti, which the library reaches through its interface layer. The `where` column names it and says what differs |
| `library-candidate` | General mathematics that belongs in the library |
| `book` | The book's own development, a target of a book formalization |
| `expository` | Commentary, or a deep result the book states without proof and outside the library's reach |

TauCeti results get `library-partial`, since the rule is to restate them through the interface. The `where` column says when a TauCeti declaration is not yet behind the interface. Verdicts come from `mfg.py search` and `mfg.py outline` on 11 December 2026, against the library on `main` and the pinned Mathlib and TauCeti. Nothing was compiled, so no verdict claims an exact match. A `library-candidate` verdict means searches found nothing closer. The searches covered Caccioppoli, De Giorgi, Moser, Harnack, Campanato, Morrey, BMO, John–Nirenberg, sharp maximal, Fefferman–Stein, Stampacchia, Gehring, reverse Hölder, Krylov–Safonov, quasiminima, quasiconvexity, hole filling, Hausdorff and semicontinuity. A different name could have escaped them.

## Counts

### By kind

| Chapter | Definitions | Theorems | Propositions | Lemmas | Examples | Remarks | Items | Numbered |
|---|---|---|---|---|---|---|---|---|
| 1. Direct methods |  | 9 | 4 |  | 3 | 8 | 24 | 5 |
| 2. Hilbert-space regularity |  | 5 | 2 | 1 |  | 4 | 12 | 7 |
| 3. Schauder estimates | 2 | 6 | 2 | 1 |  | 1 | 12 | 11 |
| 4. L^p theory |  | 6 | 2 | 3 |  | 2 | 13 | 11 |
| 5. Scalar case | 2 | 5 | 1 | 5 | 1 | 2 | 16 | 13 |
| 6. Vector-valued case |  | 5 |  | 1 | 2 | 2 | 10 | 8 |
| **All** | 4 | 36 | 11 | 11 | 6 | 19 | 87 | 55 |

There are no corollaries.

### By verdict

| Chapter | `mathlib` | `library-partial` | `library-candidate` | `book` | `expository` |
|---|---|---|---|---|---|
| 1 | 2 | 5 | 3 | 6 | 8 |
| 2 |  | 4 | 3 | 3 | 2 |
| 3 |  | 5 | 6 | 1 |  |
| 4 | 1 | 4 | 7 |  | 1 |
| 5 |  | 6 | 5 | 5 |  |
| 6 |  |  | 2 | 5 | 3 |
| **All** | 3 | 24 | 26 | 20 | 14 |

Most of the book is general regularity theory. Only 20 items are the book's own: quasiconvexity, nonlinear systems, quasiminima, the counterexamples and partial regularity.

## Chapter by chapter

**Chapter 1, direct methods and semicontinuity (PDF 7–19).** It needs Riesz and Lax–Milgram, Poincaré and Rellich, weak coercivity, Gårding's inequality for systems, and Tonelli–Morrey semicontinuity, then quasiconvexity. Mathlib has Riesz (`InnerProductSpace.toDual`) and Lax–Milgram (`IsCoercive.continuousLinearEquivOfBilin`). The library has Poincaré on `W^{1,p}_0` of a set inside a slab (`poincare_w1p0_of_subset_slab`), Poincaré–Wirtinger on convex sets, Rellich for `W^{1,p}_0`, and the scalar Gårding bound for bounded coefficients (`garding_energyFormH1_self_norm_of_norm_le`). Its weak lower semicontinuity (`lintegral_le_liminf_of_weakly_tendsto`) is for a convex integrand of the function alone in `L^p`. Missing: semicontinuity for integrands `F(x, u, Du)` under weak convergence in `H^{1,m}`, Gårding for systems under the Legendre–Hadamard condition, Theorem 1.1, Proposition 1.2, and all of quasiconvexity.

**Chapter 2, Hilbert-space regularity (PDF 21–29).** It needs Caccioppoli for systems, Nirenberg's difference-quotient lemma on open sets, and interior and boundary `H²` regularity for systems with Lipschitz coefficients. TauCeti has Caccioppoli for scalar equations with no right-hand side. The library has difference quotients on the torus. Through the interface it has interior `H²` and `H^{k+2}` regularity for scalar equations with constant principal part, and whole-space `H²` for Lipschitz coefficients. Missing: everything for systems, difference quotients on open subsets of `ℝⁿ`, variable Lipschitz coefficients on a domain, and every boundary result.

**Chapter 3, Schauder estimates by Campanato's method (PDF 31–39).** It needs Morrey and Campanato spaces, Campanato's theorem, the constant-coefficient decay estimates, the iteration lemma, and freezing of coefficients. The library has the iteration lemma as stated (`AnalysisBase.Holder.campanato_iteration`), Morrey's Dirichlet growth theorem (`w1p_holderOnWith_preciseRepresentative_of_setIntegral_norm_gradient_le`), and the method of continuity (`method_of_continuity_surjective_iff`). TauCeti has the constant-coefficient decay for scalar equations, the frozen-coefficient comparison, and gradient Hölder continuity for the Laplacian in divergence form. Missing: the Morrey and Campanato spaces themselves, Campanato's theorem, decay for systems, Schauder for variable coefficients, and every boundary estimate.

**Chapter 4, L^p theory (PDF 41–49).** It needs Vitali covering, the maximal function, Marcinkiewicz, Calderón–Zygmund on a cube, John–Nirenberg, Fefferman–Stein and Stampacchia interpolation. Mathlib has Vitali covering. The library has the Hardy–Littlewood weak and strong type bounds and Marcinkiewicz interpolation (`AnalysisBase.Lp.marcinkiewicz_interpolation`). TauCeti has the Calderón–Zygmund decomposition on all of `ℝⁿ`. The library also has interior `W^{2,p}` estimates for scalar non-divergence equations with continuous coefficients. Missing: BMO, John–Nirenberg, the sharp maximal function, Fefferman–Stein, Stampacchia's theorem, and `L^p` estimates in divergence form.

**Chapter 5, the scalar case (PDF 51–60).** It needs De Giorgi classes, the fast geometric convergence lemma, De Giorgi's isoperimetric inequality, local boundedness, the oscillation lemma, Moser's Harnack inequality, Krylov–Safonov, quasiminima and hole filling. The library has the isoperimetric inequality (`w1p_sub_mul_measureReal_mul_measureReal_le_of_ball_subset`). For linear equations with measurable coefficients, TauCeti has De Giorgi's local boundedness, level-set decay, oscillation reduction and Hölder continuity, and Moser's weak and full Harnack inequalities. Missing: the De Giorgi classes for a general exponent `m`, which are what make quasiminima and nonlinear functionals work, and the two real-variable lemmas 5.1 and 5.5. Also missing: Krylov–Safonov, DiBenedetto–Trudinger, quasiminima, and Theorem 5.5.

**Chapter 6, the vector-valued case (PDF 63–69).** It needs the counterexamples, partial regularity, the Hausdorff density lemma, Gehring's lemma and harmonic maps. The library has none of these. The counterexamples are explicit computations. The two harmonic-map theorems are stated without proof.

## Main gaps

1. **Systems.** The library and TauCeti treat scalar equations. Caccioppoli, constant-coefficient decay, `H²` regularity and Schauder are all needed for `N > 1`.
2. **Morrey and Campanato spaces, and Campanato's theorem.** No definitions exist. Everything in Chapters 3 and 6 rests on them.
3. **BMO and the L^2–BMO route to L^p.** BMO, John–Nirenberg, the sharp maximal function, Fefferman–Stein and Stampacchia interpolation are all missing. The library's `L^p` theory goes through Calderón–Zygmund kernels instead.
4. **De Giorgi classes for general `m`.** TauCeti has the linear case `m = 2` through the equation, not through the class.
5. **Reverse Hölder inequalities.** Gehring's lemma and its Giaquinta–Modica form are missing.
6. **Boundary regularity on half-balls.** Propositions 2.2 and 3.2 and everything built on them are missing, as the elliptic regularity interface also notes.
7. **Semicontinuity in `W^{1,m}` and quasiconvexity.** These are missing.

## Findings

Each item below is a misprint or an error found while reading. None was corrected in the CSV. Where a description depends on the reading, it describes what the source states.

### Misprints

| No. | Item | Place (PDF / printed) | Printed | Meant | How checked |
|---|---|---|---|---|---|
| 1 | Remark after Theorem 1.3, part 2 | 18 / 12 | "the same argument as on p. 13" | the Remark that opens Section 1.2, printed p. 9 (PDF 15), which in turn uses the proof of Theorem 1.1 | Read both pages. Printed p. 13 is the determinant example and the end of the chapter |
| 2 | Remark after Theorem 2.1 | 25 / 19 | "Gårding's inequality (Theorem ??)" | the unnumbered Gårding theorem, printed p. 7 (PDF 13) | Broken cross-reference, visible in the text |
| 3 | Proof of Theorem 3.2 | 35 / 29 | "(Proposition ??)" after the bound of `∫|w|²` by `cR²∫|Dw|²` | the Poincaré inequality for `H^{1,2}_0`, printed p. 2 (PDF 8) | Broken cross-reference; the inequality cited is that one |
| 4 | Remark (Linearization), Section 2.2 | 29 / 23 | `Du ∈ L^∞_loc` "holds for n = 1, 2" | `n = 1` only | In two dimensions `H^{2,2}_loc` gives `Du ∈ H^1_loc`, which is not in `L^∞`: `x₁ log log(e/|x|)` is in `H^{2,2}` of the unit disc and its gradient is unbounded |
| 5 | Example 6.1 | 64 / 58 | `u` is unbounded "since γ > 0" | since `γ > 1` | `|u(x)| = |x|^{1-γ}`, which is bounded when `0 < γ ≤ 1`. The printed `γ` exceeds 1 for every `n ≥ 3`: it is about 1.136 at `n = 3`, and both of its factors increase with `n`. Checked on the page image |
| 6 | Theorem 6.5 | 69 / 63 | hypothesis `n ≥ 3`, then "empty when n = 2" | the statement for `n ≥ 2` | The conclusion refers to a case the hypothesis excludes |
| 7 | Bibliography [19] and [20] | 72 / 66 | two identical Giaquinta–Giusti entries | two different papers. Which second paper is meant cannot be told from the text | Compared the entries |
| 8 | Definition 5.2 | 58 / 52 | "Afunction" | "A function" | Typesetting |

### Errors

1. **Lemma 5.4 (Krylov–Safonov), PDF 57 / printed 51, is false as printed.** Take `δ ∈ [2^{-n}, 1)` and let `E` be one first-generation dyadic subcube of `Q₀`. Then `|E| = 2^{-n}|Q₀| ≤ δ|Q₀|`. The dyadic cubes in which `E` has density above `δ` are exactly the dyadic subcubes of `E`: `Q₀` has density `2^{-n} ≤ δ` and the other first-generation cubes have density 0. So the enlarged set is `E`, and `|E| < |E|/δ`. The proof uses `|E ∩ Q_k| ≤ δ|Q_k|` on the selected cubes, which have density above `δ`, so the inequality is reversed. The standard lemma takes the union of the parent cubes of the cubes with density above `δ`. Those parents have density at most `δ`, and that union does have measure at least `|E|/δ`. Theorem 5.3 depends on this lemma, but only through the proof outline.
2. **Proof of Proposition 3.2, PDF 37 / printed 31.** It claims that the mean of each tangential derivative `D_s v` over the half-ball vanishes "by symmetry". It does not in general: the integral equals a boundary integral over the curved part of the boundary. The next step bounds `∫_{B_ρ^+} |D(v-ℓ)|²` by `cρ^{n+2}`, which does not follow from (3.10). The statement (3.11) is the standard one, and the proof needs repair: use a Poincaré inequality for the tangential derivatives, which vanish on the flat part, and subtract the mean of `D_n v` over `B_ρ^+`. Checked on the page image.
3. **Theorem 2.4, PDF 28–29 / printed 22–23, is not proved as stated.** The proof handles only the case of bounded `∂A/∂u` and `∂A/∂x`. For the growth (2.13) it stops with an editorial note left in the text ("Wait: …") and points to Chapter 6. A formal statement should take the bounded case, or the proof must be supplied.
4. **The sharp maximal function, PDF 45 / printed 39.** The text states `f# ≤ 2Mf` with `M` the centred ball maximal function (4.2). A cube average is controlled by a ball average only up to a dimensional factor. With the ball centred at `x` of radius the cube's diameter, the bound is `f# ≤ 2ω_n n^{n/2} Mf`. Only constants change.

### Imprecise statements and gaps in proofs

- **Lemma 4.3 (PDF 47).** The global Campanato bound on `B_R` appeals to Proposition 3.2. That proposition is for a flat boundary, and `∂B_R` is curved.
- **Theorem 5.2, Step 3 (PDF 56).** The BMO bound for `log u` is claimed for every ball `B_r ⊂ B_3`. The test uses `B_{2r} ⊂ B_4`, which fails for large `r`.
- **Theorem 6.1 (PDF 65).** The proof uses Theorems 6.2 and 6.3, which come later, and it contains an editorial aside ("Actually, …"). A formalization must prove Gehring's lemma first.
- **Remark after Theorem 1.3, part 3 (PDF 18).** It calls the question of whether rank-one convexity implies quasiconvexity open. Šverák answered it negatively in 1992 for target dimension at least 3. The annotated edition did not update this.
- **Statements without proof.** Theorems 1.2, 1.3, 3.3, 4.5, 4.6, 6.4 and 6.5 are not proved, and Rellich's theorem is cited. Theorems 2.3 and 3.5 are argued only in the paragraph before them. Theorems 4.4, 5.3 and 6.2 and Proposition 4.2 have only a sketch or outline.

## Suggested order of formalization

1. **Real-variable lemmas:** fast geometric convergence (5-03), hole filling (5-14) and the Hausdorff density lemma (6-05). They are short and have no dependencies. The iteration lemma (3-06) is already done.
2. **Function spaces:** Morrey and Campanato spaces (3-01, 3-02) and Campanato's theorem (3-03). Then BMO, a Calderón–Zygmund decomposition on a cube adapted from TauCeti (4-04), John–Nirenberg (4-05) and the Campanato–BMO identification (4-06).
3. **Linear systems:** Caccioppoli (2-01), difference quotients on open sets (2-03), interior `H²` and `H^k` (2-04, 2-06), constant-coefficient decay for systems (3-05) and Gårding for systems (1-14). Extend the scalar TauCeti results where they exist.
4. **Interior estimates:** Schauder in divergence form (3-07). Then Fefferman–Stein (4-07), Stampacchia interpolation (4-08), Lemma 4.3 (4-09) and interior `L^p` (4-10).
5. **Scalar theory for general `m`:** De Giorgi classes and their theorems (5-01 to 5-07), Krylov–Safonov in the corrected form (5-10), DiBenedetto–Trudinger (5-11), then quasiminima and Theorem 5.5 (5-12 to 5-16).
6. **Systems beyond regularity:** Gehring (6-06), then partial regularity (6-04, 6-07, 3-12). The counterexamples (6-01, 6-02) are self-contained computations and can be done at any time.
7. **Boundary results last:** 2-07, 2-08, 3-08 (with its proof repaired), 3-09, 3-11, 4-11 and 4-13. They need flattening and traces on half-balls.
8. **Chapter 1's own material**, semicontinuity in `W^{1,m}` (1-17) and quasiconvexity (1-19 to 1-24), is independent of the rest and can go in parallel.

The five most valuable targets are Campanato's theorem with its spaces, John–Nirenberg with Stampacchia interpolation, De Giorgi classes for general `m`, Gehring's lemma, and interior Schauder estimates for systems in divergence form. Each fills a gap the library has, and each is used outside this book.
