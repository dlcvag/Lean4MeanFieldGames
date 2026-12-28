# Fidelity comparison — codex, 2026-11-28

## Premises reconstructed before reading the note statement or Lean

No printed source is listed in citation metadata. Independently, in any real normed space E, any subset S for which every continuous linear functional has bounded image is norm bounded. Apply uniform boundedness to the evaluation maps on the Banach dual E*, then use Hahn–Banach to identify their norms with the norms of points of S. E itself need not be complete. Every functional has its own bound, while the conclusion gives a single bound for S.

## Citation recovered and source reconstruction

Process limitation: the `sources: []` metadata was insufficient to locate the source before opening the note. The source-free proof sketch above was written first; the note then revealed a Friedman citation, so the source reconstruction in this paragraph was performed after that first note reading. This order deviation cannot be undone by rewriting the record. No other system's comparison was consulted.

Checked `literature/books/foundations/Friedman1982.pdf` visually: printed p.159, Theorem 4.10.3 (PDF p.83, right-hand scanned page), and proof on printed p.160 (PDF p.84, left-hand page). The theorem takes an arbitrary family {x_α} in a normed linear space X, assumes for every x*∈X* that sup_α |x*(x_α)| is finite, and concludes sup_α ‖x_α‖ is finite. X is not required to be complete. The proof applies uniform boundedness to the canonical embeddings in X**. The standing normed-space convention includes real and complex spaces: see §4.1, printed pp.126–127 (PDF p.67), which explicitly distinguishes real and complex normed/Banach spaces. The cited key and book details occur in `bibliography/proposed.bib:37`; no key was invented. The empty sources metadata is a discoverability issue, not a different mathematical citation.

## Binder inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| 𝕜 : Type* | typing | Scalar carrier. |
| E : Type* | typing | Space carrier. |
| [RCLike 𝕜] | standing | Real or complex scalars, Friedman §4.1 conventions. |
| [NormedAddCommGroup E] | source | Normed additive structure, without completeness. |
| [NormedSpace 𝕜 E] | source | Normed vector space in the theorem. |
| B : Set E | source | The arbitrary family represented by its range; conversely index B by its subtype. |
| hB : ∀ f, Bornology.IsBounded (f image B) | source | Pointwise boundedness for each continuous linear functional. |
| f : StrongDual 𝕜 E inside hB | source | All continuous linear functionals; the bound may depend on f. |

## Source → note → Lean and independent proof

The source family/set reformulation preserves all content, including uncountable sets; the empty set is bounded. The note correctly drops completeness of E, which the source also does not assume. Production `BanachComplements.lean:99` and the challenge agree exactly with the displayed signature. All typeclasses are upstream; there is no project bundle with hidden hypotheses.

For each x∈B define Jx on E* by evaluation, Jx(f)=f(x). E* is Banach because the scalar field is complete, irrespective of completeness of E. The hypothesis says the family {Jx:x∈B} is pointwise bounded. Uniform boundedness gives a single C bounding all ‖Jx‖. Hahn–Banach gives ‖Jx‖=‖x‖ for either real or complex normed spaces, so the same C bounds B. This also validates the stated generality independently of the source proof. The bound C may depend on E, its norm and B, but not on the selected x∈B; the premise permits a separate bound for each f. The predicate conclusion hides precisely this existential uniform bound, not a uniform bound over all unnormalized functionals.

`Bornology.IsBounded` in the norm bornology means an actual finite norm bound, not a real-valued supremum that defaults to zero when unbounded. `StrongDual` consists of continuous linear functionals; there is no identification of an L∞ dual with L¹. No integral, derivative, choice witness in the statement, or division occurs. For non-vacuity take E=ℝ or ℂ and B its closed unit ball; for a sharp negative test take B={n:n∈ℕ}⊂ℝ, where the identity functional makes the premise fail. Zero-dimensional spaces and the empty B are correctly included. There is no L¹ subsequence assertion or support condition. The theorem fully states the source's norm-boundedness conclusion, not merely bounded scalar images.

Verdict: PASS — mathematically the source, note and Lean/challenge coincide, including incomplete spaces and the pointwise-to-uniform quantifier order. The source-first workflow limitation is explicitly recorded above.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement or its definition closure, including no nullary Prop warning. It exited 1 for unrelated missing notes Box-C1-Face-Trace-Inequality-Top, Box-C1-Poincare-Face-Top, Box-C1-Slice-Holder-Top, and an out-of-date built book. Its five task-status warnings concern FGU/GPSM paper notes, not this statement. Thus this is not a claim that the repository-wide coherence gate passed. This review compares source text, note, actual Lean signature and definitions; no new build or kernel replay was run. No other comparison or audit fixture was read.

