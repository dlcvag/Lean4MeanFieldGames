# Fidelity comparison: Compact-Operator-Weak-To-Norm

Auditor: codex. Date: 2026-11-24.

## Source premises, recorded before reading the note body or Lean

Friedman, local image-only `literature/books/foundations/Friedman1982.pdf`, section 5.1, Definition and Theorem 5.1.1, printed p. 186 (PDF page 97), visually inspected. Universally quantify normed linear spaces X,Y, a bounded linear T:X→Y which maps bounded sets to relatively compact sets, every sequence x_n∈X, and every weak limit x∈X. If every continuous linear functional φ on X has φ(x_n)→φ(x), then ||Tx_n−Tx||→0. The source explicitly assumes only normed spaces here, unlike Theorem 5.1.2 below it, which assumes Y Banach. The proof uses boundedness of weakly convergent sequences, compactness to extract a norm-convergent subsequence, and uniqueness of weak limits. No separability, reflexivity, finite dimension or uniform bound is an extra premise.

The citation metadata alone was used to locate these sources. This source reconstruction was written before opening the note body, solution, or challenge.

## Binder and field inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe levels | typing | Universe polymorphism. |
| 𝕜 : Type* | standing | The scalar field in Friedman chapter 4. |
| X : Type* | source | Domain space. |
| Y : Type* | source | Codomain space. |
| [RCLike 𝕜] | standing | Real or complex scalar convention, verified in Definition 4.1.1, printed p. 123 (PDF page 65). |
| [NormedAddCommGroup X] | source | Normed vector space X. |
| [NormedSpace 𝕜 X] | source | The scalar structure of X. |
| [NormedAddCommGroup Y] | source | Normed vector space Y. |
| [NormedSpace 𝕜 Y] | source | The scalar structure of Y. |
| T : X →L[𝕜] Y | source | Every bounded, everywhere-defined linear operator T. |
| hT : IsCompactOperator T | source | Relative compactness of images of bounded sets. |
| x : ℕ → X | source | Arbitrary sequence. |
| x₀ : X | source | Specified weak limit in the domain space. |
| hweak : ∀ f, Tendsto (f ∘ x) atTop (nhds (f x₀)) | source | Weak convergence, quantified over the full continuous dual. |
| f : StrongDual 𝕜 X (inside hweak) | source | Every continuous linear functional, not a restricted test family. |
| n : ℕ (in the convergence expressions) | typing | Sequence index. |

## Source → note → Lean

The signature in `lean/AnalysisBase/FunctionalAnalysis/CompactComplements.lean:67` matches the challenge at `Challenges/AnalysisBase/FunctionalAnalysis/CompactComplements.lean:20`. It quantifies over every weakly convergent sequence and concludes convergence of the full image sequence to T x₀ in the norm topology on Y. Neither source nor Lean assumes either space complete. The note's prose and the scalar convention match the inspected Friedman pages. `sources: []` is explained by the proposed bibliography entry and does not mask a different source.

Independent proof check: weak convergence implies uniform boundedness of the evaluation maps x_n on the Banach space X*, hence boundedness of ‖x_n‖ via the canonical isometric embedding X→X**. This does not require X Banach. If Tx_n does not tend to Tx₀, select an ε-separated subsequence. Compactness puts it in a compact subset of Y, and a further subsequence converges in norm to y. Every g∈Y* gives g(y)=g(Tx₀) by applying the weak premise to g∘T. Hahn–Banach separates points, so y=Tx₀, contradiction. Compactness, rather than completeness of Y or mere boundedness, supplies the subsequence limit in Y.

## Definition checks and output dependencies

There are no project-specific structures in the target. **Body: PASS:** Mathlib's `IsCompactOperator` is existence of a compact K whose preimage is a neighborhood of zero. For a linear operator between normed spaces this is equivalent to taking every bounded set into a relatively compact set, by rescaling a ball contained in that neighborhood; conversely use the closed unit ball. This is not just weak compactness or total boundedness without a limit in Y. **Carrier/type: PASS:** T is a bounded linear map X→Y, and `StrongDual` is the full continuous scalar dual. **Representative independence: PASS:** neither T nor x is a quotient representative. **Characterization: PASS:** testing every continuous functional is exactly weak convergence. **Choice/junk: PASS:** no arbitrary default is used; subsequences in the proof do not weaken the full-sequence conclusion.

The conclusion has no existential constants or witnesses: its limit is the already specified T x₀. Proof-internal bounds may depend on x and T, which imposes no hidden uniform estimate on the theorem.

## Vacuity, readability and strength

T=0 and any constant sequence satisfy the premises in arbitrary normed spaces. Nontrivial test: on ℓ², x_n=e_n is weakly null, while a compact diagonal operator T(e_n)=e_n/(n+1) sends it to a norm-null sequence. Conversely, identity on infinite-dimensional ℓ² is not compact and would fail this conclusion for e_n, confirming compactness has real content. No unsupported bounded-L¹-to-weak-subsequence principle is used: weak convergence is a premise, and image compactness is norm compactness. No integral, derivative, division or support issue occurs, and full duals avoid the L∞ trap. The result is full sequential weak-to-norm continuity, exactly the source target.

Verdict: PASS

All hypotheses and the full-sequence conclusion agree with the cited theorem and challenge.

## Mechanical warnings and audit scope

The parent ran `python3 tools/mfg.py coherence` without `--write`. It printed no warning specific to this statement and no zero-argument `Prop` warning for it. Its exit status was 1 because generated book/status editions were stale; it also reported three unrelated GPSM task warnings and a global count of 388 undocumented upstream declarations. This is not a claim that the whole coherence gate passed. No build or audit-recording command was run. No other system's comparison or seeded-test answer was read.
