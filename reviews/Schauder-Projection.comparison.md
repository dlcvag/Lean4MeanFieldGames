# Fidelity comparison: Schauder-Projection

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Evans2010.pdf, §9.2.2, p. 538, proof Step 1.

For each ε>0 and nonempty compact convex K in a real Banach space, choose finitely many centers in K forming an ε-net; there is a continuous Pε:K→conv(centers) with norm error <ε everywhere on K. Convexity is used only to include this hull in K, not to construct the approximation. Both centers and map may depend on K and ε.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels on the carrier types | typing | Universe polymorphism adds no mathematical hypothesis. |
| X : Type* | standing | Ambient space, universally quantified. |
| [NormedAddCommGroup X] | standing | Normed additive vector-space structure. |
| [NormedSpace ℝ X] | standing | Real/complex scalar structure and, where stated, Hilbert inner product. |
| Ambient X need not be complete | ruled | plan.md section 14; finite-net proof below requires no ambient completeness. |
| K : Set X without convexity | ruled | plan.md section 14; own construction below works for any compact K and serves the same fixed-point approximation use. |
| hK_ne : K.Nonempty | standing | Needed to choose centers as in source Step 1. |
| hK_compact : IsCompact K | source | Explicit source data or assumption. |
| ε : ℝ | source | Explicit source data or assumption. |
| hε : 0<ε | source | Explicit source data or assumption. |
| s : Finset X, existential conclusion | source | Finite set of covering centers. |
| P : X → X, existential conclusion | typing | Arbitrary extension of the approximation on K. |
| u∈K, universally quantified in the error bound | source | Explicit source data or assumption. |

## Comparison and adversarial checks

Source → note: this is explicitly Step 1 of Evans’s proof, not a claim to prove the fixed-point conclusion itself. The source uses convexity of K only to put conv(s) inside K; the note correctly promises an image in conv(s), not in K. It therefore legitimately removes convexity. It also removes ambient completeness. The source prints ≤ε for the error estimate, but running the construction at ε/2 gives the advertised strict <ε with no loss.

Note → Lean: implementation line 886 and challenge line 18 agree, including finiteness (`Finset`), nonemptiness of s, s⊆K, continuity on K, the convex-hull image, and the pointwise strict error. No affine independence of centers, retraction identity, or global continuity is claimed.

Own proof sketch for §14: a finite ε/2-net with centers y_j in K exists by compactness. Put w_j(u)=max(ε/2−||u−y_j||,0); their sum is positive on K. Their normalized weighted average is continuous there, lies in conv(s), and has error at most ε/2<ε since positive weights have centers within ε/2. The formula can be assigned any value outside its positive-denominator region: only its behavior on K is specified. Thus no division-by-zero result is used and neither convexity nor completeness of X is required. This generality directly supports the fixed-point argument.

The finite set and P may depend on K and ε; no bound on the cardinality depending only on dimension is asserted or in the source. K={0}, P=0, s={0} is a witness. No project-specific structures or a.e. representatives occur; the other listed traps are absent.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.

