# Fidelity comparison: Complex-Conjugate

Auditor: codex. Date: 2026-11-28.

## Source premises recorded before note body and Lean

Source: literature/books/foundations/Brezis2011.pdf, section 11.4, printed pp. 361–363, especially the displayed definition on p. 363; section 1.4, p. 11, supplies the real convention. E is a complex normed vector space; f ranges over the continuous complex-linear dual. For phi:E -> (-infinity,+infinity], its conjugate at f is sup over every x in E of Re(f(x))-phi(x). No convexity or lower semicontinuity is needed to form the expression. Such hypotheses are added for biconjugacy. The real-part correspondence identifies this with conjugacy on the underlying real space. The source excludes negative-infinity values of phi.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| E : Type* | source | Complex normed vector space. |
| [NormedAddCommGroup E] | typing | Normed additive structure of E. |
| [NormedSpace ℂ E] | source | Complex scalar structure. |
| φ : E → EReal | ruled | plan.md section 14 functional-analysis setting; extension to improper extended-real data is justified below and explicitly described in the note. |
| f : StrongDual ℂ E | source | Continuous complex-linear functional, not a conjugate-linear pairing. |
| x : E under iSup | source | Supremum over the entire primal space. |

## Comparison and checks

Source → note → Lean: the formula in `lean/AnalysisBase/Spec/FunctionalAnalysis/ComplexConjugate.lean` is exactly the supremum of `(f x).re - φ x` in EReal. The checked p. 363 explicitly uses the real part. This is a convex conjugate, not complex conjugation. The note correctly distinguishes its unrestricted definition from the properness assumptions in a biconjugacy theorem. The source puts properness explicitly in Proposition 11.25, and the earlier real conjugate discussion also assumes proper input.

Definition verdicts: body PASS; carrier PASS; representative independence PASS (pointwise functions, not measure classes); characterization PASS on the source domain and for the standard extended-real extension; arbitrary-choice check PASS. No representative or maximizer is selected.

Generalization proof sketch under plan.md section 14: every f(x) is a finite complex number, so its real part is a finite real. Consequently subtraction from φ(x) never involves infinity minus infinity. Finite minus +∞ is -∞; finite minus -∞ is +∞. The complete extended-real order gives a unique supremum over the nonempty vector space E. Thus φ≡+∞ yields φ*≡-∞, while any -∞ value forces φ*≡+∞. These are meaningful improper conjugates, not junk real-valued suprema. For source inputs all terms are the source terms. No completeness of E is used. On the proper example φ(x)=norm(x)^2, the value at f=0 is zero. No integration, derivatives, division, strong compactness, L∞ dual representation or arbitrary Classical.choose appears.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: no warning for this note or its named declarations, including no no-argument `Prop` warning. The command reported two unrelated stale built book editions, five unrelated open-task warnings and an aggregate upstream-note backlog. This is a source/statement audit, not a fresh build or proof receipt. No challenge was assigned. No other auditor's comparison or audit fixture was read.

Verdict: PASS — the real-part pairing is correct, with a harmless explicitly disclosed extension to all EReal-valued functions.
