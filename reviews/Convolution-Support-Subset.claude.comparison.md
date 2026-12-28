# Audit of Convolution-Support-Subset (claude, claude-audit-4)

Fingerprint: 84c42c212f0c4812aa5e9f32967a25cb26687d337b69e03fdf433c032b339d26

## Premises first (written before opening the Lean or the challenge)

The note says no source prints this result: it is a project lemma (tag `project-lemma`), with Brezis (2011), Prop. 4.18, p. 106, as the neighbouring statement for L^p classes and essential supports, which is a different note. So the premises are reconstructed from the note's own Statement and standard analysis, and checked against the literature only as to what Brezis 4.18 says (f in L^1(R^N), g in L^p, 1 <= p <= infinity, supp(f*g) contained in closure(supp f + supp g), where supp means essential support).

Premises of the claim as the note states it:
- d a natural number; 1 <= p <= infinity; f : R^d -> R integrable; g : R^d -> R in L^p; both as functions, not classes.
- (f*g)(x) = int f(y) g(x-y) dy where the integrand is integrable, and 0 elsewhere (convention stated in the Statement).
- support = nonzero set, tsupport = its closure.
- Conclusions: (1) support(f*g) is in support f + support g; (2) tsupport(f*g) is in closure(tsupport f + tsupport g); (3) if f has compact support, tsupport(f*g) is in tsupport f + tsupport g; (4) if f and g have compact support, f*g has compact support.

Proof sketch (own). (1) If x is not in support f + support g, then for every y, f(y) = 0 or g(x-y) = 0, so the integrand is identically 0, hence integrable with integral 0 (and in any case 0 by the convention): (f*g)(x) = 0. (2) support f + support g is in tsupport f + tsupport g; take closures. (3) tsupport f is compact and tsupport g is closed, so their sum is closed; so (2)'s closure is redundant. (4) By (3), tsupport(f*g) is a closed subset of the sum of two compact sets, which is compact. The claims hold with the stated convention and do not use integrability of f, g, or p. They are true for the given representatives. Note in (3) and (4) tsupport is taken for the representative, as stated.

## Note against source
No printed source, and the note says so plainly, says it is not Prop. 4.18, names the sibling note for the essential-support version, and states the pointwise-representative and zero-where-not-integrable conventions in the Statement itself, so the Statement is read as mathematics without an unstated Lean convention. p = infinity is included, so no endpoint is lost. Nothing restricted or lost relative to the note's own claim.

## Note against Lean
The Lean theorem `AnalysisBase.Lp.convolution_support_subset` has the four conjuncts exactly as in the Statement, with `Function.support`, `tsupport`, `closure (tsupport f + tsupport g)`, and implications for `HasCompactSupport`. The convolution is Mathlib's `f ⋆[lsmul ℝ ℝ, volume] g`, i.e. the Bochner integral of f(y) g(x-y), which is 0 where the integrand is not integrable, exactly the note's convention. The setting EuclideanSpace ℝ (Fin d) with volume is R^d with Lebesgue measure; d = 0 is a point, harmless. The Lean proof uses `support_convolution_subset`, which has no integrability hypothesis, so the unused hypotheses `_hp`, `_hf`, `_hg` only restrict the statement, as the note says. The challenge signature matches the Lean one.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | source | The dimension of R^d as in the note's Statement and Brezis's R^N. |
| p : ℝ≥0∞ | source | The exponent 1 <= p <= infinity. |
| _hp : 1 ≤ p | source | The source range of p; unused by the proof, so it only restricts. |
| f g : EuclideanSpace ℝ (Fin d) → ℝ | source | Real functions on R^d, as in the Statement. |
| _hf : Integrable f volume | source | f in L^1(R^d), as in the Statement and Brezis. |
| _hg : MemLp g p volume | source | g in L^p(R^d), as in the Statement and Brezis. |
| volume on EuclideanSpace ℝ (Fin d) | typing | Lebesgue measure; the integration and membership measure. |
| ContinuousLinearMap.lsmul ℝ ℝ | typing | Real multiplication as the bilinear map, so that Mathlib's convolution is f(y) g(x-y). |
| HasCompactSupport f (conjunct 3 and 4) | source | Compact-support hypotheses of parts (3) and (4) of the Statement. |
| HasCompactSupport g (conjunct 4) | source | Compact-support hypothesis of part (4) of the Statement. |

No `excess` row. No hypothesis is hidden in a structure; no project structure is used.

## Checks
- Vacuity: compactly supported continuous f and g (such as bump functions) satisfy all hypotheses, and all four parts are informative; nothing is vacuous.
- Junk values: the integral's 0 where not integrable is stated in the Statement, and the claim is true under it; the result is about supports, where 0 values are exactly what is excluded. No `fderiv` or division. Convolution is a fixed Mathlib definition, with no `Classical.choose` in the note.
- Definitions: none introduced.
- Theorem constants: none.
- Readability: each hypothesis reads as standard mathematics. The only generality is f, g real-valued and p including infinity, matching Brezis.
- Weak target: this is a project lemma, not standing in for Prop. 4.18, and the note says so; the true Prop. 4.18 (essential supports) is a separate note.
- Known traps: HasCompactSupport is used on f, g themselves, not on a restricted measure; no duality or L^1-weak-compactness issue.
- Mechanical warnings: `mfg.py coherence` printed no warning for this note or theorem.
- Residual remark (not a failure): the Lean and challenge docstrings still cite Prop. 4.18 for this pointwise statement; the note records this and says it will be corrected when the file next changes. The note itself no longer claims the source states it, which was the earlier objection.

Verdict: PASS
