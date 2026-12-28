# Fidelity comparison: Lp-Norm-Distribution-Function

Auditor: codex (OpenAI). Date: 2026-12-02.

## Source reconstruction, recorded before reading the note or Lean

Only citation metadata was inspected before this section was written. No previous comparison was read. Source: `literature/books/foundations/Folland1999.pdf`, second edition (1999), checked against its companion text and rendered pages. The bibliography key `FollandRealAnalysis` agrees with the book.

Proposition 6.24, printed p. 198 (PDF page 211), is unlettered, not part (b). Section 6.4, printed p. 197, assumes an arbitrary measure space (X,M,mu) and a measurable scalar function f; lambda_f(alpha)=mu{x:|f(x)|>alpha} for alpha>0. No sigma-finiteness, finite measure, or L^p membership is assumed. The chapter's scalar L^p convention allows complex values and a.e. equivalence.

For every real 0<p<infinity and every such f, integral_X |f|^p dmu = p integral_0^infinity alpha^(p-1) lambda_f(alpha) dalpha. Both sides are nonnegative extended integrals and may be infinite. The proof explicitly treats an infinite distribution value and then uses simple approximation and monotone convergence. There are no existential constants or witnesses; neither finiteness of the integrals nor differentiation of lambda_f is a premise.


## Binder and hypothesis classification

There is no project-defined structure or bundle in the statement closure. The target uses Mathlib's norm and measure types directly.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe of the domain type. |
| Universe `u_2` | typing | Universe of the target type. |
| `α : Type u_1` | source | Underlying set of the source measure space. |
| `F : Type u_2` | ruled | `plan.md` section 14, Target spaces: normed targets where only norm estimates are used; proof below. |
| `[MeasurableSpace α]` | source | Source sigma-algebra. |
| `μ : Measure α` | source | Arbitrary source measure, without finiteness assumptions. |
| `[NormedAddCommGroup F]` | ruled | `plan.md` section 14, Target spaces; reduction to the scalar norm proves the claimed generality. |
| `p : ℝ` | source | Finite real exponent. |
| `hp : 0 < p` | source | Exactly the source exponent range. |
| `f : α → F` | ruled | `plan.md` section 14, norm-valued extension of the scalar estimate. |
| `hf : AEStronglyMeasurable f μ` | ruled | `plan.md` section 14, Target spaces; usual strong measurability for normed-target L^p, allowing a.e. representatives. |
| `t : ℝ` in the lower integral | source | Distribution threshold, integrated against Lebesgue measure. |
| `t ∈ Ioi 0` in the restricted integration domain | source | Integral over (0,infinity). |
| `x : α` in the level set | source | Variable of the distribution set. |

## Source against note, and note against Lean

The note and `lean/AnalysisBase/Lp/Marcinkiewicz.lean:119` agree exactly about all hypotheses and the formula. The exported production and challenge statements and universes coincide. In particular, there is no hidden `SFinite μ`, no integrability hypothesis on f, and no requirement that its distribution function be finite. Folland's Proposition 6.24 is on p. 198, but has no part (b). The note's phrase “Exact match ... for any normed group” is too strong bibliographically: the source states the scalar formula, while the permitted normed-group extension is proved by the reduction below. The actual formula preserves all scalar cases, including infinite integrals.

## Independent proof of the generalized setting

Let g(x)=‖f(x)‖. A.e. strong measurability gives an a.e. measurable nonnegative real g; choose a measurable representative only in this argument. For a measurable nonnegative simple s, write s as a finite sum on disjoint level sets E_i. The identity follows by integrating p t^(p−1) from 0 to each value a_i: both sides equal the sum of a_i^p μ(E_i). This remains valid when some μ(E_i) is infinite. Choose simple s_n increasing to g; their strict superlevel sets increase to those of g. Monotone convergence on both spaces gives the formula without any sigma-finiteness. A.e. modification does not change either side. Finally, by definition `eLpNorm f (ofReal p) μ = (∫⁻ ‖f‖ₑ^p)^(1/p)`, and positive real powers cancel even at 0 and infinity.

This proof uses neither addition nor completeness of F beyond its ordinary norm and measurability. Its uses include R^k-valued gradients and the Lorentz norm estimate in `lean/AnalysisBase/Lp/Lorentz.lean`, which calls this theorem. The normed-target setting thus satisfies section 14's usefulness and readability requirements, not just formal typechecking.

## Definitions, junk values, and quantifiers

Body of the norm/distribution expression: PASS. Carrier: PASS; both sides are in [0,infinity], matching the nonnegative integral in the source. Representative independence: PASS; a.e. equal f give a.e. equal norms and distribution sets differing by null sets for every t. Characterization: PASS; the formula is the actual layer-cake identity, not an axiomatically supplied predicate. Arbitrary choice: PASS; the target itself contains no choice or fallback value.

For t>0, `t^(p−1)` is positive and finite even when 0<p<1, so `ofReal` does not clamp away a negative quantity. Zero is excluded from the integration interval. `ofReal p` is positive and finite, so the zero-exponent and infinity-exponent branches of `eLpNorm` do not occur. The outer power is by p, not 1/p. Both sides use extended values rather than a Bochner integral that could vanish on a nonintegrable function. The eLpNorm measurability fallback (infinity for a non-a.e.-strongly-measurable input in the current Mathlib) is disabled by hf. There are no constants or witnesses whose dependence needs to be controlled.

## Non-vacuity, endpoints, readability, and traps

On [0,1] with Lebesgue measure, f=1 gives both sides equal to 1 for every p>0. On R with Lebesgue measure, f=1 gives infinity on both sides: for 0<t<1 the distribution value is infinite, so the identity genuinely retains divergent cases. The zero input gives 0. An arbitrary measure with infinite total mass is allowed.

Infinity is not an endpoint of this real-power moment identity: substituting p=infinity does not define either the factor p or t^(p−1). The L^infinity essential supremum is a different formula, not a lost case of this equality. No compact-support, scalar-duality, or weak-compactness claim occurs. No Banach-valued integral is taken; applying the scalar argument to the norm requires no completeness.

## Mechanical warnings and verification limits

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` was attempted without `--write`. Its current-export check completed, but it then failed before producing coherence findings because the sandbox cannot open `~/WorkLocal/lean4mfg/memory.lock`. No complete coherence pass is claimed. No build, audit recording, approval, review command, or git-writing command was run.

As a limited read-only substitute, the five relevant records were streamed from the existing production and challenge exports without loading the full export into memory. For this declaration the local closure contains only the target theorem, with no project-defined non-theorem entry. Running the actual `coherence.disguised_theorems` function on these selected records returned no warnings, for both production and challenge. Thus there is no argument-free Prop hypothesis or hidden project bundle to resolve. The existing exported elaborated statement and universe parameters match the challenge exactly. These checks are not a fresh kernel replay.

The per-target upstream-note check identifies the following documentation-backlog entries: `Real`, `Set.Ioi`, `MeasureTheory.Measure`, `ENNReal.ofReal`, `MeasureTheory.Measure.restrict`, `ENNReal`, `MeasureTheory.AEStronglyMeasurable`, `MeasureTheory.lintegral`, `MeasureTheory.eLpNorm`, `Set`. These are upstream primitives, not extra assumed propositions; their relevant semantics are addressed above. They do not supply a mathematical counterexample or a target-specific disguised-theorem warning. The note has no task field, so the unclosed-task warning rule has no task to flag for it.

Verdict: PASS

The formula is faithful, includes the divergent cases, and has no excess hypothesis. The normed-target extension is permitted by plan.md section 14 and proved independently above. The citation should say Proposition 6.24 without `(b)`.
