# Fidelity comparison: Lasry-Lions-Antitone-In-Density

Auditor: codex.

## Premises reconstructed before Lean

Read literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, a:regularityH, onH.monotone and rmk:cxty (Remark 2.2); also literature/papers/GomesUcer2026/main.tex, onH.monotone and rmk:cxty (Remark 2.1). For almost every location x (respectively (t,x)), for every p1,p2 and positive densities m1,m2 (nonnegative in the time-dependent source), the pairing (-H1+H2)(m1-m2)+(m1 DpH1-m2 DpH2).(p1-p2) is nonnegative. H and its actual momentum gradient have the stated measurability and continuity; zero-density extensions require the conventions described separately. Setting p1=p2 proves H is nonincreasing in density at every good location. This is an a.e. location conclusion, not automatically an all-point conclusion.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d: natural dimension | ruled (plan.md section 14, The setting) |
| H: real scalar field | ruled (plan.md section 14, The setting) |
| DpH: independent Euclidean vector field | ruled (plan.md section 14, The setting) |
| hLL: IsLasryLionsMonotone H DpH at every location | ruled (plan.md section 7, Restricted statements and project lemmas) |
| x: arbitrary Euclidean location | ruled (plan.md section 14, The setting) |
| p: arbitrary momentum | source |
| m₁: real density | source |
| m₂: real density | source |
| hm₁: m₁ > 0 | source |
| hm₂: m₂ > 0 | source |
| hle: m₁ ≤ m₂ | source |
| hLL expanded: every x | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hLL expanded: every p₁ | source |
| hLL expanded: every p₂ | source |
| hLL expanded: every m₁ | source |
| hLL expanded: every m₂ | source |
| hLL expanded: 0 < m₁ | source |
| hLL expanded: 0 < m₂ | source |
| hLL expanded: nonnegative joint difference pairing | source |

Verdict: PASS

The note states the all-point positive-density slice explicitly and its Fidelity section explains the sources' a.e. location quantifier. It does not purport to establish the a.e. theorem for all its source inputs. This restriction is permitted by plan.md section 7. The spatial location is merely a parameter in the algebra, so moving from a torus good point to Euclidean coordinates, or fixing a good spacetime point, does not require measure theory. Dropping continuity and the actual-gradient relation is valid for the exact algebraic conclusion, as the following independent proof shows.

Set both momenta equal to p in hLL. The vector term vanishes. If m₁=m₂ the conclusion is equality; otherwise m₁-m₂<0 forces H(x,p,m₂)-H(x,p,m₁)≤0. Nothing is divided by zero. Excluding density zero is necessary for the given predicate: H(p,m)=-m for m>0 and H(p,0)=-100, DpH=0, meets hLL but is not nonincreasing on [0,infinity). The sources obtain any zero-density endpoint with additional extension conventions or continuity, absent here.

The note agrees with `lean/MFG/Uniqueness/LasryLionsMonotone.lean` (line 66 for the momentum result, line 45 for the density result); no challenge is attached, as requested. `Spec/Uniqueness/Basic.lean` defines hLL directly by the universally quantified displayed sum, not by a bundle carrying either desired conclusion. Definitions: body PASS (joint pairing has the correct signs and weights); carrier PASS (finite real Euclidean coordinates); representative independence PASS (ordinary pointwise functions); characterization PASS for the explicitly pointwise positive-density algebraic condition, not the source's full regularity assumption; arbitrary-choice dependence PASS (no choose, quotient selection or default values). The predicate has arguments and is not an argument-free Prop.

The source-to-note scope difference is real: H(x,p,m)=-m except H(0,p,m)=m with DpH=0 satisfies the source condition a.e. but fails the all-point premise. This is evidence for the disclosed restriction, not a counterexample to the theorem. For momentum the analogous exceptional-point failure is H=0, DpH=0 off x=0 and DpH(0,p,m)=-p. Neither example is admitted by hLL.

Nonvacuity: H=DpH=0 satisfies the premise for every dimension and every positive density; the positive-density binders can be instantiated with 1. All conclusions are universal inequalities, with no hidden witnesses or constants. Finite sums in dimension zero have their usual empty-sum meaning. No integral, fderiv, L∞ duality, compact support or L1 compactness issue occurs. The exact positive-density assertion is a useful slice lemma, and the note explicitly leaves the source's broader a.e. result uncovered.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without write options. It reported the built book edition out of date, five unrelated open-task warnings (FGU and GPSM notes), and the global count of 421 undocumented upstream declarations. It printed no mechanical warning for this statement and no argument-free Prop warning for its closure. No other system's comparison was read. This is a fidelity audit of the inspected source, note, specification and theorem text, not a fresh kernel replay. No audit record or git write was made.
