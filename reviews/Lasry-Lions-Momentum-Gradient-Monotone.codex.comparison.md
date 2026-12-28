# Fidelity comparison: Lasry-Lions-Momentum-Gradient-Monotone

Auditor: codex.

## Premises reconstructed before Lean

Read literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, a:regularityH, onH.monotone and rmk:cxty (Remark 2.2), and literature/papers/GomesUcer2026/main.tex, onH.monotone and rmk:cxty (Remark 2.1). For almost every location, the Lasry-Lions pairing is nonnegative for all momenta and positive densities (nonnegative densities in the second source). At each fixed m>0, set m1=m2=m and divide by m to obtain (DpH(p1,m)-DpH(p2,m)).(p1-p2)>=0 for every p1,p2. With DpH the actual gradient this yields convexity of H. At m=0 the cancellation argument gives no conclusion; the second source invokes continuity for that endpoint. The first source assumes H and DpH continuous in (p,m) at good x and H measurable.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d: natural dimension | ruled (plan.md section 14, The setting) |
| H: real scalar field | ruled (plan.md section 14, The setting) |
| DpH: independent Euclidean vector field | ruled (plan.md section 14, The setting) |
| hLL: IsLasryLionsMonotone H DpH at every location | ruled (plan.md section 7, Restricted statements and project lemmas) |
| x: arbitrary Euclidean location | ruled (plan.md section 14, The setting) |
| p₁: arbitrary momentum | source |
| p₂: arbitrary momentum | source |
| m: real density | source |
| hm: m > 0 | source |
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

Set both densities equal to m in hLL. The H term vanishes, and the remaining sum is m times the claimed sum. Since m>0 it can be cancelled. At m=0 this argument does not work: H=0 and DpH(p,m)=0 for m>0, but DpH(p,0)=-p, satisfies the positive-density predicate and has a nonmonotone field at zero. Thus excluding zero without a continuity assumption is necessary. No convexity of H is claimed: the field is not assumed to be its derivative.

The note agrees with `lean/MFG/Uniqueness/LasryLionsMonotone.lean` (line 66 for the momentum result, line 45 for the density result); no challenge is attached, as requested. `Spec/Uniqueness/Basic.lean` defines hLL directly by the universally quantified displayed sum, not by a bundle carrying either desired conclusion. Definitions: body PASS (joint pairing has the correct signs and weights); carrier PASS (finite real Euclidean coordinates); representative independence PASS (ordinary pointwise functions); characterization PASS for the explicitly pointwise positive-density algebraic condition, not the source's full regularity assumption; arbitrary-choice dependence PASS (no choose, quotient selection or default values). The predicate has arguments and is not an argument-free Prop.

The source-to-note scope difference is real: H(x,p,m)=-m except H(0,p,m)=m with DpH=0 satisfies the source condition a.e. but fails the all-point premise. This is evidence for the disclosed restriction, not a counterexample to the theorem. For momentum the analogous exceptional-point failure is H=0, DpH=0 off x=0 and DpH(0,p,m)=-p. Neither example is admitted by hLL.

Nonvacuity: H=DpH=0 satisfies the premise for every dimension and every positive density; the positive-density binders can be instantiated with 1. All conclusions are universal inequalities, with no hidden witnesses or constants. Finite sums in dimension zero have their usual empty-sum meaning. No integral, fderiv, L∞ duality, compact support or L1 compactness issue occurs. The exact positive-density assertion is a useful slice lemma, and the note explicitly leaves the source's broader a.e. result uncovered.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without write options. It reported the built book edition out of date, five unrelated open-task warnings (FGU and GPSM notes), and the global count of 421 undocumented upstream declarations. It printed no mechanical warning for this statement and no argument-free Prop warning for its closure. No other system's comparison was read. This is a fidelity audit of the inspected source, note, specification and theorem text, not a fresh kernel replay. No audit record or git write was made.
