# Fidelity comparison: Lasry-Lions-Momentum-Gradient-Monotone

Auditor: codex. Date: 2026-11-24.

## Premises first

Source reconstruction (written before opening note body or Lean): `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, H(a), Assumption `onH.monotone`, and Remark `rmk:cxty` (lines 379–444) assume a measurable real Hamiltonian H(x,p,m), defined at positive m, with H and its actual p-gradient continuous in (p,m) for almost every x. Outside one exceptional null set, every two positive-density momentum/density pairs satisfy the nonnegative Lasry–Lions pairing. Setting m1=m2=m>0 and dividing by m gives, for every p1,p2, (DpH(x,p1,m)-DpH(x,p2,m)) dot (p1-p2)>=0. The source expresses the ensuing convexity in p. Gomes–Ucer `main.tex`, Assumption `onH.monotone` and Remark `rmk:cxty` (lines 539–560), explicitly state gradient monotonicity for every m>0; H is defined at zero, where convexity follows separately by continuity. Quantifiers: almost every location, every strictly positive m, every momentum pair. No constant or witness is chosen. Both bibliography keys resolve to the inspected local files.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | The sources use a finite spatial/momentum dimension; zero dimension introduces only a harmless empty sum. |
| `H : ℝ^d → ℝ^d → ℝ → ℝ` | ruled | `plan.md` section 14 permits concrete Euclidean algebra; extension to nonpositive density is never evaluated, and the pointwise slice proof below does not use spatial geometry. |
| `DpH : ℝ^d → ℝ^d → ℝ → ℝ^d` as a supplied vector field | ruled | `plan.md` section 14, justified by the algebraic proof below: the conclusion about this field needs no derivative identity; the note discloses that omission. |
| `hLL : IsLasryLionsMonotone H DpH` | excess | This package requires the source inequality at **every** x, while the sources require it only almost everywhere; the note does not disclose this restriction relative to its sources. |
| `x : ℝ^d` in the conclusion | excess | The unconditional all-point quantifier is paired with the stronger all-point hypothesis, instead of the source's common full-measure set. |
| `p₁ : ℝ^d` | source | First universally quantified momentum. |
| `p₂ : ℝ^d` | source | Second universally quantified momentum. |
| `m : ℝ` | source | Fixed density at which the momentum map is compared. |
| `hm : 0 < m` | source | The source explicitly uses strict positivity before cancellation. |
| `IsLasryLionsMonotone`: bound location variable `x' : ℝ^d` | excess | The body uses `∀ x'`, not an almost-everywhere quantifier or a specified good point. |
| `IsLasryLionsMonotone`: bound momentum variable `p₁' : ℝ^d` | source | All first momenta on the common good set. |
| `IsLasryLionsMonotone`: bound momentum variable `p₂' : ℝ^d` | source | All second momenta on the common good set. |
| `IsLasryLionsMonotone`: bound density variable `m₁' : ℝ` | source | All first positive densities. |
| `IsLasryLionsMonotone`: bound density variable `m₂' : ℝ` | source | All second positive densities. |
| `IsLasryLionsMonotone`: premise `0 < m₁'` | source | Ferreira–Gomes–Üçer's domain. |
| `IsLasryLionsMonotone`: premise `0 < m₂'` | source | Ferreira–Gomes–Üçer's domain. |
| `IsLasryLionsMonotone`: nonnegative coupled pairing | source | Exactly the displayed `(hmon)` inequality, with Euclidean dot product written as a finite sum. |

The predicate is defined in `lean/MFG/Spec/Uniqueness/Basic.lean:36`; it is a universal proposition, not a structure with any additional hidden field. Its full body is expanded above.

## Source against note; note against Lean

The note's mathematical Statement agrees with the actual declaration in `lean/MFG/Uniqueness/LasryLionsMonotone.lean`, including the positive-density restriction and the explicitly supplied vector field. There is no challenge for this declaration. However, the sources state their structural hypothesis and consequences **almost everywhere in location**: at a common full-measure set of x for the stationary paper, and of (t,x) for the time-dependent paper. The formal predicate is pointwise at every x. Thus the theorem is a true restricted pointwise case, but its Fidelity section omits the restriction and does not say that it covers less than the cited theorem. `plan.md` section 7's restricted-statement ruling requires that disclosure. The note's statement alone cannot establish that every source-admissible Hamiltonian satisfies the Lean hypothesis.

The source Ferreira–Gomes–Üçer uses positive densities, so omitting zero is not a loss relative to that source. Gomes–Üçer also covers zero under additional continuity/extension conventions; the present result makes no such endpoint claim. Both notes correctly disclose that `DpH` need not be the gradient of H. The vector-field extension is algebraically valid and is checked below; it does not repair the spatial quantifier discrepancy. The paragraph saying the predicate lives outside `Spec/` is stale: `Basic.lean` now defines it in `MFG.Spec.Uniqueness.Basic`, as logged in `docs/SPEC_CHANGES.md`. That relocation is not a ruling authorizing an almost-everywhere-to-everywhere change.

## Independent proof and counterexample to premise fidelity

At a point where the LL inequality holds, set m1=m2=m>0. The Hamiltonian term vanishes and the remaining sum is m times (DpH(x,p1,m)-DpH(x,p2,m)) dot (p1-p2). Cancellation of the positive factor gives the exact conclusion. The proof does not use that the vector field is a derivative, so the note's stated field generalization is valid. It proves field monotonicity, not convexity of an unrelated H.

Concrete counterexample to the source-to-formal-premise transfer: on the one-dimensional torus put H(x,p,m)=0 for x≠0 and H(0,p,m)=-p². Take its genuine momentum gradient DpH=0 off x=0 and DpH(0,p,m)=-2p. Both maps are measurable and their (p,m)-slices are continuous. Off the null singleton the LL inequality is 0>=0 for all pairs, meeting the cited source's hypotheses. At x=0, m=1, p1=1, p2=0, the momentum-monotonicity expression equals -2; consequently the pointwise LL hypothesis and claimed all-point conclusion fail at that exceptional point. The actual Lean implication is nevertheless true because it assumes LL there too. The counterexample witnesses the omitted source restriction, not a contradiction in Lean.

## Definitions, dependence, and adversarial checks

No existential constant, extremizer, or arbitrary witness occurs; the output depends only on the universally given data. The proof uses only scalar arithmetic and finite Euclidean sums. H=0 and DpH=0 satisfy the hypotheses in every dimension. The zero-dimensional case is legitimate. No `fderiv`, totalized integral, quotient representative, `Classical.choose`, or division by an unchecked zero occurs. Strict positivity in the momentum theorem and the equality branch in the density theorem exclude cancellation errors.

For the project predicate: **body PASS** as an algebraic pointwise coupled inequality; **carrier PASS** as a concrete Euclidean real pair with positive densities; **representative independence PASS** because all functions are pointwise; **source characterization FAIL** because the predicate is all-point rather than the source's almost-everywhere condition and does not include the source's derivative identification; **arbitrary-choice independence PASS** because there is no chosen value or fallback. The note explicitly accounts for the derivative-identification omission, but not the location quantifier. The theorem is readable and is the actual announced slice result; it is not a uniqueness theorem. None of the compact-support, L-infinity duality, vector-valued target-space, or L1 weak-compactness traps occurs.

## Mechanical warnings

The read-only `mfg.py coherence` run reported no warning for this statement and no nullary-Prop warning in its closure. It exited nonzero for stale global generated book/status outputs, not this statement. No build or kernel replay was performed by this audit.

Verdict: FAIL

The displayed Lean implication is mathematically sound and agrees with the note, but the source comparison fails the required disclosure of a restricted all-point case. The counterexample above shows exactly why the source's premises do not provide the formal hypothesis. An explicit pointwise/project-lemma presentation, or an almost-everywhere formulation matching the source, is needed before a passing source-fidelity audit.
