# Fidelity comparison: Lasry-Lions-Antitone-In-Density

Auditor: codex. Date: 2026-11-24.

## Premises first

Source reconstruction (written before opening note body or Lean): `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, assumptions H(a), Assumption `onH.monotone`, and Remark `rmk:cxty` (lines 379–444) fix a real Hamiltonian on the torus times R^d times positive densities. The Hamiltonian is measurable; for almost every x, H and its actual momentum gradient are continuous in (p,m). Outside one exceptional null set, for every pair (p1,m1),(p2,m2), with m1,m2>0, the Lasry–Lions pairing is nonnegative. Taking p1=p2=p gives H(x,p,m2) <= H(x,p,m1) whenever 0<m1<=m2. Quantifiers: almost every x, every p and every ordered positive density pair. No estimate constant or chosen witness occurs. Gomes–Ucer `main.tex`, Assumption `onH.monotone` and Remark `rmk:cxty` (lines 539–560), instead use all nonnegative densities, including zero, at almost every (t,x), and conclude the same antitonicity on [0,infinity). The standing H is a genuine Hamiltonian with a momentum gradient, not an arbitrary unrelated vector field. The bibliography keys resolve to these two local sources.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | The sources use a finite spatial/momentum dimension; zero dimension introduces only a harmless empty sum. |
| `H : ℝ^d → ℝ^d → ℝ → ℝ` | ruled | `plan.md` section 14 permits concrete Euclidean algebra; extension to nonpositive density is never evaluated, and the pointwise slice proof below does not use spatial geometry. |
| `DpH : ℝ^d → ℝ^d → ℝ → ℝ^d` as a supplied vector field | ruled | `plan.md` section 14, justified by the algebraic proof below: the conclusion about this field needs no derivative identity; the note discloses that omission. |
| `hLL : IsLasryLionsMonotone H DpH` | excess | This package requires the source inequality at **every** x, while the sources require it only almost everywhere; the note does not disclose this restriction relative to its sources. |
| `x : ℝ^d` in the conclusion | excess | The unconditional all-point quantifier is paired with the stronger all-point hypothesis, instead of the source's common full-measure set. |
| `p : ℝ^d` | source | Momentum is universally quantified. |
| `m₁ : ℝ` | source | First density variable. |
| `m₂ : ℝ` | source | Second density variable. |
| `hm₁ : 0 < m₁` | source | Positive-density domain of Ferreira–Gomes–Üçer. |
| `hm₂ : 0 < m₂` | source | Positive-density domain of Ferreira–Gomes–Üçer. |
| `hle : m₁ ≤ m₂` | source | The ordered density pair in nonincreasing behavior. |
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

At a point where the LL inequality holds, set p1=p2=p. The momentum term vanishes. If m1=m2 the desired inequality is equality. If m1<m2, the resulting product (H(x,p,m2)-H(x,p,m1))(m1-m2)>=0 has a strictly negative second factor, so its first factor is nonpositive. This proves the displayed theorem for an arbitrary supplied vector field and uses no spatial regularity or derivative identification.

Concrete counterexample to the source-to-formal-premise transfer: take d=1 on the source torus, with H(x,p,m)=-m for x≠0 and H(0,p,m)=m, and take the genuine momentum gradient DpH=0. H is measurable, and each (p,m)-slice is continuous. Outside the null singleton {0}, the LL expression is (m1-m2)²>=0 for every pair. Thus the source's regularity and almost-everywhere hypothesis hold. At x=0, p1=p2, m1=1, m2=2, the LL expression is -1 and the note's all-point hypothesis fails; the all-point density conclusion would read 2<=1. This is not a counterexample to the Lean implication, which assumes the stronger hypothesis. It is a counterexample to presenting that implication as covering the source's original class without an explicit restriction.

## Definitions, dependence, and adversarial checks

No existential constant, extremizer, or arbitrary witness occurs; the output depends only on the universally given data. The proof uses only scalar arithmetic and finite Euclidean sums. H=0 and DpH=0 satisfy the hypotheses in every dimension. The zero-dimensional case is legitimate. No `fderiv`, totalized integral, quotient representative, `Classical.choose`, or division by an unchecked zero occurs. Strict positivity in the momentum theorem and the equality branch in the density theorem exclude cancellation errors.

For the project predicate: **body PASS** as an algebraic pointwise coupled inequality; **carrier PASS** as a concrete Euclidean real pair with positive densities; **representative independence PASS** because all functions are pointwise; **source characterization FAIL** because the predicate is all-point rather than the source's almost-everywhere condition and does not include the source's derivative identification; **arbitrary-choice independence PASS** because there is no chosen value or fallback. The note explicitly accounts for the derivative-identification omission, but not the location quantifier. The theorem is readable and is the actual announced slice result; it is not a uniqueness theorem. None of the compact-support, L-infinity duality, vector-valued target-space, or L1 weak-compactness traps occurs.

## Mechanical warnings

The read-only `mfg.py coherence` run reported no warning for this statement and no nullary-Prop warning in its closure. It exited nonzero for stale global generated book/status outputs, not this statement. No build or kernel replay was performed by this audit.

Verdict: FAIL

The displayed Lean implication is mathematically sound and agrees with the note, but the source comparison fails the required disclosure of a restricted all-point case. The counterexample above shows exactly why the source's premises do not provide the formal hypothesis. An explicit pointwise/project-lemma presentation, or an almost-everywhere formulation matching the source, is needed before a passing source-fidelity audit.
