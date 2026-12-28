# Fidelity comparison: FGU-Simple-Flux

Auditor: codex. Date: 2026-11-28.

## Source premises recorded before note body and Lean

Source: literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, Assumption onH.powergrowth and Remark rmk:implied-a (lines 457–503). Fix dimension d and x on the unit torus, momentum p in R^d and mass m >= 0. H is measurable, differentiable in p, with H and D_p H continuous in (p,m) at positive mass for almost every x. There are C>0, alpha>1, beta>0 with the stated power bound on D_p H, for almost every x simultaneously for every p and m>0. The simple flux is m D_p H at positive m and zero at m=0. The zero value is forced by that growth bound, not a generic assertion about congestion fluxes. No negative mass is part of the source domain.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| d : ℕ | standing | Finite dimension; zero-dimensional coordinate space causes no exception. |
| DpH : Point d → Point d → ℝ → Point d | source | The supplied momentum-gradient function; no RegularityH structure is an argument of this definition. |
| x : Point d | ruled | The coordinate/cube representation is the owner-adopted submission recorded in docs/SPEC_CHANGES.md, 11 November 2026, and plan.md section 2. |
| p : Point d | source | Arbitrary momentum. |
| m : ℝ | ruled | docs/SPEC_CHANGES.md, 11 November 2026: total real input, with the stated zero convention at negative mass. |

## Comparison and checks

Source → note: the positive branch and m=0 branch are precisely Remark rmk:implied-a. The note explicitly excludes negative mass from the mathematical application. It does not claim that an arbitrary supplied DpH has a zero limiting flux; the growth hypothesis is needed for that claim.

Note → Lean: `JsimpleExt` in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean:221` is exactly `if 0 < m then m • DpH x p m else 0`. No hidden regularity bundle or chosen limit enters.

Definition verdicts: body PASS; carrier PASS as the documented coordinate representation; representative independence PASS for pointwise input functions (and a.e. equality of evaluated fields preserves the flux a.e.); characterization PASS on nonnegative mass with the source interpretation of DpH; arbitrary-choice check PASS. The negative-mass zero is an explicit deterministic extension, irrelevant on the source domain. At mass zero the growth estimate gives norm(m DpH) <= C[m norm(p)^(alpha-1)+m^(1+beta-beta/alpha)+m], tending to zero since beta-beta/alpha>0. This establishes why that zero is not a junk boundary limit in the simple-growth case.

Nonvacuity: DpH=0 gives zero flux, and DpH=2p gives 2mp for positive m. No integral, division or fderiv is evaluated. A singular congestion gradient p/m would need a different flux extension; this definition and note do not claim otherwise. The formula is readable and is a definition, not a substitute for an existence theorem. The support, duality and weak-L1 compactness traps do not arise.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: no warning for this note or its named declarations, including no no-argument `Prop` warning. The command reported two unrelated stale built book editions, five unrelated open-task warnings and an aggregate upstream-note backlog. This is a source/statement audit, not a fresh build or proof receipt. No challenge was assigned. No other auditor's comparison or audit fixture was read.

Verdict: PASS — the formula and its explicitly stated totalization agree; continuity at zero is only justified under the source growth assumptions.
