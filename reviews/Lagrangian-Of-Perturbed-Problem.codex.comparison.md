# Fidelity comparison: Lagrangian-Of-Perturbed-Problem

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

Ekeland–Temam, Convex Analysis and Variational Problems, Chapter III §3, printed pp.55–56 (PDF pp.70–71, visually checked): paired spaces V,V* and Y,Y*, arbitrary perturbation Φ:V×Y→extended reals; at every u∈V and p*∈Y*, −L(u,p*) is the conjugate of p↦Φ(u,p). Equivalently L(u,p*)=inf_p(Φ(u,p)−⟨p*,p⟩). Neither convexity nor properness is required for the definition (p.56 explicitly treats arbitrary Φ); these are assumptions of later properties. All perturbations p are included. ±∞ must be represented without real-infimum fallback.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| V : Type* | typing | Primal carrier. |
| Y : Type* | typing | Perturbation carrier. |
| NormedAddCommGroup V | ruled | plan.md section 14 normed functional-analysis setting; formula proof below. |
| NormedSpace ℝ V | ruled | plan.md section 14, concrete normed realization of the source paired space. |
| NormedAddCommGroup Y | ruled | plan.md section 14 normed functional-analysis setting. |
| NormedSpace ℝ Y | ruled | plan.md section 14, using its continuous dual as paired dual. |
| Φ : V × Y → EReal | source | Arbitrary extended-real perturbation. |
| u : V | source | Primal point, universally arbitrary. |
| pstar : StrongDual ℝ Y | source | Continuous dual perturbation variable. |
| p : Y under supremum | source | All perturbation vectors. |

## Comparison and checks

The source's Definition 3.1 was additionally checked visually on printed p.54 (PDF p.69): its negative sign and the order of the pairing match the note. No convexity/properness prerequisite is attached to the definition. `AnalysisBase/Spec/Convex/Lagrangian.lean:30` is the negative EReal supremum of `(pstar p : EReal) − Φ(u,p)`. It does not coerce Φ to a real value.

- Body: PASS, exactly −Φᵤ*(p*), equivalently the infimum of Φ(u,p)−p*(p).
- Carrier/type: PASS. Section 14 proof/setting justification: a real normed space paired with its continuous dual is a source dual pair, and the formula is defined pointwise on every such space. No compactness, attainment or completeness is used. Norm structure on V is unnecessary for the formula, but this is the explicit project setting for the source's primal/dual optimality application, not an extra coercivity assumption. The statement is only this normed realization, not a claim to cover all topological dual pairs.
- Representatives: PASS, Φ is an actual pointwise function and p* an actual continuous linear functional; no a.e. quotient is claimed.
- Characterization: PASS, unfolding the conjugate is identical to the formula, with both directions immediate.
- Arbitrary choice/junk: PASS. A finite real minus +∞ is −∞ and minus −∞ is +∞. There is no ∞−∞ or real-infimum fallback, and negation correctly interchanges the extremes.

For Φ≡0, L(u,0)=0 and L(u,p*)=−∞ for nonzero p* (scale a vector on which p* is nonzero). For Φ≡+∞ the result is +∞; for Φ≡−∞ it is −∞. These are legitimate extended variational values, not vacuous integrals. No theorem, saddle-point existence or witness is asserted by this definition. The support and weak-compactness traps are irrelevant here.

Verdict: PASS

## Mechanical checks

`mfg.py coherence` printed no warning for this statement or its definition closure. The command reported stale generated book editions and unrelated open tasks; neither was changed. No build, audit recording, or new kernel verification was performed.
