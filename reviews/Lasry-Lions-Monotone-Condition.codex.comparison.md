# Fidelity comparison: Lasry-Lions-Monotone-Condition

Audit by codex, 6 December 2026. Source premises recorded before opening the target Lean or challenge. No other auditor comparison was read. Local source paths below are relative to `literature/`.

## Source premises and quantifiers (recorded first)

FGU, `papers/FerreiraGomesUcer2025/FGU-monotone_revised.pdf`, pp. 4–5, (H1), Assumption 2.2, (2.1): dimension d; spatial torus; a measurable real Hamiltonian H(x,p,m), positive m; H and its actual momentum gradient continuous in (p,m) for almost every x. Outside one null set of x, for every two momenta and every two positive densities, (-H1+H2)(m1-m2)+(m1 DpH1-m2 DpH2)·(p1-p2) ≥ 0. (H2)/(H3) describe extensions at zero; they are not part of the positive-density inequality itself. GU, `papers/GomesUcer2026/main.pdf`, Problem 1 p. 1 and Assumption 1 p. 5: additionally time t in (0,T), a.e. (t,x), and densities in [0,∞), with H and its true gradient continuous on that closed density domain. Neither source treats a separately supplied arbitrary field as a gradient. These assumptions include regularity and torus conventions, not just an algebraic inequality.

## Comparison and verdict

Verdict: PASS — as the explicitly qualified pointwise algebraic condition on a supplied pair, not as an equivalence with either source's complete Hamiltonian assumption.

**Source against note.** The note expressly distinguishes every-point from a.e. quantification, an arbitrary field from the true momentum gradient, and positive densities from GU's nonnegative densities. It correctly includes FGU's (H1) regularity when describing the source, but excludes it from its own definition. FGU's positive-density carrier is matched; omission of zero from GU is expressly disclosed, not an asserted restatement of GU. This positive-domain condition is also needed for Hamiltonians singular at zero, so omitting zero is not silently dropping a valid endpoint. The lack of a time binder is the stated stationary/fixed-time variant. Bibliography keys and the local manuscript locators agree; the key ending in 2025 now has a 2026 journal entry, while the note explicitly cites the available review manuscript.

**Note against Lean.** Read `lean/MFG/Spec/Uniqueness/Basic.lean:39`. The body is exactly the displayed inequality, with the Euclidean dot product expressed as a finite coordinate sum and positive hypotheses before the comparison. No solution equation, hidden regularity, gradient link or probability normalization is bundled inside it. There is no challenge for this definition, as requested.

**Separate definition verdicts.** Body: PASS, exact signs and order of quantifiers. Carrier/type: PASS for pointwise real functions and finite real Euclidean space, explicitly including unused values at nonpositive density. Representative independence: PASS on this actual carrier, which is not an a.e.-quotient; it is deliberately not invariant under changing representatives on a spatial null set. For periodic inputs it descends to torus representatives by integer translation. Characterization: PASS of the note's supplied-pair condition; FAIL of any attempted unqualified identification with the sources' full assumptions, an identification the note explicitly rejects. Arbitrary choice: PASS, no `Classical.choose`, selected derivative, integral fallback or division occurs in the body. Changing H or DpH at nonpositive density has no effect; changing them at a positive-density spatial point can have an effect.

**Independent justification and vacuity.** For H(p,m)=|p|²/2-m and DpH=p, expansion gives (m₁-m₂)²+(m₁+m₂)|p₁-p₂|²/2≥0, including d=0. Thus the condition has ordinary smooth examples. It characterizes monotonicity of the map (m,p)↦(-H(x,p,m),m DpH(x,p,m)) on the positive-density half-space, separately for each x. This supplies the concrete classical-MFG use of the §14 setting. Setting p₁=p₂ gives antitonicity in m; setting m₁=m₂>0 gives monotonicity of the supplied field in p, not convexity of H without a gradient link.

The note's separating examples check out: H=0, DpH=p/m gives pairing |p₁-p₂|² but is not a Hamiltonian gradient; modifying H=-m to H=m on the integer lattice violates the everywhere condition while preserving the a.e. source condition for d≥1; a downward step at m=1 is monotone but not continuous. The definition is readable and has no weak-target substitution. The file's module-level phrase “momentum derivative” should be read with the note's explicit qualification: the definition alone does not establish that relation.

## Binders and hypotheses

Each row describes the exact quantified scope, including predicate components rather than treating them as opaque bundles. `ruled` rows use the explicit project-lemma/restricted-case policy or the concrete-setting policy; their mathematical justification is the proof sketch below.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, including d = 0 | ruled (plan.md section 14, The setting) |
| H : ℝᵈ → ℝᵈ → ℝ → ℝ, arbitrary total function | ruled (plan.md section 14, The setting) |
| DpH : ℝᵈ → ℝᵈ → ℝ → ℝᵈ, independently supplied | ruled (plan.md section 14, The setting) |
| x : ℝᵈ, every point rather than a.e. torus point | ruled (plan.md section 7, Restricted statements and project lemmas; section 14, The setting) |
| p₁ : ℝᵈ, universal | source |
| p₂ : ℝᵈ, universal | source |
| m₁ : ℝ, universal subject to positivity | source |
| m₂ : ℝ, universal subject to positivity | source |
| 0 < m₁ | source |
| 0 < m₂ | source |
| Nonnegative pairing (-H₁+H₂)(m₁-m₂)+(m₁DpH₁-m₂DpH₂)·(p₁-p₂) | source |
| i : Fin d, bound coordinate-sum index | typing |

## Mechanical checks and limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration or its closure, including no argument-free `Prop` warning. The available export contains the target and its local closure, which I also inspected. The command exited 1 solely for the stale `docs/ledger.csv`; its five open-task warnings concern other papers, and its aggregate 423 missing-upstream-note advisory is not a claim of a mathematical defect here. No ledger or other record was changed. This is a fidelity audit, not a new compilation or kernel replay.

The known traps about compact support on restricted measures, identifying the dual of L∞ with L¹, missing hypotheses on vector-valued targets, and weak compactness from L¹ boundedness do not arise: there is no such density, duality or compactness argument. All vector operations here have explicitly finite real dimension (or a finite state index).
