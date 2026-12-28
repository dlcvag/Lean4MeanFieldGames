# Fidelity comparison: Stationary-MFG-Ergodic-Constant-Bound

## Premises reconstructed before Lean

GPV, Regularity Theory for Mean-Field Game Systems (2016), local PDF literature/books/GomesPimentelVoskanyan2016.pdf, printed pp. 61–63, equations (6.1), (6.4), (6.6). Bibliography key GPV matches the authors/title/year. Before opening the Lean or challenge: fix a dimension and the unit periodic torus, a smooth potential V, and a local smooth coupling F on positive densities (the source also allows nonlocal couplings). For every viscosity epsilon >= 0 and every classical solution (u,m,Hbar), u and m are smooth periodic real functions, m is strictly positive and has integral one. The equations are -epsilon Delta u + |Du|²/2 + V = F(m)+Hbar and -epsilon Delta m-div(m Du)=0. For the energy estimate assume integral F(m) <= C_F + (1/2) integral m F(m), with a data constant uniform over the solutions in question. Proposition 6.3 bounds integral [|Du|²(1+m)/2 + mF(m)/2] by a data constant. Proposition 6.1 additionally assumes F >= 0 and concludes Hbar <= sup V; its minimum-point proof uses only the HJB equation. Corollary 6.4 additionally assumes F >= 0 and bounds |Hbar| by a constant independent of the particular solution. Constants may depend on V and the constant in (6.4), not u,m,Hbar or viscosity. The source proof gives the explicit energy constant C_F+2||V||infinity.

Verdict: PASS

Source versus note: the local-coupling restriction is stated in the mathematical Statement and explained in Fidelity, which explicitly says this does not count as the full source result. This satisfies the restricted-case ruling in plan.md section 7. Totalizing F on the real line does not evaluate it outside its positive domain because m>0. The Euclidean periodic model is the adopted torus convention. The note, actual theorem in `lean/MFG/StationaryExistence/FirstOrderEnergy.lean`, and target in `Challenges/MFG/StationaryExistence/FirstOrderEnergy.lean` agree binder for binder and in their conclusions; I checked the actual files rather than trusting the generated note block. The challenge imports only Mathlib and the torus specification. Its docstrings call Proposition 6.3/Corollary 6.4 Section 6.1, whereas they are in Section 6.2; the note cites the correct section and the theorem numbers/page identify the source unambiguously.

Independent proof/generalization check: put K=integral |Du|²(1+m)/2, A=integral mF(m), B=integral F(m), and P=integral V(m-1). Multiply HJB by m-1 and FP by -u and integrate by parts to get K+A=P+B. Laplacian terms cancel for every real ε. Unit mass and m>0 give P≤2MV. Condition (6.4) then gives K+A/2≤CF+2MV. No derivative of F enters, so continuity on the compact positive range of m suffices; no sign of F is needed for this energy inequality. This proves the §14 generalizations independently.

Since F≥0 and K≥0, B≤CF+A/2≤2CF+2MV and B≥0, so CF+MV≥0. Integrating HJB yields Hbar=integral |Du|²/2+integral V-B≥-2CF-3MV. The minimum argument gives Hbar≤MV≤2CF+3MV. Hence exactly the stated absolute bound, even without a separate CF≥0 assumption.

The displayed constants depend only on CF and MV, not on u, m, Hbar, ε, or dimension. Although CF is supplied for the individual solution, choosing a common CF for a family immediately yields the source's uniform estimate: no hidden solution-dependent existential C is used. For d=0, m=1 and (6.4) gives F(1)/2≤CF, so the energy endpoint is genuine. Nonvacuity for every allowed ε and d: u=V=F=Hbar=0, m=1, CF=MV=0. For signed F, the energy estimate is a bound on the combined expression; separate nonnegative-energy control requires a lower bound on mF(m). The note's informal motivation must be read with that qualification.

## Binder and hypothesis table

Each row names one outer binder or hypothesis. Quantifiers inside hypotheses are explained in the evidence column and the supplementary rows.

| Binder or hypothesis | Classification | Evidence and quantification |
|---|---|---|
| d | ruled (plan.md section 14, concrete MFG generalizations) | Every natural dimension, including zero; endpoint checked below. |
| ε | standing | Every real viscosity; cancellation allows negative values only for the energy theorem. |
| Hbar | source | Arbitrary real ergodic constant of the solution. |
| CF | source | Given real constant in (6.4), uniform when applying the bound to a family. |
| MV | ruled (plan.md section 14, concrete MFG generalizations) | Explicit potential bound replacing the source sup norm. |
| hε | standing | 0 ≤ ε, p.61, includes the first-order endpoint. |
| V | standing | Smooth periodic function on the unit torus. |
| V.toFun | typing | Real-valued Euclidean lift. |
| V.smooth | standing | Globally C-infinity lift, p.61. |
| V.periodic | standing | Invariant under every integer vector translation. |
| u | standing | Smooth periodic function on the unit torus. |
| u.toFun | typing | Real-valued Euclidean lift. |
| u.smooth | standing | Globally C-infinity lift, p.61. |
| u.periodic | standing | Invariant under every integer vector translation. |
| m | standing | Smooth periodic function on the unit torus. |
| m.toFun | typing | Real-valued Euclidean lift. |
| m.smooth | standing | Globally C-infinity lift, p.61. |
| m.periodic | standing | Invariant under every integer vector translation. |
| F | ruled (plan.md section 7, Restricted statements and project lemmas) | Local scalar coupling; restriction visible in Statement and explicitly disclaimed for source coverage. |
| hF_cont | ruled (plan.md section 14, concrete MFG generalizations) | Continuity on positive reals suffices; no derivative of F is used. |
| hm_pos | standing | For every spatial x, m(x)>0, p.61. |
| hm_mass | standing | Cell integral m = 1, (6.1). |
| hF_nonneg | source | For every real s>0, F(s)≥0. |
| hHJ | source | Equation (6.1), for every spatial x; correct signs and factor 1/2. |
| hFP | source | Equation (6.1), for every spatial x, divergence has minus sign. |
| hV_bdd | ruled (plan.md section 14, concrete MFG generalizations) | For every x, absolute value of V(x) ≤ MV; smooth periodic V is bounded. |
| hF_cond | source | Integral condition (6.4), for this m, with the same CF. |
| x in equations and integrals | standing | All Euclidean points for equations; cell restricted volume for integrals. |
| i in coordinate sums | typing | Every coordinate in Fin d. |
| k and x in each periodic field | standing | Every integer vector k and every Euclidean point x. |
| s and s>0 in hF_nonneg | source | Every positive real argument of F. |

## Definitions, junk values, readability and mechanical checks

Inspected `lean/AnalysisBase/Spec/Domains/Torus.lean` and, where used, `lean/MFG/Spec/Uniqueness/Basic.lean`. Definition-body verdict: PASS. `IsPeriodic` means equality under every integer vector translation; `partialDeriv` is the Fréchet derivative applied to the coordinate unit vector; `euclideanCell` is exactly the product of (0,1] intervals. `spatialGrad` collects those derivatives with the Euclidean norm; `spatialLaplacian` sums their repeated coordinate derivatives. Carrier/type verdict: PASS, finite-dimensional real Euclidean space, not an infinite-dimensional `finrank` fallback. Representative-independence verdict: PASS in this use: periodic lifts and their derivatives give the same quantities under integer translation; no quotient representative is chosen in these statements. Characterization verdict: PASS under the stated regularity, these are the usual periodic functions, gradient, Laplacian and cell integrals. Arbitrary-choice verdict: PASS, no `Classical.choose` defines a physical quantity here. `SmoothPeriodic`, when present, has exactly toFun, smooth, periodic fields, all expanded below. Other displayed predicates are unbundled. There is no hidden project structure hypothesis.

All derivative inputs have the required classical regularity. Continuity on the closed unit cube, not merely on its nonclosed half-open cell, supplies boundedness and genuine Bochner integrability. Coefficients 1/2 have nonzero denominator; there is no variable reciprocal or division-by-zero convention. For d=0 the space is a nonempty singleton of volume one and the coordinate sums vanish; this is a genuine endpoint. The statements are readable finite-dimensional PDE claims. None uses compact-support density, L-infinity duality, infinite-dimensional vector duality, or L-one weak sequential compactness, so the four specific known traps do not apply.

Ran `python3 tools/mfg.py coherence` read-only. It emitted no statement-specific warning and no argument-free Prop warning for these seven targets. It exited 1 for stale built book and status editions; it also warned about five unrelated open tasks (FGU-MAIN-CONGESTION, FGU-MAIN-SIMPLE-POWER, GPSM15-PARAMETER-LEMMA, GPSM15-THRESHOLD-REMARK, GPSM16-PARAMETER-LEMMA) and noted 422 upstream declarations without notes. These are not evidence against the present statements; no generated files were refreshed. This is a source/signature fidelity audit, not a new build or kernel replay. No other auditor's comparison or seeded-test expectations were read.
