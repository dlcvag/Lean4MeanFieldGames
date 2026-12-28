# Cauchy-Value-Zero-Data-Lipschitz — fidelity comparison (codex)

Source premises reconstructed before opening the note, its Lean, or its challenge:
`literature/books/Tran2021/chapter2-HJ.tex:690-707` treats finite-dimensional real Euclidean space, a C² Hamiltonian bounded and uniformly continuous on every momentum strip, convex in momentum and uniformly superlinear, and bounded uniformly continuous initial data. Its Lagrangian is the finite Legendre transform. Lines 750-759 minimize action plus initial cost over absolutely continuous paths ending at each x at each t ≥ 0. Lines 764-769 give DPP for every 0 ≤ s ≤ t. The regularity lemma requested here is not a printed theorem. The application sets initial data identically zero; Chapter 4 Theorem 4.12 uses that solution on every finite time strip. An independent proof is needed for any weaker project assumptions on L. Constants for a global Lipschitz claim must be uniform in position and nonnegative time, though they may depend on L and its stated bounds.

Verdict: PASS

The note explicitly identifies an unprinted project lemma and carries `project-lemma`. Its two Statements agree with the two signatures at `lean/PDEBase/Control/CauchyValueZeroDataLipschitz.lean:266` and `lean/PDEBase/Control/CauchyValueZeroDataLipschitz.lean:294`, and with both targets in `Challenges/PDEBase/Control/CauchyValueZeroDataLipschitz.lean`. No convexity, superlinearity, periodicity or minimizer assumption has been inserted. The source provides the value-function context, not these exact weaker assumptions. This is legitimate under plan.md section 7's project-lemma ruling, with the independent argument below.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, finite-dimensional real Euclidean setting | standing |
| `L : ℝⁿ → ℝⁿ → ℝ`, arbitrary Lagrangian for this project lemma | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `hL_cont : Continuous (uncurry L)` | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `cL : ℝ`, global lower bound | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `M : ℝ`, bound on unit velocities | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `hL_lb`, for every position and velocity | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `z` in `hL_lb` | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `v` in `hL_lb` | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `hL_ub`, globally in position on the closed unit velocity ball | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `z` in `hL_ub` | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `v` in `hL_ub` | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `‖v‖ ≤ 1` in `hL_ub` | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Existential `K : ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Conclusion `0 ≤ K` | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Universal `x` in the three estimates | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Universal `y` in the spatial estimate | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Universal `t` in the three estimates | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Hypothesis `0 ≤ t` in each estimate | source |
| Universal `s` in the time estimate | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Hypothesis `0 ≤ s` in the time estimate | source |
| `T : ℝ` in the strip corollary | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `q : ℝ × ℝⁿ` in the corollary's functions | typing |
| Fixed zero initial datum, dummy input of `fun _ => 0` | source |
| `r : ℝ`, candidate action in `cauchyValue` | typing |
| Existential velocity `ω : ℝ → ℝⁿ` in the value | source |
| `CauchyAdmissible`: velocity interval-integrability on `[0,t]` | source |
| `CauchyAdmissible`: action-density interval-integrability | ruled (plan.md section 7, project lemma with finite real actions; justified below) |
| Action-set equality `r = cauchyAction L 0 x t ω` | typing |
| Integration variables in `path` and `cauchyAction` | typing |

This table applies to both targets where their binders repeat. `CauchyAdmissible` is a conjunction, not a bundle hiding other assumptions; both conjuncts are listed. There is no other project structure in these statements.

Independent proof and dependence of constants: set C=max(M,−cL,0), K=2C. The zero velocity is a finite competitor, and every admissible action lies above cL·t for t≥0. Thus cL·t≤u(x,t)≤M·t. Appending a stationary segment of length h gives u(x,t+h)≤u(x,t)+Mh. Conversely discard the first h of any competitor for (x,t+h) and translate its time parameter. It still ends at x; autonomous L and zero initial cost give u(x,t)≤u(x,t+h)−cLh. Consequently the time increment is between cLh and Mh. This proves the time estimate with C, including zero times, without an optimizer. For δ=‖x−y‖≤t, append a unit-speed segment from y to x to a competitor ending at (y,t−δ), giving u(x,t)≤u(y,t−δ)+Mδ. Use the time estimate and reverse x,y. If δ>t, the growth bound gives the estimate 2Ct≤2Cδ. At δ=0 equality is immediate; no division by δ is needed. This proves the three estimates with one K that depends only on the two numerical bounds, not on n, L beyond those bounds, x,y,s,t, or T. The Lean existential quantifier would allow more dependence, but its proof actually chooses this K, as the note promises.

The strip map has modulus bounded by K(|t−s|+‖x−y‖) and range bounded by K·max(T,0). For T<0 the strip is empty, as standard interval notation dictates; for T=0 its value is identically zero. Those cases do not make the positive-time content vacuous.

Definition checks in the range used here:

- Body: PASS. `lean/PDEBase/Spec/Control/Path.lean:36` integrates velocity backwards from the terminal point; `lean/PDEBase/Spec/Control/CauchyValue.lean:44` adds initial cost at time zero; its value at line 55 is precisely the infimum of such actions.
- Carrier/type: PASS. All paths and costs have the indicated finite-dimensional real types; the target space is complete. The real infimum is nonempty and bounded below by cL·t.
- Representatives: PASS. Changing velocity on a null set changes neither the integrated path nor action. The theorem uses only the relevant time interval.
- Characterization: PASS. The integral representation gives exactly absolutely continuous paths ending at x with L¹ velocity. The source remark explicitly chooses this reading; the false equivalence with merely having an a.e. integrable derivative is recorded as `TRAN-DEF-2-22-AC` in `paper_registry/Tran2021.toml` and row 33 of `paper_registry/misprints/Tran2021.md`. With continuous L bounded below, nonintegrable action densities have extended action +∞ and cannot improve an infimum containing a finite constant path. Their exclusion does not weaken this lemma.
- Arbitrary choices/junk: PASS. There is no chosen optimizer. Integrability is required before an integral competes, and the genuine bounded infimum excludes `sInf` fallback values. No unguarded derivative is used.

Vacuity and traps: L(z,v)=½‖v‖²+1, cL=1, M=3/2 satisfies all assumptions and gives u(x,t)=t for t≥0; hence the content is not an accidental zero statement. The n=0 singleton case also satisfies u=tL(0,0) and the estimates. No compact-support density claim, scalar-dual identification, or L¹ weak-compactness claim occurs. Finite-dimensional integration handles the vector target. The note's use of “prepend” for the terminal straight segment should be read as “append”; its displayed estimate and the Lean use the correct orientation. The auxiliary status is explicit, and both the global estimates and strip corollary are present rather than a weakened surrogate for them.

Mechanical check and scope: `mfg.py coherence` was run without `--write`. It exited 1 solely with `docs/ledger.csv is out of date`, and also noted 371 upstream declarations without notes. It printed no statement-specific warning, including no zero-argument Prop warning, for these targets. This is not a claim that the whole-project coherence gate passed. The relevant specification bodies were inspected directly; no hidden fixed proposition was found. No ledger regeneration, build, audit recording, approval, or Git write was performed. This is a source/statement audit, not a fresh kernel replay. The final comparison form was checked with `mfg.py audit-form`.

A whitespace-normalized text comparison of the complete target signatures against their challenges found exact matches for every target of this note (seven target signatures across the five notes). This confirms textual agreement; it is not a new compiled challenge check.
