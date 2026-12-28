# Fidelity comparison — codex, 2026-11-24

## Source premises reconstructed before opening note body or Lean

The citation keys were read alone to locate the sources. This section was written before inspecting the note body, implementation, or challenge.

Primary source: `literature/papers/GomesRicciardi2026/final_version.tex`, definitions `def:F`, `legtransF`, Remark `rem23` (lines 648–657), proof of Theorem `teo:ex_mfg` (lines 2054–2089), and clipping of the Hamilton–Jacobi source at lines 2145–2159. Fix (t,x). The coupling f is continuous and increasing on [0,∞), F(m)=∫₀ᵐ f(s)ds, and F*(a)=sup_{m≥0}(am−F(m)) in ℝ∪{+∞}. Since F(m)≥f(0)m and F(0)=0, F*(a)=0 whenever a≤f(0), and F*(max(a,f(0)))=F*(a) for every real a. For every density m≥0 satisfying a=f(m) when m>0 and a≤f(0) when m=0, monotonicity gives max(a,f(0))=f(m). This is pointwise scalar algebra, with (t,x) only parameters; no PDE or integrability of a is needed for this local claim. The paper's global use also requires admissible relaxed solutions and the duality identity, but those are not premises of the pointwise clipping fact. The full paper assumes strict growth/monotonicity; the displayed argument only needs continuity and non-strict monotonicity.

## Source against note; note against Lean

Verdict: PASS — clipping preserves the extended-real conjugate, and finite zero defect gives the stated coupling identity at both positive density and vacuum.

The note's three conjuncts match `lean/MFG/Potential/Defect.lean:393` exactly. The source is pointwise once (t,x) is fixed; replacing the particular HJ source by an arbitrary α loses no premise in this step. The note discloses the removal of F(0)=0: the flat conjugate value is now −F(0), not zero, so both sides of the conjugate equality still agree. It also correctly distinguishes unconditional equality in EReal from the final implication, which needs finiteness. The local TeX has the claimed clipping argument under labels `rem23` and `teo:ex_mfg`; those labels and the line ranges above are safer locators than the note's edition-specific §6/Theorem 2.6 numbering. The result does not claim the existence theorem of the paper.

## Binder table

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `f : ℝ → ℝ` | source | Pointwise coupling, values below zero unused. |
| `F : ℝ → ℝ` | ruled | Primitive with arbitrary additive constant; plan.md section 14, scalar convex-analysis generalization verified below. |
| `hf_mono` | source | Strict increase on the nonnegative half-line is assumed in source `hp`. |
| `hF_deriv` | source | Primitive derivative, with the boundary derivative taken from within [0,∞). |
| `m` quantified within `hF_deriv` | source | Every density value. |
| `0 ≤ m` within `hF_deriv` | source | Nonnegative density domain. |
| `α : ℝ` | ruled | Arbitrary scalar rather than a particular HJ source; plan.md section 14 and the pointwise proof below. |
| `m : ℝ` in the final conjunct | source | Every candidate density value. |
| `0 ≤ m` in the final conjunct | source | Includes the vacuum endpoint. |
| `conjugate … < ⊤` | source | Finite-energy equality case of the source's Fenchel argument. |
| finite real Fenchel defect equals zero | source | Equality in Fenchel's inequality, used explicitly in the source proof. |

No project-defined structure bundle is assumed. `α • ContinuousLinearMap.id ℝ ℝ` is the functional x↦αx, a typing representation of the source's scalar pairing.

## Independent proof, dependencies and definition checks

Monotonicity of the derivative makes F convex on [0,∞), including continuity at zero supplied by `HasDerivWithinAt`. Its supporting inequality at zero is F(n)≥F(0)+f(0)n. For β≤f(0), βn−F(n)≤−F(0), with equality at n=0, hence F*(β)=−F(0). If α≥f(0), clipping changes nothing; otherwise both conjugates equal −F(0). At finite zero defect, m maximizes αn−F(n). If m>0 its derivative is zero, so α=f(m)≥f(0). If m=0, the right derivative condition gives α≤f(0). This proves all three conclusions and the disclosed arbitrary-constant/scalar generalizations without growth assumptions.

Definition body: PASS. `halfLineExtend` in `lean/MFG/Spec/Potential/Basic.lean:58` equals F on nonnegative inputs and +∞ otherwise; `conjugate` in `lean/AnalysisBase/Spec/Convex/Basic.lean:35` is the supremum of dual pairing minus the extended function. Negative densities contribute −∞ and do not change the supremum. Carrier/type: PASS, EReal faithfully permits +∞, and the supremum cannot be −∞ because n=0 contributes the finite value −F(0). Representative independence: PASS, these are ordinary pointwise functions, not quotient values. Characterization: PASS, the body is exactly the half-line Fenchel supremum, not merely an axiom compatible with it. Choice: PASS, no maximizer or arbitrary default is chosen.

Junk-value check: the conjugate equality makes no `.toReal` conversion, even when both sides are +∞. The final implication excludes +∞ and the n=0 lower bound excludes −∞. `HasDerivWithinAt` supplies actual derivatives; no totalized derivative is used as a premise. No integral or division occurs. A concrete vacuum example is f(s)=s, F(s)=s²/2+C, α=−1, m=0, giving conjugate −C and zero defect; positive densities take α=m>0. Thus both branches are non-vacuous. There are no conclusion witnesses or constants with hidden dependencies. The supplied data alone determine max(α,f(0)). The target is the pointwise clipping step it advertises. None of the listed support, L∞-duality, vector-target or L¹-compactness traps applies.

## Mechanical warnings and limits of this audit

`python3 tools/mfg.py coherence` was run read-only for this audit batch. It printed no statement-specific warning and no zero-argument `Prop` warning for this declaration. It exited 1 for stale generated book/status editions, with three unrelated GPSM task warnings and a global report of 388 undocumented upstream declarations. This is not a passing whole-project coherence gate. No build, audit-record command, or source edit was performed.
