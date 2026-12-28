# Fidelity comparison: Hopf-Cole-Fokker-Planck-Equivalence

Auditor: codex (OpenAI). Date: 2026-11-24. Independent source reconstruction was written before opening the Lean declaration or challenge. Only citation metadata was used to locate the sources; no other comparison or seeded-test expectations were read.

## Source premises and quantifiers (recorded first)

Source checked: Gomes–Pimentel–Voskanyan, *Regularity Theory for Mean-Field Game Systems*, local `literature/books/GomesPimentelVoskanyan2016.pdf`, printed/PDF p. 58, Theorem 5.14, under heading **5.7. The Hopf-Cole transform**. Bibliography key `GPV` identifies the 2016 book, but this local copy has section numbering different from the note's locator. The source works with classical smooth functions on T^d×[0,T], T>0. It fixes a positive solution m of m_t+div(bm)=Δm with smooth initial m0>k0>0, bounded initial gradient and drift, div b in L^r for r>d, and an upper bound on ∫log m(x,T). It concludes a positive lower bound for m. Its proof introduces w(x,t)=-log m(x,T-t) and obtains -w_t+|Dw|²+b·Dw-div b=Δw (with b evaluated at the reversed time). The pointwise identity requires only m>0, two spatial derivatives and one temporal derivative at the chosen point and one spatial derivative of b. The remaining global bounds serve the final lower-bound estimate and do not enter that identity. Every spatial point and interior time is arbitrary. The source prints the terminal relation w_T=log m0; substitution gives -log m0, so the printed sign is erroneous. No estimate or terminal relation is silently included in the pointwise identity being assessed.

The exact source subclaim to compare is the time-reversed pointwise PDE conversion, not Theorem5.14’s global estimate. The drift is a vector field, its divergence is the spatial trace, and time reversal contributes a minus sign to the temporal chain rule.

## Comparison and verdict

Verdict: PASS

The note faithfully isolates the source's time-reversed PDE calculation, gives the required genuine derivatives, and states the forward Fokker–Planck equation with the correct divergence and signs. It expressly distinguishes this local equivalence from the global lower-bound theorem. The section/equation locator errors in Fidelity are recorded below but do not obscure the clearly identified source calculation.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | `plan.md` section 14, concrete Euclidean PDE setting; d=0 checked below. |
| `m : R^d × R → ℝ` | source | The positive scalar function transformed in GPV. |
| `b : R^d × R → R^d` | source | Source drift field. |
| `x : R^d` | source | Arbitrary spatial point. |
| `T : ℝ` | source | The reversal center in T−t; its source role is terminal time. |
| `t : ℝ` | ruled | `plan.md` section 14, local equation on Euclidean space/time; the purely local identity extends to arbitrary T,t, independently checked below. |
| `ms : ℝ` | typing | Named actual temporal derivative at T−t, fixed by `hm_t`. |
| `db : R^d →L[ℝ] R^d` | typing | Named spatial derivative, fixed by `hb_x`; not a freely imposed divergence. |
| `hpos : 0 < m (x,T−t)` | source | Positivity required in the source logarithmic transformation. |
| `hm_x : ContDiffAt ℝ 2 (fun y => m (y,T−t)) x` | ruled | `plan.md` section 14, sufficient local slice version of the source's smoothness; proof below. |
| `hm_t : HasDerivAt (fun s => m (x,s)) ms (T−t)` | ruled | `plan.md` section 14, sufficient local time regularity; proof below. |
| `hb_x : HasFDerivAt (fun y => b (y,T−t)) db x` | ruled | `plan.md` section 14, sufficient local spatial regularity of the source's drift; proof below. |
| `y` in the spatial slices/product | typing | Dummy spatial coordinate for the same scalar/drift functions. |
| `s` in the temporal derivative hypothesis | typing | Dummy original-time coordinate. |
| `τ` in the transformed temporal derivative conclusion | typing | Dummy reversed-time coordinate. |
| `i : Fin d` in the trace of db | typing | Sum over the canonical orthonormal basis, realizing divergence. |
| `i : Fin d` in the trace of the product derivative | typing | The same trace realization of div(mb). |
| Canonical Euclidean and real continuous-linear-map instances | typing | Upstream finite-dimensional realization of the stated derivatives, with no additional hypothesis. |

No project-defined bundle or predicate occurs in the signature, so there are no hidden project fields. The derivative witnesses are paired with `HasDerivAt`/`HasFDerivAt`, not assumed to solve either PDE.

**Independent proof and concrete-setting generalization.** Write a=m(x,T−t)>0, v=∇m(x,T−t), A=Δm(x,T−t), and B=tr(db). The transformed w=−log m(y,T−τ) has w_t=ms/a, ∇w=−v/a, and Δw=−A/a+‖v‖²/a². The product rule gives div(mb)=aB+⟨b,v⟩, with b evaluated at (x,T−t). Subtracting Δw from the backward HJ left-hand side gives
−(ms+aB+⟨b,v⟩−A)/a.
Since a≠0, this residual vanishes exactly when ms+div(mb)=A. These are the exact signs in the source's displayed calculation. The converse is justified by reversible multiplication, not assumed as an extra PDE premise.

This proof needs only two spatial derivatives of m, one temporal derivative of m and one spatial derivative of b at the indicated slices; continuity supplies the positive neighborhoods needed for log. It has no dependence on periodicity, initial data, r>d, integral bounds or a time interval. The local Euclidean formulation and weaker local regularity therefore fit `plan.md` section 14's concrete setting and the note's disclosed limited scope. On the torus the calculation applies to local periodic lifts. At d=0 all spatial traces and gradients vanish, giving −ms/a=0 iff ms=0, and the transformed temporal derivative still has the stated value. T and t may be arbitrary real numbers in this local statement because only T−t and its derivative −1 enter; no false claim about reversed interval endpoints is made.

**Source against note; precise locators.** The correct passage in the local GPV PDF is Theorem5.14, printed/PDF p.58, section **5.7**, in its proof. The note's **5.5** and its description of the FP equation as **(5.23)** do not match this copy: (5.23) is the interpolation bound for ρ above that theorem; the FP system inside Theorem5.14 is unnumbered. The theorem number, page, function and transformation do identify the intended passage, and the note accurately says it proves only a pointwise equivalence while the source uses it for global bounds. That limitation is explicit in both title/Statement and Fidelity, as required by `plan.md` section 7. No missing global hypotheses are therefore being concealed as assumptions for a purported global conclusion.

The source writes w_T=log m0, which conflicts with its own w=−log m(x,T−t); the substitution gives −log m0. For m0=2 these values are unequal. The requested theorem has no terminal-data conclusion, so this source misprint cannot affect its verdict. It is recorded here without changing the registry, consistent with the instruction to write only these comparisons.

**Note against Lean/challenge.** The actual theorem at `lean/PDEBase/HamiltonJacobi/HopfCole.lean:156` and challenge at `Challenges/PDEBase/HamiltonJacobi/HopfCole.lean:56` have identical source-level hypotheses and conclusions. The backward HJ expression uses −ms/a, the drift at T−t, and −tr(db). The forward equation uses ms plus the genuine trace of `fderiv` of m•b at T−t. The trace sums are over all d standard basis vectors and are basis-independent divergences. The first conjunct certifies the actual reversed-time derivative ms/a. The note's notation matches all of these. No new challenge checker or build was run.

**Definitions/operators.** Body: PASS—negative logarithm with time reversal, ordinary Euclidean gradient/Laplacian, and derivative trace for divergence. Carrier/type: PASS—real scalar density and a real vector drift on the stated finite-dimensional spacetime. Representatives: PASS—pointwise functions, not quotient classes. Characterization: PASS—trace equals the ordinary divergence and the residual identity is exactly equivalent to the FP equation. Choice: PASS—`db` and `ms` are uniquely forced by the derivative hypotheses, the standard orthonormal basis gives the invariant trace, and no arbitrary chosen value enters the equation.

**Vacuity, junk and dependence.** m≡1, b≡0, ms=0, db=0 satisfy all hypotheses and both equations. More generally m(y,s)=exp(αs+⟨v,y⟩) with constant drift checks the reversed-time sign against ms=αm. Positivity makes a⁻¹ genuine. C² plus continuity gives genuine spatial derivatives of log; `hb_x` and differentiability of m give a genuine product derivative, so the fderiv term cannot vanish merely because the product is nondifferentiable. The time derivative is explicitly proved. There are no integrals in the signature. No bound constant or global witness is asserted; each transformed jet depends only on the corresponding original jet, m(x,T−t), drift and reversal time, precisely as in the source.

**Readability, target and known traps.** The statement is long only because it spells out both divergences; every hypothesis has ordinary pointwise calculus meaning. It proves the full named local equivalence, not the global estimate, and the note says so. There is no compact-support-on-restricted-measure issue, no L∞ duality claim, no vector-valued integral assumption and no L¹-subsequence compactness argument. Derivative junk, trace conventions, positivity and time reversal were the relevant risks and were checked directly.

## Mechanical warnings

The coordinator ran read-only `python3 tools/mfg.py coherence`; I read the complete output in `/tmp/lean4mfg-audit-coherence.txt`. Exit status 1 is explained by stale built book and status editions. The three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; an aggregate note reports 388 upstream declarations without notes. None names this statement, and no nullary-`Prop` warning appears for it. This review does not claim global coherence passed, does not audit all upstream declarations, and performs no build or audit registration.
