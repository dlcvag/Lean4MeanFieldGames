# Fidelity comparison

Auditor: codex. Date: 2026-11-24.

## Premises reconstructed before the note body or Lean

Only the note's front-matter citation metadata was opened before this section was written. No prior comparison was read.

Sources checked: `literature/papers/GomesRicciardi2026/final_version.tex`, equations `def:F`, `legtransF`, Assumption `hp` item 3, Remark `rem23` / `vanish_Fstar`, and the proof of Theorem `teo:ex_mfg` (lines 442–454, 606–657, 2047–2092); bibliography key `gomesTimeDependentFirstOrder2024` resolves to this 2026 paper despite its key. Also checked Ekeland–Temam, `literature/books/foundations/EkelandTemam1999.pdf`, chapter I §§4–5, printed pp. 16–25 (definition of conjugacy and the differentiable convex supporting-plane criterion).

Fix (t,x) and suppress it. The source coupling f(m) is continuous and strictly increasing for m>0, with two-sided polynomial growth C⁻¹m^(q−1)−C≤f(m)≤C(m^(q−1)+1), q>1, C>0. Its finite right limit at 0 is denoted f(0). The primitive is F(m)=integral_0^m f(s)ds for m≥0 and +∞ otherwise; F*(a)=sup_{m≥0}(am−F(m)). For every real a and nonnegative m, Fenchel's inequality gives F(m)+F*(a)−am≥0. Equality at m>0 means a=f(m). At m=0 it means F*(a)=0, equivalently a≤f(0). Thus equality is characterized by a≤f(m) and m(f(m)−a)=0. Source normalization f≥0 is inessential to the defect, since adding a constant to f shifts a by the same constant; it does not remove the vacuum inequality. Superlinear growth ensures the conjugate is finite and attained; no arbitrary default supremum is legitimate. Ekeland uses extended real convex functions in a dual pair and an actual supremum, with the effective-domain convention, not a real-valued zero fallback. These local pointwise claims do not require the paper's unrelated domain boundary, H, flux j, or solution regularity assumptions.

## Verdict and comparisons

Verdict: PASS

The scalar finite-conjugate theorem faithfully isolates the Fenchel equality and vacuum inequality used in the paper. Its documented generalizations are valid by the supporting-line argument below and fall under plan.md section 14's functional/convex-analysis setting. In particular, dropping coercive growth does not permit an infinite conjugate to be converted silently into zero: finiteness is required at the actual alpha. The note explicitly explains the removal of spatial dependence, normalization, and coercivity. Ekeland's conjugate and subgradient framework supports precisely this scalar specialization.

The actual Lean declaration in `lean/MFG/Potential/Defect.lean:318` matches the note's conjunction and both branches of its equivalence. Quantifiers are universal over f,F,alpha,m; the derivative hypothesis quantifies over every nonnegative density, not only the evaluation point. There are no existential witnesses or estimate constants. The finite conjugate and defect depend exactly on F and alpha (and the defect also on m); f supplies the derivative characterization. Changing F by a constant changes its conjugate by the opposite constant. Values of f and F on negative arguments have no influence.

## Binder table

| Binder or hypothesis | Classification | Evidence |
|---|---|---|
| `f : ℝ → ℝ` | ruled | plan.md section 14, scalar convex-analysis generalization of a fixed (t,x) coupling; proof below. |
| `F : ℝ → ℝ` | ruled | plan.md section 14; arbitrary additive normalization of the primitive cancels, as proved below. |
| `hf_mono : StrictMonoOn f (Ici 0)` | source | Source strict increase, including its continuous right-limit extension at zero. |
| `hF_deriv` | ruled | plan.md section 14; explicit derivative in place of a prescribed integral primitive, justified below. |
| `hF_deriv`'s density `r : ℝ` | source | Every density in the half-line is tested. |
| `hF_deriv`'s `0 ≤ r` | source | The primitive's physical domain is the nonnegative half-line. |
| `hF_deriv`'s `HasDerivWithinAt F (f r) (Ici 0) r` | ruled | plan.md section 14; right derivative at zero and ordinary derivative at positive r suffice for the proof below. |
| `α : ℝ` | source | Arbitrary dual scalar/source. |
| `m : ℝ` | source | Arbitrary evaluation density. |
| `hm : 0 ≤ m` | source | Physical density domain. |
| `hconj : conjugate ... < ⊤` | ruled | plan.md section 14; local finiteness replaces global coercive growth. The proof below uses only this finite value. |
| `halfLineExtend` argument `F` | source | Primitive in `def:F`. |
| `halfLineExtend` evaluation variable `r` | source | Arbitrary density argument in the extension. |
| `halfLineExtend` branch `0 ≤ r` | source | F(r) on the domain and +infinity outside it. |
| `conjugate` specialized carrier `E = ℝ` | typing | Scalar specialization of the general definition. |
| `conjugate` real normed additive group instance | typing | Standard structure on ℝ for the continuous dual. |
| `conjugate` real normed-space instance | typing | Standard structure on ℝ. |
| `conjugate` function argument `halfLineExtend F : ℝ → EReal` | source | Extended-real effective-domain convention. |
| `conjugate` dual argument `α • ContinuousLinearMap.id ℝ ℝ` | typing | The scalar functional r ↦ αr. |
| `conjugate` supremum variable `r : ℝ` | source | Every primal point is tested; negative r contributes bottom. |
| `StrictMonoOn` first variable `r` | source | First arbitrary density. |
| `StrictMonoOn` second variable `s` | source | Second arbitrary density. |
| `StrictMonoOn` membership `r ∈ Ici 0` | source | Nonnegative density domain. |
| `StrictMonoOn` membership `s ∈ Ici 0` | source | Nonnegative density domain. |
| `StrictMonoOn` premise `r < s` | source | Strict comparison of densities. |
| `StrictMonoOn` conclusion `f r < f s` | source | Strictly increasing coupling. |

No project-defined structure occurs. The project definitions actually used are the transparent `halfLineExtend` in `lean/MFG/Spec/Potential/Basic.lean` and `conjugate` in `lean/AnalysisBase/Spec/Convex/Basic.lean`; neither has proof fields or unlisted hypotheses.

## Independent proof of the generalized statement

Monotonicity of the derivative gives convexity of F on [0,infinity) by the one-variable mean-value/slope argument, including the endpoint using its one-sided derivative. Thus F(n)≥F(m)+f(m)(n−m) for all nonnegative m,n. Let c=sup_{n≥0}(alpha n−F(n)). The n=0 term gives c≥−F(0)>−infinity, while hconj gives c<+infinity, so c is an actual real. Its supremum property gives c+F(m)−alpha m≥0. If this defect vanishes, m is a maximizer. At m>0 differentiation gives alpha=f(m). At m=0, dividing alpha n−F(n)≤−F(0) by n>0 and taking n down to zero gives alpha≤f(0). Conversely, the supporting inequality proves that either branch makes m a global maximizer and the defect zero. No global growth, continuity of f as a separate assumption, prescribed F(0), or maximizer-choice principle is used. Adding a constant b to F changes every conjugate term by −b, so normalization cancels.

## Definitions, vacuity, junk values, and traps

Definition body: PASS. `halfLineExtend` uses finite F(r) for r≥0 and top otherwise; `conjugate` is the genuine EReal supremum. Carrier/type: PASS; the full extended-real codomain is appropriate before hconj. Representative independence: PASS; these are pointwise functions, with no quotient or representative. Characterization: PASS; the two branches give the full equality set, including vacuum. Arbitrary choice: PASS; neither definition uses `Classical.choose` or a replacement for a divergent supremum. The continuous linear functional is explicit.

The example f(r)=r, F(r)=r²/2 has conjugate (max(alpha,0))²/2. It satisfies all derivative/strict-increase assumptions, for example at alpha=m=1. At m=0 and alpha≤0 the defect vanishes; at alpha>0 it does not. Thus the theorem is nonvacuous and the boundary branch is essential. hconj excludes top and the n=0 term excludes bottom, so `.toReal` cannot return its infinite-value default. There is no totalized integral, division by zero, or derivative fallback in the statement. Interior derivatives are genuine, and the half-line has a nontrivial right neighborhood at zero.

The source's nearby claim that F* is strictly convex everywhere is not used: f(r)=r already makes F* constant on alpha≤0. This audited theorem retains that plateau and does not inherit that erroneous stronger assertion. The statement is an actual pointwise Fenchel/complementarity result, rather than an assumed theorem packaged in a Prop. It makes no L∞ duality, L¹ weak-compactness, vector-space completeness, or compact-support claim. Standard mathematical notation makes the binders readable.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` was run read-only for the batch: no warning names this statement or reports a zero-argument Prop in its closure. Global out-of-date book/status output, three unrelated open-task warnings, and the aggregate upstream-note backlog are not warnings about this theorem. Source and Lean were inspected; no build or kernel replay was performed in this audit. The note's claim that halfLineExtend still resides outside Spec is stale: it is now in `MFG.Spec.Potential.Basic`, as recorded by the definitions-move entry in `docs/SPEC_CHANGES.md`. This administrative sentence does not change the mathematical statement or the PASS verdict.
