# Fidelity comparison: Strongly-Monotone-Gateaux-Strict-Convex-Coercive

Auditor: codex (OpenAI). Independent statement audit, 2026-11-29.

## Source premises recorded before reading the note and Lean

Source inspected first, visually: `literature/books/foundations/EkelandTemam1999.pdf`, PDF pp. 201–203 = printed pp. 186–188, Chapter VII §1.1, Lemma 1.1. V and Z are Hilbert spaces; A⊆V and B⊆Z are nonempty closed convex sets. For this lemma only J:A→R, Gâteaux differentiability (1.6), and a single α>0 with ⟨J′(u)-J′(v),u-v⟩≥α‖u-v‖² for every u,v∈A are used. The derivative is a continuous linear functional (represented in V by the Hilbert structure). Conclusion: convexity, lower semicontinuity, J(u)≥J(v)+⟨J′(v),u-v⟩+(α/2)‖u-v‖² for every u,v∈A, and J(u)→+∞ as ‖u‖→∞ within A. Strict convexity follows from that quantitative bound when u≠v. The unrelated B, Φ and Lipschitz assumptions belong to Uzawa's later saddle-point result and must not be smuggled into this lemma. Coercivity thresholds may depend on J, α and a fixed point in A; α is uniform in u,v.

## Binder audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V | ruled | Real normed ambient space: plan.md section 14, functional analysis; proof below removes Hilbert structure. |
| [NormedAddCommGroup V] | typing | Norm and additive structure of the stated real normed space. |
| [NormedSpace ℝ V] | typing | Real scalar structure. |
| A | ruled | plan.md section 14: any convex subset; closedness and nonemptiness are unnecessary, as proved below. |
| hA_conv | source | Convexity in VII (1.1). |
| J | source | Real functional, VII (1.6). |
| J' | source | Continuous linear Gâteaux derivative; also Definition I.5.2. |
| hJ_deriv | source | Every u∈A and every direction w; see one-sided/two-sided check below. |
| α | source | One uniform strong-monotonicity constant. |
| hα | source | α>0 in (1.7). |
| hJ_mono | source | (1.7), every u,v∈A. |
| u in hJ_deriv | source | Arbitrary base point in A. |
| u∈A in hJ_deriv | source | Derivative required on A. |
| w in hJ_deriv | source | Every ambient direction. |
| t in hJ_deriv | typing | Real parameter of a directional curve. |
| u in hJ_mono and quadratic conclusion | source | Every first endpoint in A. |
| u∈A in those clauses | source | Endpoint membership. |
| v in hJ_mono and quadratic conclusion | source | Every second endpoint in A. |
| v∈A in those clauses | source | Endpoint membership. |
| M in coercivity | source | Arbitrary real level. |
| R in coercivity | source | Existential radius, allowed to depend on M and the fixed data. |
| u in coercivity | source | All points in A after R is chosen. |
| u∈A in coercivity | source | Relative coercivity. |
| R<‖u‖ | source | Norm tends to infinity in (1.11). |

## Comparison and checks

Verdict: PASS

The source, note and Lean agree on all four conclusions. Strict convexity strengthens the word “convex” in Lemma 1.1 but follows from its displayed quadratic bound and is used on printed p. 188. The challenge and implementation signatures agree exactly after whitespace normalization. The source's Gâteaux convention was additionally checked visually at printed p. 23, Definition I.5.2: the right directional limit in every direction is a continuous linear functional. Using direction -w gives the left limit, so Lean's `HasDerivAt` is equivalent, not an unrecorded Fréchet differentiability assumption. Extending the functional's notation to the ambient V is explicit in the note.

Independent proof of the generalization permitted by plan.md section 14: for u,v∈A put w=u-v and subtract from J(v+tw) the polynomial J(v)+tJ′(v)w+(α/2)t²‖w‖². Strong monotonicity with v shows that this scalar curve has nonnegative derivative for 0<t<1. It is continuous at both endpoints by Gâteaux differentiability. The mean-value theorem gives the quadratic support bound. Applying that bound from a strict convex combination z to both endpoints and taking weighted sums gives strict Jensen inequality, with positive remainder (α/2)a(1-a)‖u-v‖². For z→v within A the bound J(z)≥J(v)+J′(v)(z-v) implies lower semicontinuity, since J′(v) is continuous. If A is nonempty, fix v₀∈A and use J(u)≥J(v₀)-‖J′(v₀)‖‖u-v₀‖+(α/2)‖u-v₀‖²; this tends to infinity with ‖u‖. If A is empty the conclusion is literally true. Neither completeness, closedness nor an inner product enters. The functional-analysis generality serves the convex optimization library and is readable.

Constants: α is supplied once before the two endpoints. R may depend on M, J, J′, α and the chosen v₀, but not on the universally quantified u. There is no asserted uniform radius over all functionals. Nonvacuous example: V=R, A=R, J(x)=x², J′(x)h=2xh, α=2. Bounded sets and singletons cause no false assertion of attainment; the theorem does not assert existence of a minimizer.

Definitions/junk checks: `StrongDual` means the continuous real dual, not an arbitrary discontinuous algebraic functional; `StrictConvexOn` and relative `LowerSemicontinuousOn` have their standard meanings. No project-defined bundle is used. Actual derivative witnesses are assumed; no totalized `fderiv`, integral or division by a possibly zero quantity occurs. The only denominator is 2. All p-endpoint, compact-support, L∞ dual-surjectivity and L¹ compactness traps are inapplicable. This is the complete four-part lemma, not an optimization algorithm disguised as one.

## Mechanical evidence and limits

`python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concern FGU/GPSM paper notes, not this statement. It reported no zero-argument Prop warning for this statement. The aggregate 388 undocumented upstream declarations is not a statement-specific warning. I inspected the local definitions used below; a clean coherence result is not a mathematical proof. No build, audit-recording command, approval, or writing git command was run. No other comparison was read.

Implementation: `lean/AnalysisBase/Convex/Uzawa.lean`. Challenge: `Challenges/AnalysisBase/Convex/Uzawa.lean`; the signatures were compared directly.

## Inspected Lean signature

```lean
theorem strictConvexOn_lsc_coercive_of_strongly_monotone_deriv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} (hA_conv : Convex ℝ A) {J : V → ℝ} {J' : V → StrongDual ℝ V}
    (hJ_deriv : ∀ u ∈ A, ∀ w, HasDerivAt (fun t : ℝ => J (u + t • w)) (J' u w) 0)
    {α : ℝ} (hα : 0 < α)
    (hJ_mono : ∀ u ∈ A, ∀ v ∈ A, α * ‖u - v‖ ^ 2 ≤ (J' u - J' v) (u - v)) :
    StrictConvexOn ℝ A J ∧
      LowerSemicontinuousOn J A ∧
      (∀ u ∈ A, ∀ v ∈ A, J v + J' v (u - v) + (α / 2) * ‖u - v‖ ^ 2 ≤ J u) ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < J u)
```
