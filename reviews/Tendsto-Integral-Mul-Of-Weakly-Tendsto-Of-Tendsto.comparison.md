# Fidelity comparison: Tendsto-Integral-Mul-Of-Weakly-Tendsto-Of-Tendsto

Auditor: codex (OpenAI). Independent statement audit, 2026-11-29.

## Source premises recorded before reading the note and Lean

Premises before note/Lean: the citation metadata has `sources: []`. Independent expected project lemma: for a measure space (X,μ), conjugate p,q∈[1,∞], a sequence u_n⇀u weakly in real Lᵖ, and v_n→v in norm in Lᑫ, ∫u_n v_n→∫uv. Weak convergence gives a uniform norm bound for the sequence, and Hölder bounds the error ∫u_n(v_n-v). It is essential that the second convergence be strong, and that the two exponents be conjugate. There is no claim that the dual of L∞ is L¹. All data are universally quantified, with no uniform rate claimed.

## Binder audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| α | ruled | plan.md section 7, project-lemma decision of 22 November 2026, and section 14 (general measures); independently proved below. |
| [MeasurableSpace α] | typing | The measurable structure in a measure space. |
| μ | ruled | plan.md section 7, project-lemma decision of 22 November 2026, and section 14 (general measures); independently proved below. |
| p | ruled | plan.md section 7, project-lemma decision of 22 November 2026, and section 14 (general measures); independently proved below. Includes ∞. |
| q | ruled | plan.md section 7, project-lemma decision of 22 November 2026, and section 14 (general measures); independently proved below. Includes ∞. |
| [Fact (1 ≤ p)] | typing | Supplies normed Lp instances; follows mathematically from conjugacy. |
| [Fact (1 ≤ q)] | typing | Supplies normed Lq instances; follows mathematically from conjugacy. |
| [ENNReal.HolderConjugate p q] | ruled | plan.md section 7, project-lemma decision of 22 November 2026, and section 14 (general measures); independently proved below. Reciprocal sum is one. |
| f | ruled | plan.md section 7, project-lemma decision of 22 November 2026, and section 14 (general measures); independently proved below. A sequence, not an arbitrary net. |
| f₀ | ruled | plan.md section 7, project-lemma decision of 22 November 2026, and section 14 (general measures); independently proved below. Weak limit in Lp. |
| hweak | ruled | plan.md section 7, project-lemma decision of 22 November 2026, and section 14 (general measures); independently proved below. Convergence against every continuous linear functional. |
| φ in hweak | typing | Universally quantified continuous linear test functional. |
| n in scalar limits | typing | Natural sequence index. |
| x in integrals | typing | Integration variable in α. |
| g | ruled | plan.md section 7, project-lemma decision of 22 November 2026, and section 14 (general measures); independently proved below. Sequence in Lq. |
| g₀ | ruled | plan.md section 7, project-lemma decision of 22 November 2026, and section 14 (general measures); independently proved below. Norm limit. |
| hg | ruled | plan.md section 7, project-lemma decision of 22 November 2026, and section 14 (general measures); independently proved below. Norm convergence, not weak convergence. |

## Comparison and checks

Verdict: PASS

Both notes explicitly say that no source prints the result and carry `project-lemma`. Thus they meet the 22 November decision; there is no unverified book attribution. The prose matches the Lean quantifiers and limits, including both conjugate endpoints. The implementation obtains α, its measurable structure and μ from a section variable block; the challenge writes them explicitly. After including those inherited binders the signatures match. No project-defined structure occurs in either statement.

Independent proof: Hölder gives a bounded bilinear pairing B(a,b)=∫ab with |B(a,b)|≤‖a‖p‖b‖q, on any measure space. Products of the chosen representatives are strongly measurable and integrable. For fixed g, the map a↦B(a,g) is a continuous linear functional, so the assumed weak convergence gives the asserted limit. For the moving test, weak convergence of a sequence implies sup_n ‖f_n‖≤C<∞: apply uniform boundedness to evaluation maps on the Banach dual of Lp and use the norming property of that dual. This argument does not require an Lq representation of every functional. Split B(f_n,g_n)-B(f₀,g₀)=B(f_n,g_n-g₀)+B(f_n-f₀,g₀). The first term is bounded by C‖g_n-g₀‖q→0; the second tends to zero by the fixed-test result. No rate is claimed, and the auxiliary C may depend on the whole weakly convergent sequence.

Vacuity and representatives: constant zero sequences satisfy all assumptions for every μ and conjugate pair. Zero measure and the zero Lp space are legitimate boundary cases. Changing representatives on null sets changes none of the integrals. p=1,q=∞ and p=∞,q=1 are both covered without a finite-measure or σ-finiteness condition. This does not identify (L∞)* with L¹, does not infer weak subsequential compactness from an L¹ bound, and does not use compact support or vector-valued duality. Every integral is genuine, and no derivative or division fallback occurs. There are no output witnesses or constants in the theorem; g is fixed before the limit in the first result, while both sequences vary with the same n in the second. The statements are useful full pairing lemmas and make no larger compactness claim.

## Mechanical evidence and limits

`python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concern FGU/GPSM paper notes, not this statement. It reported no zero-argument Prop warning for this statement. The aggregate 388 undocumented upstream declarations is not a statement-specific warning. I inspected the local definitions used below; a clean coherence result is not a mathematical proof. No build, audit-recording command, approval, or writing git command was run. No other comparison was read.

Implementation: `lean/AnalysisBase/Lp/NonnegCone.lean`. Challenge: `Challenges/AnalysisBase/Lp/NonnegCone.lean`; the signatures were compared directly.

## Inspected Lean signature

```lean
theorem tendsto_integral_mul_of_weakly_tendsto_of_tendsto {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {f : ℕ → Lp ℝ p μ} {f₀ : Lp ℝ p μ}
    (hweak : ∀ φ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => φ (f n)) atTop (𝓝 (φ f₀)))
    {g : ℕ → Lp ℝ q μ} {g₀ : Lp ℝ q μ} (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 (∫ x, f₀ x * g₀ x ∂μ))
```
