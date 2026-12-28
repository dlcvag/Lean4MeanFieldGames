# Fidelity comparison: Touching-By-C1-Function

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before opening Lean or challenges

Evans2010.pdf, §10.1.2, printed pp. 584–586: for every continuous u:R^n->R differentiable at a specified x0, there exists v in C^1(R^n) with v(x0)=u(x0) and u-v having a strict local maximum at x0. Neither boundedness nor global differentiability of u is assumed. Strict means all sufficiently nearby x unequal to x0. Apply the same result to -u and negate the witness for a strict local minimum (as used on p. 586). The witness and neighborhood may depend on u and x0, and on the dimension.

Sources checked locally under `literature/books/foundations/`; bibliography keys were checked in `bibliography/mfgv10_nn.bib`. This section was written before reading the formal declarations. Other reviewers' comparisons were not read.

## Binder inventory (each of the two declarations)

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | standing |
| u : EuclideanSpace ℝ (Fin n) → ℝ | source |
| hu : Continuous u | source |
| x₀ : EuclideanSpace ℝ (Fin n) | source |
| hdu : DifferentiableAt ℝ u x₀ | source |
| existential v : EuclideanSpace ℝ (Fin n) → ℝ | source |
| ContDiff ℝ 1 v | source |
| u x₀ = v x₀ | source |
| eventually quantified x in the punctured neighborhood of x₀ | source |
| strict comparison of u−v with its value at x₀ (opposite signs for above/below) | source |

## Comparison and independent check

Both production declarations (`ViscosityBasics.lean:972,1017`) and both challenge declarations have these exact premises and conclusions. The note's two numbered statements agree. The global continuity hypothesis is printed in Evans; there is no hidden differentiability away from x₀, compact support, or boundedness assumption. `ContDiff ℝ 1` means C1, not smooth or analytic. `𝓝[≠] x₀` gives the intended strict local extremum, and the value equality fixes contact. Each v and each witnessing neighborhood may depend on u and x₀ and need not be shared between the two directions. There is no uniform estimate or constant in the source to preserve.

Independent reconstruction follows Evans: subtract the affine tangent, giving w(0)=Dw(0)=0; put a(z)=w(z)/||z|| off zero and a(0)=0. Its radial maximum ρ(r)=max_{||z||≤r}|a(z)| is continuous, nondecreasing and tends to zero. The majorant v₀(z)=integral_{||z||}^{2||z||}ρ(r)dr+||z||² is C1, has zero tangent at zero and strictly exceeds w off zero. Translate back; apply the upper result to -u and negate for the lower one. This also checks the generality actually used by Lean without relying on its proof. With u=0, ±||x−x₀||² are explicit witnesses. For n=0 the punctured neighborhood is empty, but the usual strict-local-extremum condition is equally empty on a singleton; value equality and C1 remain, so this harmless boundary case is not a false positive.

Definition checks: only upstream Euclidean space, differentiability, C1 and neighborhood filters occur; there are no project bundles or arbitrary representatives. The proof's use of fderiv at x₀ is licensed by hdu. No integral appears in the signature, and the independent construction integrates continuous functions on compact intervals. The result is the complete touching lemma, not a weak surrogate for it.

Nonblocking exposition error in the note's **Proof idea**: it writes ρ(r)=sup_{||x||≤r}|w(x)|/r and calls this nondecreasing. That is not Evans's modulus: for w(x)=x²/(1+x²) in one dimension it equals r/(1+r²), which decreases for r>1. The displayed integral from 0 to 2||x|| is also not Evans's displayed construction. The Statement and the actual Lean theorem do not use that erroneous sketch; the corrected sketch is above. The generated status block prints only the upper theorem although front matter and the human Statement name both; both actual declarations were inspected.

Verdict: PASS

Both mathematical statements, their quantifiers, and the Lean/challenge declarations match Evans's touching lemma and its negated counterpart. The proof-idea correction above should be made separately; no change was made in this audit.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 solely because the generated book edition is out of date. It printed no warning for this statement and no zero-argument Prop warning in this batch. The five task-status warnings concern FGU/GPSM notes outside this batch. No book was regenerated. This is a fidelity audit by source and code inspection, not a new compilation or kernel replay. No other comparison was read. The compact-support-on-restricted-measure, L-infinity-dual, missing vector-target hypotheses and weak compactness of L1 traps do not enter this claim.
